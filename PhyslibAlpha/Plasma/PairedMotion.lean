/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.RecordedCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability on a changing intersection of surviving labels
Compare two absorbing populations without synchronizing their exits.

## i. Overview

Require the absorbing law on each time prefix. Thus a label obeys Newton
until it exits, even if it is absent at the final time. The location error
is maximized over the closure of the shared live region. Only inequalities
are extended to its closure. Exit times need not vary continuously with label.

## ii. Key results

* `Absorbing.shared_bound` requires only initial position and velocity errors.
* `Absorbing.offset` controls the residual force at shared labels.

## iii. Table of contents

- A. Shared dynamics
- B. Comparison
- C. Offset

## iv. References

RecordedCharge controls the absorbed tails and OrderedMotion the hyperbolic envelopes.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge
open Set Real

/-! ## A. Shared dynamics -/

/-- Positions are recorded at the electrodes after exit. Only the incoming
derivatives are prescribed when a surviving trajectory reaches the final time. -/
structure LivePrefix (M d T : ℝ) (u l h : ℝ → ℝ)
    (A P V J : ℝ → ℝ → ℝ) : Prop where
  data : ∀ t ∈ Icc 0 T, Escape M d (u t) (l t) (h t) (A t) (P t) (J t)
  left : MonotoneOn l (Icc 0 T)
  right : AntitoneOn h (Icc 0 T)
  order : ∀ t ∈ Icc 0 T, StrictMonoOn (P t) (Icc (l t) (h t))
  cont : ContinuousOn (fun z : ℝ × ℝ => P z.1 z.2) (Icc 0 T ×ˢ Icc 0 M)
  motion : ∀ i ∈ Icc (l T) (h T), ∀ t ∈ Icc 0 T,
    HasDerivWithinAt (fun s => P s i) (V t i) (Icc 0 T) t
  newton : ∀ i ∈ Icc (l T) (h T), ∀ t ∈ Icc 0 T,
    HasDerivWithinAt (fun s => V s i) (J t (P t i)) (Icc 0 T) t

lemma LivePrefix.labels {M d T : ℝ} {u l h : ℝ → ℝ} {A P V J : ℝ → ℝ → ℝ}
    (f : LivePrefix M d T u l h A P V J) (ht : 0 ≤ T) : Icc (l T) (h T) ⊆ Icc 0 M := by
  have o := f.data T (right_mem_Icc.mpr ht)
  exact Icc_subset_Icc o.nonneg o.cap

/-- The law holds through each label's last live time. -/
def Absorbing (M d T : ℝ) (u l h : ℝ → ℝ) (A P V J : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, LivePrefix M d t u l h A P V J

/-- Intersection of the live label intervals at time t. -/
def shared (l h m n : ℝ → ℝ) (t : ℝ) := Icc (max (l t) (m t)) (min (h t) (n t))

variable {M d T t i r p v δ : ℝ} {u l h m n : ℝ → ℝ}
    {A P V J G Q W K : ℝ → ℝ → ℝ}
    (f : Absorbing M d T u l h A P V J) (g : Absorbing M d T u m n G Q W K)
    (hd : 0 < d) (ht : 0 ≤ T) (hr : 0 < r) (freq : r^2 = M/d)
    (budget : 0 ≤ δ)
    (loss : ∀ s ∈ Icc 0 T, |l s - m s| + |h s - n s| ≤ r^2 * δ)
    (pos : ∀ j ∈ Icc 0 M, |P 0 j - Q 0 j| ≤ p)
    (vel : ∀ j ∈ Icc 0 M, |V 0 j - W 0 j| ≤ v)

private lemma prefixGrowth {f g : ℝ → ℝ}
    (ht : 0 ≤ t) (df : ∀ u ∈ Icc 0 t, HasDerivWithinAt f (g u) (Icc 0 t) u)
    (bound : ∀ u ∈ Icc 0 t, 0 ≤ g u) : f 0 ≤ f t := by
  rcases ht.eq_or_lt with e | l
  · subst t; exact le_rfl
  obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope f g l
    (fun z hz => (df z hz).continuousWithinAt)
    (fun z hz => (df z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2))
  have q := bound u (Ioo_subset_Icc_self hu)
  rw [h, le_div_iff₀ (sub_pos.mpr l)] at q
  linarith

/-- Derivative domination preserves the initial slack on both sides. -/
private lemma prefixIntegral {f g a b : ℝ → ℝ} (ht : 0 ≤ t)
    (df : ∀ u ∈ Icc 0 t, HasDerivWithinAt f (a u) (Icc 0 t) u)
    (dg : ∀ u ∈ Icc 0 t, HasDerivAt g (b u) u)
    (hb : ∀ u ∈ Icc 0 t, |a u| ≤ b u) :
    |f t| ≤ g t - g 0 + |f 0| := by
  have l := prefixGrowth (g := fun z => b z + a z) ht
    (fun z hz => (dg z hz).hasDerivWithinAt.fun_add (df z hz))
    (fun z hz => by linarith [(abs_le.mp (hb z hz)).1])
  have h := prefixGrowth (g := fun z => b z - a z) ht
    (fun z hz => (dg z hz).hasDerivWithinAt.fun_sub (df z hz))
    (fun z hz => by linarith [(abs_le.mp (hb z hz)).2])
  exact abs_le.mpr ⟨by linarith [neg_le_abs (f 0)], by linarith [le_abs_self (f 0)]⟩

private lemma parts (hi : i ∈ shared l h m n t) :
    i ∈ Icc (l t) (h t) ∧ i ∈ Icc (m t) (n t) :=
  ⟨⟨(le_max_left _ _).trans hi.1,hi.2.trans (min_le_left _ _)⟩,
    ⟨(le_max_right _ _).trans hi.1,hi.2.trans (min_le_right _ _)⟩⟩

include f g hd ht freq budget

private lemma residual {b : ℝ} (st : t ∈ Icc 0 T)
    (ol : max (l t) (m t) ≤ min (h t) (n t))
    (move : ∀ j ∈ shared l h m n t, |P t j - Q t j| ≤ b - δ) :
    |(J t 0 - l t) - (K t 0 - m t)| ≤ r^2*b := by
  have a := f T (right_mem_Icc.mpr ht)
  have c := g T (right_mem_Icc.mpr ht)
  have cx : ContinuousOn (P t) (Icc 0 M) :=
    a.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hj => ⟨st,hj⟩)
  have cy : ContinuousOn (Q t) (Icc 0 M) :=
    c.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hj => ⟨st,hj⟩)
  have o := a.data t st
  have q := c.data t st
  refine (o.recorded_offset q cx cy hd
    (fun _ hj => o.recorded q cx cy (a.order t st) (c.order t st) ol move hj)).trans ?_
  rw [← freq]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ budget) (sq_nonneg r)

include hr vel

private lemma speedBound {b : ℝ}
    (trial : ∀ s ∈ Icc 0 T, ∀ j ∈ shared l h m n s, |P s j - Q s j| ≤ radius r b v s - δ)
    (st : t ∈ Icc 0 T) (hi : i ∈ shared l h m n t) : |V t i - W t i| ≤ rate r b v t := by
  have a := f t st
  have c := g t st
  obtain ⟨ia,ic⟩ := parts hi
  have et := right_mem_Icc.mpr st.1
  have bound (s : ℝ) (hs : s ∈ Icc 0 t) :
      |J s (P s i) - K s (Q s i)| ≤ r^2 * radius r b v s := by
    have x : i ∈ Icc (l s) (h s) :=
      ⟨(a.left hs et hs.2).trans ia.1,ia.2.trans (a.right hs et hs.2)⟩
    have y : i ∈ Icc (m s) (n s) :=
      ⟨(c.left hs et hs.2).trans ic.1,ic.2.trans (c.right hs et hs.2)⟩
    rw [(a.data s hs).field (a.order s hs) x,(c.data s hs).field (c.order s hs) y,
      add_sub_add_right_eq_sub]
    have su : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans st.2⟩
    exact residual f g hd ht freq budget su
      ((max_le x.1 y.1).trans (le_min x.2 y.2)) (trial s su)
  have e := prefixIntegral (f := fun s => V s i - W s i) (g := rate r b v) st.1
    (fun s hs => (a.newton i ia s hs).fun_sub (c.newton i ic s hs))
    (fun s _ => (envelopes hr b v s).2) bound
  rw [show rate r b v 0 = v by simp [rate]] at e
  linarith [vel i (a.labels st.1 ia)]

/-! ## B. Comparison -/

include pos

private lemma improvePair {b : ℝ}
    (trial : ∀ s ∈ Icc 0 T, ∀ j ∈ shared l h m n s, |P s j - Q s j| ≤ radius r b v s - δ)
    (st : t ∈ Icc 0 T) (hi : i ∈ shared l h m n t) :
    |P t i - Q t i| ≤ radius r b v t - b + p := by
  have a := f t st
  have c := g t st
  obtain ⟨ia,ic⟩ := parts hi
  have et := right_mem_Icc.mpr st.1
  have live (s : ℝ) (hs : s ∈ Icc 0 t) : i ∈ shared l h m n s :=
    ⟨max_le ((a.left hs et hs.2).trans ia.1) ((c.left hs et hs.2).trans ic.1),
      le_min (ia.2.trans (a.right hs et hs.2)) (ic.2.trans (c.right hs et hs.2))⟩
  have e := prefixIntegral (f := fun s => P s i - Q s i) (g := radius r b v) st.1
    (fun s hs => (a.motion i ia s hs).fun_sub (c.motion i ic s hs))
    (fun s _ => (envelopes hr b v s).1)
    (fun s hs => speedBound f g hd ht hr freq budget vel trial
      ⟨hs.1,hs.2.trans st.2⟩ (live s hs))
  rw [show radius r b v 0 = b by simp [radius]] at e
  linarith [pos i (a.labels st.1 ia)]

private lemma Absorbing.buffered (st : t ∈ Icc 0 T) (hi : i ∈ shared l h m n t) :
    |P t i - Q t i| ≤ radius r (p+δ) v t - δ := by
  let D := {z : ℝ × ℝ | z.1 ∈ Icc 0 T ∧ z.2 ∈ shared l h m n z.1}
  have sub : closure D ⊆ Icc (0:ℝ) T ×ˢ Icc (0:ℝ) M := by
    apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
    exact fun z hz => ⟨hz.1,(f _ hz.1).labels hz.1.1 (parts hz.2).1⟩
  have cp := ((f T (right_mem_Icc.mpr ht)).cont.sub
    (g T (right_mem_Icc.mpr ht)).cont).abs.mono sub
  have compact := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure sub
  let err := fun z : ℝ × ℝ =>
    (|P z.1 z.2 - Q z.1 z.2| + δ - radius r (p+δ) v z.1) / cosh (r*z.1)
  have cr (b : ℝ) : Continuous (radius r b v) :=
    continuous_iff_continuousAt.mpr fun s => (envelopes hr b v s).1.continuousAt
  have ce : ContinuousOn err (closure D) :=
    ((cp.add continuousOn_const).sub ((cr _).comp continuous_fst).continuousOn).div
      (continuous_cosh.comp (continuous_const.mul continuous_fst)).continuousOn
      (fun z _ => (cosh_pos _).ne')
  obtain ⟨z,hz,hmax⟩ := compact.exists_isMaxOn
    ⟨(t,i),subset_closure (show (t,i) ∈ D from ⟨st,hi⟩)⟩ ce
  let b := p + δ + err z
  have trial (s : ℝ) (hs : s ∈ Icc 0 T) (j : ℝ) (hj : j ∈ shared l h m n s) :
      |P s j - Q s j| ≤ radius r b v s - δ := by
    have e : err (s,j) ≤ err z := hmax (subset_closure (show (s,j) ∈ D from ⟨hs,hj⟩))
    have a := (div_le_iff₀ (cosh_pos (r*s))).mp e
    change |P s j - Q s j| + δ - radius r (p+δ) v s ≤ err z * cosh (r*s) at a
    unfold b radius
    unfold radius at a
    linarith
  have eq : radius r b v z.1 = |P z.1 z.2 - Q z.1 z.2| + δ := by
    have a := div_mul_cancel₀ (|P z.1 z.2 - Q z.1 z.2| + δ - radius r (p+δ) v z.1)
      (cosh_pos (r*z.1)).ne'
    unfold b err radius
    unfold radius at a
    linarith
  have closed := isClosed_closure.isClosed_le cp
    ((((cr b).comp continuous_fst).continuousOn.sub (continuousOn_const (c := b))).add
      (continuousOn_const (c := p)))
  have e : |P z.1 z.2 - Q z.1 z.2| ≤ radius r b v z.1 - b + p :=
    (closure_minimal (t := {w ∈ closure D | |P w.1 w.2 - Q w.1 w.2| ≤
      radius r b v w.1 - b + p}) (fun w hw => ⟨subset_closure hw,
      improvePair f g hd ht hr freq budget pos vel trial hw.1 hw.2⟩) closed hz).2
  have le : b ≤ p+δ := by linarith
  exact (trial t st i hi).trans (by
    unfold radius
    linarith [mul_le_mul_of_nonneg_right le (cosh_pos (r*t)).le])

omit budget in
/-- Shared trajectories obey the full-mass comparison even with independent exits. -/
lemma Absorbing.shared_bound (st : t ∈ Icc 0 T) (hi : i ∈ shared l h m n t) :
    |P t i - Q t i| ≤ radius r p v t := by
  simpa only [add_zero,sub_zero] using
    f.buffered g hd ht hr freq (le_refl (0:ℝ)) pos vel st hi

omit budget in
include loss in
lemma Absorbing.stability (st : t ∈ Icc 0 T) (hi : i ∈ shared l h m n t) :
    |P t i - Q t i| ≤ radius r (p+δ) v t - δ :=
  f.buffered g hd ht hr freq (nonneg_of_mul_nonneg_right
    ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (loss t st)) (sq_pos_of_pos hr))
    pos vel st hi

/-! ## C. Offset -/

omit budget in
include loss in
lemma Absorbing.offset (ol : max (l T) (m T) ≤ min (h T) (n T)) :
    |(J T 0 - l T) - (K T 0 - m T)| ≤ r^2 * radius r (p+δ) v T := by
  have et := right_mem_Icc.mpr ht
  have nz := nonneg_of_mul_nonneg_right
    ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (loss T et)) (sq_pos_of_pos hr)
  exact residual f g hd ht freq nz et ol
    (fun _ hj => f.stability g hd ht hr freq loss pos vel et hj)

end TwoStream.Charge
