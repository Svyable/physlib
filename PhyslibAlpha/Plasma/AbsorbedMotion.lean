/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.PairedMotion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability after absorption
Initial data control the entire recorded sheet, including independently stopped labels.

## i. Overview

Disjoint live intervals force two opposite electrode records at one label.
At the first such time the record difference is still bounded by continuity.
The argument uses no regularity of the exit times.

## ii. Key results

* `Absorbing.records` compares the two stopped position maps.
* `Absorbing.feedback` bounds the voltage offset for the entire gap.

## iii. Table of contents

- A. First separation
- B. Initial errors
- C. Common voltage

## iv. References

PairedMotion gives the bound on the shared live interval.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge
open Set Real

/-! ## A. First separation -/

variable {M d T t i r p v : ℝ} {u l h m n : ℝ → ℝ}
    {A P V J G Q W K : ℝ → ℝ → ℝ}
    (f : Absorbing M d T u l h A P V J) (g : Absorbing M d T u m n G Q W K)
    (hd : 0 < d) (ht : 0 ≤ T) (hr : 0 < r) (freq : r^2 = M/d)
    (pos : ∀ j ∈ Icc 0 M, |P 0 j - Q 0 j| ≤ p)
    (vel : ∀ j ∈ Icc 0 M, |V 0 j - W 0 j| ≤ v)

private lemma first {R : ℝ} {D : ℝ × ℝ → ℝ} (c : ContinuousOn D (Icc 0 T ×ˢ Icc 0 M))
    (start : ∀ j ∈ Icc 0 M, D (0,j) ≤ R) (small : R < d)
    (alt : ∀ s ∈ Icc 0 T, (∀ j ∈ Icc 0 M, D (s,j) ≤ R) ∨
      ∃ j ∈ Icc 0 M, d ≤ D (s,j)) (st : t ∈ Icc 0 T) (hi : i ∈ Icc 0 M) :
    D (t,i) ≤ R := by
  rcases alt t st with ok | ⟨j,hj,e⟩
  · exact ok i hi
  have box := isCompact_Icc (a := (0:ℝ)) (b := T) |>.prod
    (isCompact_Icc (a := (0:ℝ)) (b := M))
  have comp := box.of_isClosed_subset (box.isClosed.isClosed_le
    (continuousOn_const (c := d)) c) (fun _ hz => hz.1)
  obtain ⟨z,⟨⟨hz,hk⟩,gap⟩,early⟩ :=
    comp.exists_isMinOn ⟨(t,j),⟨st,hj⟩,e⟩ continuous_fst.continuousOn
  obtain ⟨a,a₁,a₂⟩ := exists_between small
  have ct : ContinuousOn (fun s => D (s,z.2)) (Icc 0 z.1) :=
    c.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨⟨hs.1,hs.2.trans hz.2⟩,hk⟩)
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc hz.1 ct
    (show a ∈ Icc (D (0,z.2)) (D z) from ⟨(start _ hk).trans a₁.le,a₂.le.trans gap⟩)
  have lt : s < z.1 := hs.2.lt_of_ne (by
    intro he
    subst s
    exact a₂.not_ge (gap.trans_eq eq))
  have su : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans hz.2⟩
  rcases alt s su with ok | ⟨k,hk',e'⟩
  · exact False.elim (a₁.not_ge (eq.ge.trans (ok _ hk)))
  · exact False.elim (lt.not_ge (early (show (s,k) ∈ _ from ⟨⟨su,hk'⟩,e'⟩)))

private lemma opposite {U L B a b : ℝ} {F X H E Y Z : ℝ → ℝ}
    (o : Escape M d U L B F X H) (q : Escape M d U a b E Y Z) (lt : B < a) :
    ∃ j ∈ Icc 0 M, d ≤ |X j - Y j| := by
  have hm := q.live.trans q.cap
  refine ⟨a,⟨q.nonneg,hm⟩,?_⟩
  rw [o.right a ⟨lt,hm⟩,q.left_pin ((o.nonneg.trans o.live).trans_lt lt),sub_zero]
  exact le_abs_self _

/-! ## B. Initial errors -/

lemma radius_mono (hr' : 0 < r) (np : 0 ≤ p) (nv : 0 ≤ v) (st : t ∈ Icc 0 T) :
    radius r p v t ≤ radius r p v T := by
  rcases st.2.eq_or_lt with e | lt
  · rw [e]
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope (radius r p v) (rate r p v) lt
    (fun z _ => (envelopes hr' p v z).1.continuousAt.continuousWithinAt)
    (fun z _ => (envelopes hr' p v z).1)
  have h : 0 ≤ sinh (r*s) := by
    rw [sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr
      (neg_le_self (mul_nonneg hr'.le (st.1.trans hs.1.le))))) two_pos.le
  have b : 0 ≤ rate r p v s :=
    add_nonneg (mul_nonneg (mul_nonneg np hr'.le) h) (mul_nonneg nv (cosh_pos _).le)
  rw [e,le_div_iff₀ (sub_pos.mpr lt),zero_mul] at b
  exact sub_nonneg.mp b

include f g hd ht hr freq pos vel

/-- The full record has the same comparison radius as the moving labels. -/
lemma Absorbing.records (st : t ∈ Icc 0 T) (hi : i ∈ Icc 0 M) :
    |P t i - Q t i| ≤ radius r p v t := by
  have np := (abs_nonneg _).trans (pos i hi)
  have nv := (abs_nonneg _).trans (vel i hi)
  have a := f T (right_mem_Icc.mpr ht)
  have b := g T (right_mem_Icc.mpr ht)
  rcases lt_or_ge (radius r p v t) d with small | big
  · have ct := (a.cont.sub b.cont).abs.mono
      (prod_mono (Icc_subset_Icc (le_refl _) st.2) (Subset.refl _))
    have start := radius_mono hr np nv (left_mem_Icc.mpr st.1)
    simp only [radius,mul_zero,cosh_zero,sinh_zero,mul_one,add_zero] at start
    refine first (T := t) ct (fun j hj => (pos j hj).trans start) small ?_
      (right_mem_Icc.mpr st.1) hi
    intro s hs
    have su : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans st.2⟩
    have o := a.data s su
    have q := b.data s su
    rcases lt_or_ge (h s) (m s) with z | z
    · exact Or.inr (opposite o q z)
    rcases lt_or_ge (n s) (l s) with y | y
    · obtain ⟨j,hj,h⟩ := opposite q o y
      exact Or.inr ⟨j,hj,h.trans_eq (abs_sub_comm _ _)⟩
    left
    have ol := max_le (le_min o.live y) (le_min z q.live)
    exact fun j hj => o.recorded q
      (a.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ e => ⟨su,e⟩))
      (b.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ e => ⟨su,e⟩))
      (a.order s su) (b.order s su) ol (fun _ e =>
        (f.shared_bound g hd ht hr freq pos vel su e).trans (radius_mono hr np nv hs)) hj
  · obtain ⟨x,y⟩ := (a.data t st).inside hi
    obtain ⟨w,z⟩ := (b.data t st).inside hi
    exact abs_le.mpr ⟨by linarith,by linarith⟩

/-! ## C. Common voltage -/

lemma Absorbing.feedback (st : t ∈ Icc 0 T) :
    |(J t 0-l t) - (K t 0-m t)| ≤ r^2 * radius r p v t := by
  have a := f T (right_mem_Icc.mpr ht)
  have b := g T (right_mem_Icc.mpr ht)
  rw [freq]
  exact (a.data t st).recorded_offset (b.data t st)
    (a.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ e => ⟨st,e⟩))
    (b.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ e => ⟨st,e⟩))
    hd (fun _ hi => f.records g hd ht hr freq pos vel st hi)

end TwoStream.Charge
