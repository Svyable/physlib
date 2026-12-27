/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.EscapeMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singular turning points with two absorbing electrodes
An ordered surviving population tracks the field zero of a confined reference.

## i. Overview

The original labels run from zero to M. The live interval shrinks from both
sides. Only labels surviving to the observation horizon need Newton dynamics
throughout that horizon. The discarded labels contribute at most the total
lost charge to the acceleration difference. No equation of motion is imposed
after absorption. A zero bracketed by strict electrode signs has a surviving
label. At the same reference label only the first moment offset remains.

## ii. Key results

* `EscapeFlow.stability` propagates initial errors on the surviving labels.
* `EscapeFlow.turn` gives a cubic remainder and a linear estimate.
* `EscapeFlow.initial_turn` eliminates the loss term using reference electrode windows.

## iii. Table of contents

- A. Live labels
- B. Absorbing dynamics
- C. Comparison
- D. Turning points
- E. Exit budgets

## iv. References

EscapeMoment determines the offset. OrderedMotion supplies the comparison envelopes.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge
open Set Real VirtualCathode

/-! ## A. Live labels -/

variable {M d U L B i w : ℝ} {F X H : ℝ → ℝ}

/-- Strict order only concerns live labels. Recorded exit positions may coincide. -/
lemma Escape.field (o : Escape M d U L B F X H)
    (order : StrictMonoOn X (Icc L B)) (hi : i ∈ Icc L B) :
    H (X i) = H 0 - L + i := by
  have im := hi.2.trans o.cap
  have iz := o.nonneg.trans hi.1
  have hx := o.inside ⟨iz,im⟩
  rcases hx.2.eq_or_lt with e | e
  · have eq : i = B := hi.2.eq_or_lt.resolve_right fun h =>
      (order hi (right_mem_Icc.mpr o.live) h).not_ge
        (e.symm ▸ (o.inside ⟨o.nonneg.trans o.live,o.cap⟩).2)
    rw [e, o.trace, eq]
  have hw : X i ∈ Ico 0 d := ⟨hx.1,e⟩
  rw [o.gauss _ hw]
  congr 1
  apply le_antisymm
  · by_contra! l
    have b := o.surviving hw
    exact (order hi b l).not_ge ((o.rank.cut _ (iz.trans_lt l) (b.2.trans o.cap) _).mpr le_rfl)
  rcases iz.eq_or_lt with a | a
  · exact a ▸ (o.rank.bounds _).1
  exact (o.rank.cut _ a im _).mp le_rfl

/-- Strict signs exclude an empty interval of zeros at an electrode. -/
lemma Escape.zero_label (o : Escape M d U L B F X H) (cx : ContinuousOn X (Icc L B))
    (lo : H 0 < 0) (hi : 0 < H d) (hw : w ∈ Ico 0 d) (z : H w = 0) :
    ∃ j ∈ Icc L B, X j = w := by
  have e := o.gauss w hw
  have a : 0 < F w := by linarith [o.nonneg]
  have b : F w < B := by linarith [o.trace]
  have right : w ≤ X B := le_of_not_gt fun h =>
    b.not_ge ((o.rank.cut _ (a.trans b) o.cap w).mp h.le)
  have j := o.surviving hw
  have left := (o.rank.cut _ a (j.2.trans o.cap) w).mpr le_rfl
  obtain ⟨k,hk,eq⟩ := intermediate_value_Icc j.2
    (cx.mono (Icc_subset_Icc j.1 le_rfl)) (show w ∈ Icc (X (F w)) (X B) from ⟨left,right⟩)
  exact ⟨k,⟨j.1.trans hk.1,hk.2⟩,eq⟩

/-! ## B. Absorbing dynamics -/

/-- Ordered absorption through time T. Positions of absorbed particles are
recorded at their electrodes. At a terminal contact the derivatives may be
computed using a continuation beyond T. -/
structure EscapeFlow (M d T : ℝ) (u l h : ℝ → ℝ)
    (A P V J : ℝ → ℝ → ℝ) : Prop where
  data : ∀ t ∈ Icc 0 T, Escape M d (u t) (l t) (h t) (A t) (P t) (J t)
  left : MonotoneOn l (Icc 0 T)
  right : AntitoneOn h (Icc 0 T)
  order : ∀ t ∈ Icc 0 T, StrictMonoOn (P t) (Icc (l t) (h t))
  cont : ContinuousOn (fun z : ℝ × ℝ => P z.1 z.2) (Icc 0 T ×ˢ Icc 0 M)
  motion : ∀ i ∈ Icc (l T) (h T), ∀ t ∈ Icc 0 T, HasDerivAt (fun s => P s i) (V t i) t
  newton : ∀ i ∈ Icc (l T) (h T), ∀ t ∈ Icc 0 T,
    HasDerivAt (fun s => V s i) (J t (P t i)) t

variable {T t p v r δ : ℝ} {u l h : ℝ → ℝ} {A P V J G Q W K : ℝ → ℝ → ℝ}
    (f : EscapeFlow M d T u l h A P V J) (g : PlanarFlow M d T u G Q W K)
    (hd : 0 < d) (endTime : 0 ≤ T)
    (hr : 0 < r) (freq : (h T - l T)/d ≤ r^2)
    (loss : r^2 * δ = l T + (M - h T))
    (pos : ∀ i ∈ Icc (l T) (h T), |P 0 i - Q 0 i| ≤ p)
    (vel : ∀ i ∈ Icc (l T) (h T), |V 0 i - W 0 i| ≤ v)

include f endTime in
lemma EscapeFlow.labels : Icc (l T) (h T) ⊆ Icc 0 M := by
  have o := f.data T (right_mem_Icc.mpr endTime)
  exact Icc_subset_Icc o.nonneg o.cap

include f g hd endTime freq loss

private lemma budget {D : ℝ} (ht : t ∈ Icc 0 T)
    (move : ∀ j ∈ Icc (l T) (h T), |P t j - Q t j| ≤ D - δ) :
    |J t 0 - l t - K t 0| ≤ r^2 * D := by
  have o := f.data T (right_mem_Icc.mpr endTime)
  have hD := (abs_nonneg _).trans (move _ (left_mem_Icc.mpr o.live))
  refine ((f.data t ht).offset_bound (g.data t ht) hd o.nonneg o.live o.cap move).trans ?_
  rw [← loss]
  linarith [mul_le_mul_of_nonneg_right freq hD]

include hr vel

/-- The shifted position budget pays for all discarded labels at every earlier time. -/
private lemma velocity {b : ℝ} (trial : ∀ s ∈ Icc 0 T, ∀ j ∈ Icc (l T) (h T),
    |P s j - Q s j| ≤ radius r b v s - δ) (ht : t ∈ Icc 0 T) (hi : i ∈ Icc (l T) (h T)) :
    |V t i - W t i| ≤ rate r b v t := by
  have im := f.labels endTime hi
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have bound (s : ℝ) (hs : s ∈ Icc 0 t) :
      |J s (P s i) - K s (Q s i)| ≤ r^2 * radius r b v s := by
    have st := sub hs
    have et := right_mem_Icc.mpr endTime
    have live : i ∈ Icc (l s) (h s) :=
      ⟨(f.left st et st.2).trans hi.1, hi.2.trans (f.right st et st.2)⟩
    have a := f.data s st
    have c := g.data s st
    rw [a.field (f.order s st) live, c.gauss _ (c.inside im),
      c.rank.label (g.order s st) im, add_sub_add_right_eq_sub]
    exact budget f g hd endTime freq loss st (trial s st)
  have e := integrate (f := fun s => V s i - W s i) (g := rate r b v) ht.1
    (fun s hs => (f.newton i hi s (sub hs)).fun_sub (g.newton i im s (sub hs)))
    (fun s _ => (envelopes hr b v s).2) bound
  rw [show rate r b v 0 = v by simp [rate]] at e
  linarith [vel i hi]

/-! ## C. Comparison -/

include pos

private lemma shrink {b : ℝ} (trial : ∀ s ∈ Icc 0 T, ∀ j ∈ Icc (l T) (h T),
    |P s j - Q s j| ≤ radius r b v s - δ) (ht : t ∈ Icc 0 T) (hi : i ∈ Icc (l T) (h T)) :
    |P t i - Q t i| ≤ radius r b v t - b + p := by
  have sub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have e := integrate (f := fun s => P s i - Q s i) (g := radius r b v) ht.1
    (fun s hs => (f.motion i hi s (sub hs)).fun_sub
      (g.motion i (f.labels endTime hi) s (sub hs)))
    (fun s _ => (envelopes hr b v s).1)
    (fun s hs => velocity f g hd endTime hr freq loss vel trial (sub hs) hi)
  rw [show radius r b v 0 = b by simp [radius]] at e
  linarith [pos i hi]

/-- Loss enters as δ times cosh(rt) minus δ, hence costs nothing at time zero. -/
lemma EscapeFlow.stability (ht : t ∈ Icc 0 T) (hi : i ∈ Icc (l T) (h T)) :
    |P t i - Q t i| ≤ radius r (p+δ) v t - δ := by
  let D := Icc (0:ℝ) T ×ˢ Icc (l T) (h T)
  let err := fun z : ℝ × ℝ =>
    (|P z.1 z.2 - Q z.1 z.2| + δ - radius r (p+δ) v z.1) / cosh (r*z.1)
  have cr : Continuous (radius r (p+δ) v) :=
    continuous_iff_continuousAt.mpr fun s => (envelopes hr (p+δ) v s).1.continuousAt
  have ce : ContinuousOn err D :=
    ((((f.cont.sub g.cont).mono (prod_mono Subset.rfl (f.labels endTime))).abs.add
      continuousOn_const).sub (cr.comp continuous_fst).continuousOn).div
      (continuous_cosh.comp (continuous_const.mul continuous_fst)).continuousOn
      (fun z _ => (cosh_pos _).ne')
  obtain ⟨z,hz,hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (show D.Nonempty from ⟨(t,i),ht,hi⟩) ce
  let b := p + δ + err z
  have trial (s : ℝ) (hs : s ∈ Icc 0 T) (j : ℝ) (hj : j ∈ Icc (l T) (h T)) :
      |P s j - Q s j| ≤ radius r b v s - δ := by
    have e : err (s,j) ≤ err z := hmax (show (s,j) ∈ D from ⟨hs,hj⟩)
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
  have e := shrink f g hd endTime hr freq loss pos vel trial hz.1 hz.2
  rw [eq] at e
  have le : b ≤ p + δ := by linarith
  exact (trial t ht i hi).trans (by
    unfold radius
    linarith [mul_le_mul_of_nonneg_right le (cosh_pos (r*t)).le])

/-! ## D. Turning points -/

variable {s : Shape} {k : ℝ} {x a y b : ℝ → ℝ}

/-- The observed zero corresponds to a live label. At its reference position
the field magnitude is bounded both by the offset error and by total charge. -/
lemma EscapeFlow.turn (ref : Reference s k d x a y b (K T))
    (lo : J T 0 < 0) (hi : 0 < J T d) (hw : w ∈ Ioo 0 d) (zero : J T w = 0) :
    let D := radius r (p+δ) v T
    6*k^4*(|w - x s.l| - (D-δ)) ≤ (r^2*D)^3 ∧
      6*k^4*|w - x s.l| ≤ 6*k^4*(D-δ) + M^2*(r^2*D) := by
  have et := right_mem_Icc.mpr endTime
  have o := f.data T et
  have c := g.data T et
  have cx : ContinuousOn (P T) (Icc (l T) (h T)) :=
    f.cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hj => ⟨et,f.labels endTime hj⟩)
  obtain ⟨j,hj,e⟩ := o.zero_label cx lo hi ⟨hw.1.le,hw.2⟩ zero
  have jm := f.labels endTime hj
  have move := fun i (hi : i ∈ Icc (l T) (h T)) =>
    f.stability g hd endTime hr freq loss pos vel et hi
  have err := budget f g hd endTime freq loss et move
  have val := o.field (f.order T et) hj
  rw [e, zero] at val
  have law := c.gauss _ (c.inside jm)
  rw [c.rank.label (g.order T et) jm] at law
  have bound : |K T (Q T j)| ≤ r^2 * radius r (p+δ) v T := by
    rw [show K T (Q T j) = -(J T 0 - l T - K T 0) by linarith, abs_neg]
    exact err
  have cap : |K T (Q T j)| ≤ M := by
    have center := c.gauss (x s.l) ⟨ref.join.location.2.2.1.le,ref.join.location.2.2.2.le⟩
    rw [ref.at_join] at center
    obtain ⟨u₁,u₂⟩ := c.rank.bounds (x s.l)
    exact abs_le.mpr ⟨by linarith [jm.1],by linarith [jm.2]⟩
  have dist := move j hj
  rw [e] at dist
  have z := inverse ref (c.inside jm)
  have q := mul_le_mul_of_nonneg_left
    ((abs_sub_le w (Q T j) (x s.l)).trans (add_le_add_left dist _))
    (show 0 ≤ 6*k^4 by positivity)
  dsimp only
  constructor
  · linarith [pow_le_pow_left₀ (abs_nonneg _) bound 3]
  · have m := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) cap 2) bound
      (abs_nonneg _) (sq_nonneg M)
    linarith

/-- The two losses enter the strict electrode margins on their respective sides. -/
lemma EscapeFlow.exists_turn (ref : Reference s k d x a y b (K T))
    (ch : ContinuousOn (J T) (Icc 0 d))
    (lo : K T 0 + l T + r^2*radius r (p+δ) v T < 0)
    (hi : M - h T + r^2*radius r (p+δ) v T < K T d) :
    ∃ z ∈ Ioo 0 d, J T z = 0 ∧
      6*k^4*|z - x s.l| ≤ 6*k^4*(radius r (p+δ) v T - δ) +
        M^2*(r^2*radius r (p+δ) v T) := by
  have et := right_mem_Icc.mpr endTime
  have o := f.data T et
  have c := g.data T et
  have err := budget f g hd endTime freq loss et
    (fun _ hj => f.stability g hd endTime hr freq loss pos vel et hj)
  have neg : J T 0 < 0 := by linarith [(abs_le.mp err).2]
  have positive : 0 < J T d := by
    rw [c.gauss d (right_mem_Icc.mpr hd.le), c.full] at hi
    linarith [o.trace, (abs_le.mp err).1]
  obtain ⟨z,hz,e⟩ := intermediate_value_Icc hd.le ch
    (show (0:ℝ) ∈ Icc (J T 0) (J T d) from ⟨neg.le,positive.le⟩)
  have hz' : z ∈ Ioo 0 d := ⟨hz.1.lt_of_ne (fun v => neg.ne (v ▸ e)),
    hz.2.lt_of_ne (fun v => positive.ne' (v ▸ e))⟩
  exact ⟨z,hz',e,(f.turn g hd endTime hr freq loss pos vel ref neg positive hz' e).2⟩

/-! ## E. Exit budgets -/

/-- Each lost tail fits into a reference window at the same electrode. -/
lemma EscapeFlow.windows :
    let R := radius r (p+δ) v T - δ
    l T ≤ G T R ∧ M - h T ≤ M - G T (d-R) := by
  have et := right_mem_Icc.mpr endTime
  have o := f.data T et
  have c := g.data T et
  let R := radius r (p+δ) v T - δ
  have move (j : ℝ) (hj : j ∈ Icc (l T) (h T)) : |P T j - Q T j| ≤ R :=
    f.stability g hd endTime hr freq loss pos vel et hj
  constructor
  · rcases o.nonneg.eq_or_lt with e | e
    · exact e ▸ (c.rank.bounds _).1
    have m := o.live.trans o.cap
    have z := (o.rank.cut _ e m 0).mpr o.left.ge
    exact (c.rank.cut _ e m R).mp (by
      linarith [(abs_le.mp (move _ (left_mem_Icc.mpr o.live))).1])
  · change M - h T ≤ M - G T (d-R)
    by_contra! bad
    have b := c.rank.bounds (d-R)
    have lt : h T < G T (d-R) := by linarith
    have hm := lt.trans_le b.2
    have cx : ContinuousOn (P T) (Icc (h T) M) :=
      f.cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hj => ⟨et,⟨(o.nonneg.trans o.live).trans hj.1,hj.2⟩⟩)
    have z : P T (h T) = d := by
      have near : h T ∈ closure (Ioc (h T) M) := by
        rw [closure_Ioc hm.ne]
        exact left_mem_Icc.mpr hm.le
      have closed := isClosed_Icc.isClosed_eq cx (continuousOn_const (c := d))
      have sub : Ioc (h T) M ⊆ {j ∈ Icc (h T) M | P T j = d} :=
        fun j hj => ⟨Ioc_subset_Icc_self hj,o.right j hj⟩
      exact (closure_minimal sub closed near).2
    have low := (abs_le.mp (move _ (right_mem_Icc.mpr o.live))).2
    have str := g.order T et ⟨o.nonneg.trans o.live,o.cap⟩ b lt
    have cut := (c.rank.cut _ ((o.nonneg.trans o.live).trans_lt lt) b.2 (d-R)).mpr le_rfl
    linarith

/-- A linear boundary mass modulus closes the loss estimate when its feedback
factor is subcritical. Only the two electrode windows need this modulus. -/
lemma EscapeFlow.loss_control {C : ℝ}
    (tails : ∀ z : ℝ, 0 ≤ z → G T z + (M - G T (d-z)) ≤ C*z)
    (small : 0 < r^2 - C*(cosh (r*T)-1)) :
    δ ≤ C * radius r p v T / (r^2 - C*(cosh (r*T)-1)) := by
  have et := right_mem_Icc.mpr endTime
  have o := f.data T et
  have move := f.stability g hd endTime hr freq loss pos vel et (left_mem_Icc.mpr o.live)
  obtain ⟨a,b⟩ := f.windows g hd endTime hr freq loss pos vel
  have e := (add_le_add a b).trans (tails _ ((abs_nonneg _).trans move))
  rw [le_div_iff₀ small]
  unfold radius at e ⊢
  linarith

/-- A bound in the initial position and velocity errors alone. One may take
r squared equal to M/d, independently of the unknown terminal loss. -/
lemma EscapeFlow.initial_turn {C : ℝ}
    (tails : ∀ z : ℝ, 0 ≤ z → G T z + (M - G T (d-z)) ≤ C*z)
    (small : 0 < r^2 - C*(cosh (r*T)-1))
    (ref : Reference s k d x a y b (K T))
    (lo : J T 0 < 0) (hi : 0 < J T d) (hw : w ∈ Ioo 0 d) (zero : J T w = 0) :
    6*k^4*|w - x s.l| ≤ (6*k^4 + M^2*r^2) *
      (1 + C*cosh (r*T)/(r^2 - C*(cosh (r*T)-1))) * radius r p v T := by
  have e := f.loss_control g hd endTime hr freq loss pos vel tails small
  have o := f.data T (right_mem_Icc.mpr endTime)
  have dpos : 0 ≤ δ := nonneg_of_mul_nonneg_right
    (loss.symm ▸ add_nonneg o.nonneg (sub_nonneg.mpr o.cap) :
      0 ≤ r^2 * δ) (sq_pos_of_pos hr)
  have est := (f.turn g hd endTime hr freq loss pos vel ref lo hi hw zero).2
  have scale : radius r (p+δ) v T ≤
      (1 + C*cosh (r*T)/(r^2 - C*(cosh (r*T)-1))) * radius r p v T := by
    refine le_trans (b := radius r p v T +
      C * radius r p v T / (r^2 - C*(cosh (r*T)-1)) * cosh (r*T)) ?_ (le_of_eq (by ring))
    have m := mul_le_mul_of_nonneg_right e (cosh_pos (r*T)).le
    unfold radius at m ⊢
    linarith
  have m := mul_le_mul_of_nonneg_left scale (show 0 ≤ 6*k^4 + M^2*r^2 by positivity)
  linarith [mul_nonneg (show 0 ≤ k^4 by positivity) dpos]

end TwoStream.Charge
