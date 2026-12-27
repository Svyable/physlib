/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.PairedMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turning stability for two independently absorbing populations
Boundary loss discrepancies replace total losses in the comparison of zeros.

## i. Overview

The populations have a common initial label scale and signed voltage.
Only the reference field at observation must have the cold branch profile.
Strict reference margins larger than the error guarantee shared live labels
and put the observed zero label inside the reference live interval.
For larger errors, the gap diameter supplies a global linear estimate.

## ii. Key results

* `Absorbing.paired_turn` bounds the cubic remainder for a shared zero label.
* `Absorbing.exists_paired` gives an interior zero under explicit margins.
* `Absorbing.linear` bounds every interior zero without a smallness condition.

## iii. Table of contents

- A. Electrode margins
- B. Singular inverse
- C. Global bound

## iv. References

PairedMotion supplies the trajectory bound and CubicTransport the inverse field estimate.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge
open Set Real VirtualCathode

/-! ## A. Electrode margins -/

variable {M d T r p v δ k w γ : ℝ} {u l h m n : ℝ → ℝ}
    {A P V J G Q W K : ℝ → ℝ → ℝ} {s : Shape} {x a y b : ℝ → ℝ}
    (f : Absorbing M d T u l h A P V J) (g : Absorbing M d T u m n G Q W K)
    (hd : 0 < d) (ht : 0 ≤ T) (hr : 0 < r) (freq : r^2 = M/d)
    (loss : ∀ t ∈ Icc 0 T, |l t - m t| + |h t - n t| ≤ r^2 * δ)
    (pos : ∀ j ∈ Icc 0 M, |P 0 j - Q 0 j| ≤ p)
    (vel : ∀ j ∈ Icc 0 M, |V 0 j - W 0 j| ≤ v)

include f g hd ht hr freq loss pos vel

private lemma margins
    (lo : K T 0 + r^2 * (radius r (p+δ) v T + δ) < 0)
    (hi : r^2 * (radius r (p+δ) v T + δ) < K T d) :
    J T 0 < 0 ∧ 0 < J T d ∧
      |(J T 0-l T) - (K T 0-m T)| ≤ r^2 * radius r (p+δ) v T ∧
      - (J T 0-l T) ∈ Icc (m T) (n T) := by
  have et := right_mem_Icc.mpr ht
  have o := (f T et).data T et
  have c := (g T et).data T et
  have e := loss T et
  have nz : 0 ≤ δ := nonneg_of_mul_nonneg_right
    ((add_nonneg (abs_nonneg _) (abs_nonneg _)).trans e) (sq_pos_of_pos hr)
  have np := (abs_nonneg _).trans (pos 0 (left_mem_Icc.mpr (o.nonneg.trans
    (o.live.trans o.cap))))
  have nv := (abs_nonneg _).trans (vel 0 (left_mem_Icc.mpr (o.nonneg.trans
    (o.live.trans o.cap))))
  have ns : 0 ≤ sinh (r*T) := by
    rw [sinh_eq]
    exact div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr
      (neg_le_self (mul_nonneg hr.le ht)))) two_pos.le
  have nr : 0 ≤ r^2 * radius r (p+δ) v T := by
    unfold radius
    have cp := cosh_pos (r*T)
    positivity
  have a₁ := le_abs_self (l T - m T)
  have a₂ := neg_le_abs (l T - m T)
  have b₁ := le_abs_self (h T - n T)
  have b₂ := neg_le_abs (h T - n T)
  have ol : max (l T) (m T) ≤ min (h T) (n T) := by
    apply max_le
    · exact le_min o.live (by linarith [c.trace,abs_nonneg (h T - n T)])
    · exact le_min (by linarith [c.trace,abs_nonneg (l T - m T)]) c.live
  have err := f.offset g hd ht hr freq loss pos vel ol
  obtain ⟨a',b'⟩ := abs_le.mp err
  refine ⟨by linarith [abs_nonneg (h T - n T)], ?_,err,?_,?_⟩
  · linarith [c.trace,o.trace,abs_nonneg (l T - m T)]
  · linarith [mul_nonneg (sq_nonneg r) nz]
  · linarith [c.trace,mul_nonneg (sq_nonneg r) nz]

/-- Interior existence does not require a cold branch, only reference margins. -/
lemma Absorbing.exists_paired (ch : ContinuousOn (J T) (Icc 0 d))
    (lo : K T 0 + r^2 * (radius r (p+δ) v T + δ) < 0)
    (hi : r^2 * (radius r (p+δ) v T + δ) < K T d) :
    ∃ z ∈ Ioo 0 d, J T z = 0 := by
  obtain ⟨neg,positive,_⟩ := margins f g hd ht hr freq loss pos vel lo hi
  obtain ⟨z,hz,e⟩ := intermediate_value_Icc hd.le ch
    (show (0:ℝ) ∈ Icc (J T 0) (J T d) from ⟨neg.le,positive.le⟩)
  exact ⟨z,⟨hz.1.lt_of_ne (fun a => neg.ne (a ▸ e)),
    hz.2.lt_of_ne (fun a => positive.ne' (a ▸ e))⟩,e⟩

/-! ## B. Singular inverse -/

/-- At a shared zero label only the offset difference enters the cubic inverse. -/
lemma Absorbing.paired_turn (ref : Reference s k d x a y b (K T))
    (lo : K T 0 + r^2 * (radius r (p+δ) v T + δ) < 0)
    (hi : r^2 * (radius r (p+δ) v T + δ) < K T d)
    (hw : w ∈ Ioo 0 d) (zero : J T w = 0) :
    let D := radius r (p+δ) v T
    6*k^4*(|w - x s.l| - (D-δ)) ≤ (r^2*D)^3 ∧
      6*k^4*|w - x s.l| ≤ 6*k^4*(D-δ) + M^2*(r^2*D) := by
  obtain ⟨neg,positive,err,live⟩ := margins f g hd ht hr freq loss pos vel lo hi
  have et := right_mem_Icc.mpr ht
  have A' := f T et
  have B' := g T et
  have o := A'.data T et
  have c := B'.data T et
  have cx : ContinuousOn (P T) (Icc (l T) (h T)) :=
    A'.cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hj => ⟨et,A'.labels ht hj⟩)
  obtain ⟨j,hj,e⟩ := o.zero_label cx neg positive ⟨hw.1.le,hw.2⟩ zero
  have val := o.field (A'.order T et) hj
  rw [e,zero] at val
  have jm : j ∈ Icc (m T) (n T) := (show -(J T 0-l T) = j by linarith) ▸ live
  have law := c.field (B'.order T et) jm
  have bound : |K T (Q T j)| ≤ r^2 * radius r (p+δ) v T := by
    rw [show K T (Q T j) = -((J T 0-l T) - (K T 0-m T)) by linarith,abs_neg]
    exact err
  have cap : |K T (Q T j)| ≤ M := by
    have center := c.gauss (x s.l) ⟨ref.join.location.2.2.1.le,ref.join.location.2.2.2⟩
    rw [ref.at_join] at center
    obtain ⟨u₁,u₂⟩ := c.rank.bounds (x s.l)
    have jM := B'.labels ht jm
    exact abs_le.mpr ⟨by linarith [jM.1],by linarith [jM.2]⟩
  have dist := f.stability g hd ht hr freq loss pos vel et
    (show j ∈ shared l h m n T from ⟨max_le hj.1 jm.1,le_min hj.2 jm.2⟩)
  rw [e] at dist
  have z := inverse ref (c.inside (B'.labels ht jm))
  have q := mul_le_mul_of_nonneg_left
    ((abs_sub_le w (Q T j) (x s.l)).trans (add_le_add_left dist _))
    (show 0 ≤ 6*k^4 by positivity)
  dsimp only
  constructor
  · linarith [pow_le_pow_left₀ (abs_nonneg _) bound 3]
  · have m' := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) cap 2) bound
      (abs_nonneg _) (sq_nonneg M)
    linarith

/-! ## C. Global bound -/

/-- The maximum of two linear budgets covers even disjoint survivor intervals.
The second budget uses only the gap diameter once a reference margin is exhausted. -/
lemma Absorbing.linear (ref : Reference s k d x a y b (K T))
    (hg : 0 < γ) (left : K T 0 ≤ -γ) (right : γ ≤ K T d)
    (hw : w ∈ Ioo 0 d) (zero : J T w = 0) :
    let D := radius r (p+δ) v T
    6*k^4*|w - x s.l| ≤ max (6*k^4*(D-δ) + M^2*(r^2*D))
      ((6*k^4*d/γ)*(r^2*(D+δ))) := by
  dsimp only
  rcases lt_or_ge (r^2*(radius r (p+δ) v T + δ)) γ with small | large
  · exact (f.paired_turn g hd ht hr freq loss pos vel ref (by linarith)
      (by linarith) hw zero).2.trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    obtain ⟨_,_,l',h'⟩ := ref.join.location
    have dist : |w-x s.l| ≤ d := abs_le.mpr ⟨by linarith [hw.1],by linarith [hw.2]⟩
    refine (mul_le_mul_of_nonneg_left dist (by positivity : 0 ≤ 6*k^4)).trans ?_
    exact (le_of_eq (div_mul_cancel₀ (6*k^4*d) hg.ne').symm).trans
      (mul_le_mul_of_nonneg_left large (by positivity))

end TwoStream.Charge
