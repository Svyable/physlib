/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.AbsorbedMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turning stability from initial errors alone
A rank comparison on either side of a zero removes the boundary loss budget.

## i. Overview

Shift a test point by the full recorded position error toward the reference
zero. If the shift does not reach the zero, the offset estimate bounds the
reference field there. Its cubic inverse then bounds the distance remaining.
The full charge also bounds the field, giving a global linear estimate.

## ii. Key results

* `Absorbing.initial_turn` controls every interior zero.
* `Absorbing.initial_exists` guarantees an interior zero under a distance test.

## iii. Table of contents

- A. Shifted signs
- B. Turning stability
- C. Existence

## iv. References

Recorded transport comes from AbsorbedMotion and the singular inverse from CubicTransport.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Charge
open Set Real VirtualCathode

/-! ## A. Shifted signs -/

variable {M d U L B l h D E k w : ℝ} {F X H G Y K : ℝ → ℝ}
    {s : Shape} {x a y b : ℝ → ℝ}

private lemma signs (o : Escape M d U L B F X H) (c : Escape M d U l h G Y K)
    (ref : Reference s k d x a y b K) (nd : 0 ≤ D)
    (move : ∀ j ∈ Icc 0 M, |X j - Y j| ≤ D)
    (offset : |(H 0-L) - (K 0-l)| ≤ E) (hw : w ∈ Ico 0 d) :
    let R := 6*k^4*D + min (E^3) (M^2*E)
    (0 ≤ H w → 6*k^4*(x s.l-w) ≤ R) ∧ (H w ≤ 0 → 6*k^4*(w-x s.l) ≤ R) := by
  have ne := (abs_nonneg _).trans offset
  have low := ref.join.location.2.2.1
  have high := ref.join.location.2.2.2
  have join := c.gauss (x s.l) ⟨low.le,high⟩
  rw [ref.at_join] at join
  have center := c.rank.bounds (x s.l)
  have value := o.gauss w hw
  have h₀ := abs_le.mp offset
  have small : 0 ≤ min (E^3) (M^2*E) := le_min (by positivity) (by positivity)
  have cost (z : ℝ) (hz : z ∈ Ico 0 d) (e : |K z| ≤ E) :
      6*k^4*|z-x s.l| ≤ min (E^3) (M^2*E) := by
    have cap : |K z| ≤ M := abs_le.mpr
      ⟨by linarith [c.gauss z hz,c.rank.bounds z],by linarith [c.gauss z hz,c.rank.bounds z]⟩
    refine (inverse ref ⟨hz.1,hz.2.le⟩).trans (le_min (pow_le_pow_left₀ (abs_nonneg _) e 3) ?_)
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) cap 2) e (abs_nonneg _) (sq_nonneg M)
  dsimp only
  constructor
  · intro sign
    rcases lt_or_ge (w+D) (x s.l) with lt | le
    · have hz : w+D ∈ Ico 0 d := ⟨add_nonneg hw.1 nd,lt.trans high⟩
      have cmp := (c.rank.shift_iff (r := D) o.rank).mp
        (fun i hi im => by linarith [(abs_le.mp (move i ⟨hi.le,im⟩)).1]) w
      have e := cost (w+D) hz (abs_le.mpr
        ⟨by linarith [c.gauss _ hz],by linarith [c.gauss _ hz,c.rank.mono lt.le]⟩)
      rw [abs_of_neg (sub_neg.mpr lt)] at e
      linarith
    · linarith [mul_le_mul_of_nonneg_left (show x s.l-w ≤ D by linarith)
        (show 0 ≤ 6*k^4 by positivity)]
  · intro sign
    rcases lt_or_ge (x s.l) (w-D) with lt | le
    · have hz : w-D ∈ Ico 0 d := ⟨low.le.trans lt.le,(sub_le_self _ nd).trans_lt hw.2⟩
      have cmp := (o.rank.shift_iff (r := D) c.rank).mp
        (fun i hi im => by linarith [(abs_le.mp (move i ⟨hi.le,im⟩)).2]) (w-D)
      rw [sub_add_cancel] at cmp
      have e := cost (w-D) hz (abs_le.mpr
        ⟨by linarith [c.gauss _ hz,c.rank.mono lt.le],by linarith [c.gauss _ hz]⟩)
      rw [abs_of_pos (sub_pos.mpr lt)] at e
      linarith
    · linarith [mul_le_mul_of_nonneg_left (show w-x s.l ≤ D by linarith)
        (show 0 ≤ 6*k^4 by positivity)]

/-! ## B. Turning stability -/

variable {T r p v : ℝ} {u l₁ h₁ l₂ h₂ : ℝ → ℝ}
    {A P V J C Q W Z : ℝ → ℝ → ℝ}
    (f : Absorbing M d T u l₁ h₁ A P V J) (g : Absorbing M d T u l₂ h₂ C Q W Z)
    (hd : 0 < d) (ht : 0 ≤ T) (hr : 0 < r) (freq : r^2 = M/d)
    (pos : ∀ j ∈ Icc 0 M, |P 0 j - Q 0 j| ≤ p)
    (vel : ∀ j ∈ Icc 0 M, |V 0 j - W 0 j| ≤ v)
    (ref : Reference s k d x a y b (Z T))

include f g hd ht hr freq pos vel ref

private lemma bracket (hw : w ∈ Ico 0 d) :
    let D := radius r p v T
    let E := r^2*D
    let R := 6*k^4*D + min (E^3) (M^2*E)
    (0 ≤ J T w → 6*k^4*(x s.l-w) ≤ R) ∧ (J T w ≤ 0 → 6*k^4*(w-x s.l) ≤ R) := by
  have et := right_mem_Icc.mpr ht
  have o := (f T et).data T et
  have move := fun i hi => f.records g hd ht hr freq pos vel et (i := i) hi
  exact signs o ((g T et).data T et) ref
    ((abs_nonneg _).trans (move _ (left_mem_Icc.mpr (o.nonneg.trans (o.live.trans o.cap)))))
    move (f.feedback g hd ht hr freq pos vel et) hw

/-- The minimum keeps both the cubic correction and a global linear bound.
Neither the loss discrepancies nor a lower bound on electrode margins enter. -/
lemma Absorbing.initial_turn (hw : w ∈ Ioo 0 d) (zero : J T w = 0) :
    let D := radius r p v T
    let E := r^2*D
    6*k^4*|w-x s.l| ≤ 6*k^4*D + min (E^3) (M^2*E) := by
  have e := bracket f g hd ht hr freq pos vel ref (w := w) ⟨hw.1.le,hw.2⟩
  rcases le_total w (x s.l) with h | h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact e.1 zero.ge
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact e.2 zero.le

/-! ## C. Existence -/

/-- If the location budget fits on each side, a continuous observed field has a zero. -/
lemma Absorbing.initial_exists (ch : ContinuousOn (J T) (Icc 0 d))
    (small : let D := radius r p v T
             let E := r^2*D
             6*k^4*D + min (E^3) (M^2*E) < 6*k^4*min (x s.l) (d-x s.l)) :
    ∃ z ∈ Ioo 0 d, J T z = 0 := by
  dsimp only at small
  have hk : 0 < 6*k^4 := by have := ref.join.right.amplitude; positivity
  have neg : J T 0 < 0 := by
    by_contra! h
    have e := (bracket f g hd ht hr freq pos vel ref (w := 0) ⟨le_rfl,hd⟩).1 h
    linarith [mul_le_mul_of_nonneg_left (min_le_left (x s.l) (d-x s.l)) hk.le]
  let D := radius r p v T
  let R := 6*k^4*D + min ((r^2*D)^3) (M^2*(r^2*D))
  have lt : x s.l + R/(6*k^4) < d := by
    rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ hk]
    unfold R D
    linarith [mul_le_mul_of_nonneg_left (min_le_right (x s.l) (d-x s.l)) hk.le]
  obtain ⟨z,lo,hi⟩ := exists_between (max_lt hd lt)
  have hz := lt_of_le_of_lt (le_max_left _ _) lo
  have positive : 0 < J T z := by
    by_contra! h
    have e : 6*k^4*(z-x s.l) ≤ R :=
      (bracket f g hd ht hr freq pos vel ref (w := z) ⟨hz.le,hi⟩).2 h
    have a := lt_of_le_of_lt (le_max_right _ _) lo
    rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ hk] at a
    linarith
  obtain ⟨j,hj,eq⟩ := intermediate_value_Icc hz.le (ch.mono (Icc_subset_Icc le_rfl hi.le))
    (show (0:ℝ) ∈ Icc (J T 0) (J T z) from ⟨neg.le,positive.le⟩)
  exact ⟨j,⟨hj.1.lt_of_ne (by intro h; subst j; exact neg.ne eq),hj.2.trans_lt hi⟩,eq⟩

end TwoStream.Charge
