/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringCost

/-!
# Six mixed response patterns and a seventh label

The mixed patterns remain mandatory even when the equal-sign patterns may disappear.

## i. Overview

Compare each mixed corner with the opposite equal-sign corner of the same
parity. The unknown third moment cancels. At higher visibility one of the
two equal-sign corners must also be hit, independently of the third moment.

## ii. Key results

- `Steering.pattern_margin` identifies the forced corners.
- `Steering.budget_count` gives the cardinality lower bounds.

## iii. Table of contents

- A. Sign orientation
- B. Injective selection
- C. Counting from observations

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {I : Type} [Fintype I] {p r s t x y z : I → ℝ} {v : ℝ}

/-! ## A. Sign orientation -/

/-- Always take all six mixed patterns, optionally including the positive diagonal. -/
def selectedSigns (extra : Bool) (j : Bool × Bool × Bool) : Prop :=
  j ≠ (false, false, false) ∧ (j = (true, true, true) → extra = true)

lemma pattern_margin {a b c d m : ℝ} (e : Bool)
    (ho : a + b + 2*d < 0 ∧ a + c + 2*d < 0 ∧ b + c + 2*d < 0)
    (he : e = true → 4*d < 1 + a + b + c)
    (hp : 0 ≤ corner a b c m 1 1 1) (hn : 0 ≤ corner a b c m (-1) (-1) (-1)) :
    ∃ q : ℝ, q ^ 2 = 1 ∧ ∀ i j k : Bool, selectedSigns e (i, j, k) →
      4*d < corner a b c m (q * spin i) (q * spin j) (q * spin k) := by
  obtain ⟨h1, h2, h3⟩ := ho
  unfold corner at hp hn
  rcases le_total 0 m with hm | hm
  · refine ⟨1, by norm_num, ?_⟩
    intro i j k h
    cases i <;> cases j <;> cases k <;>
      first | exact (h.1 rfl).elim | (norm_num [spin, corner]; linarith) |
        (norm_num [spin, corner]; linarith [he (h.2 rfl)])
  · refine ⟨-1, by norm_num, ?_⟩
    intro i j k h
    cases i <;> cases j <;> cases k <;>
      first | exact (h.1 rfl).elim | (norm_num [spin, corner]; linarith) |
        (norm_num [spin, corner]; linarith [he (h.2 rfl)])

/-! ## B. Injective selection -/

lemma selected_count {e : Bool} {q : ℝ}
    (hh : ∀ i j k : Bool, selectedSigns e (i, j, k) →
      ∃ l : I, Hits (q * spin i) (q * spin j) (q * spin k) (r l) (s l) (t l)) :
    (if e then 7 else 6) ≤ Fintype.card I := by
  letI : DecidablePred (selectedSigns e) := fun j => by unfold selectedSigns; infer_instance
  let J := {j : Bool × Bool × Bool // selectedSigns e j}
  have hit (j : J) : ∃ l : I, Hits (q * spin j.val.1) (q * spin j.val.2.1)
      (q * spin j.val.2.2) (r l) (s l) (t l) := hh _ _ _ j.property
  choose f hf using hit
  have hj : Fintype.card J = (if e then 7 else 6) := by
    unfold J
    cases e <;> decide +revert
  rw [← hj]
  apply Fintype.card_le_of_injective f
  intro i j hij
  have hi := hf i
  rw [hij] at hi
  exact Subtype.ext (Prod.ext (same_spin hi.1 (hf j).1)
    (Prod.ext (same_spin hi.2.1 (hf j).2.1) (same_spin hi.2.2 (hf j).2.2)))

/-! ## C. Counting from observations -/

lemma budget_count (e : Bool) (hv : 99/100 ≤ v) (h7 : e = true → 399/400 ≤ v)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (mr : ∑ i, p i * r i = 0) (ms : ∑ i, p i * s i = 0) (mt : ∑ i, p i * t i = 0)
    (hb : ∀ i, r i ^ 2 ≤ 1 ∧ s i ^ 2 ≤ 1 ∧ t i ^ 2 ≤ 1)
    (he : ∀ i, 4 * x i ^ 2 + 4 * y i ^ 2 + z i ^ 2 ≤ 9)
    (hr : pairMean p r x = v) (hs : pairMean p s y = v) (ht : pairMean p t z = v)
    (hsx : pairMean p s x = -v/4) (htx : pairMean p t x = -v/4)
    (hry : pairMean p r y = -v/4) (hty : pairMean p t y = -v/4) :
    (if e then 7 else 6) ≤ Fintype.card I := by
  have h := pair_budget hp hn hb he hr hs ht hsx htx hry hty
  have hl : SignLaw p r s t (fun i => signDefect (r i) (s i) (t i)) := by
    refine ⟨hp, hn, mr, ms, mt, hb, fun i => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hb i
    unfold signDefect
    exact ⟨by linarith, by linarith, by linarith⟩
  have h1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have h2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  obtain ⟨q, hq, ho⟩ := pattern_margin e (off_diagonal_gap h hv)
    (fun h' => diagonal_gap h (h7 h')) (defect_hit hl h1 h1 h1).1 (defect_hit hl h2 h2 h2).1
  have hq' (j : Bool) : (q * spin j) ^ 2 = 1 := by rw [mul_pow, hq, spin_square, one_mul]
  exact selected_count (e := e) (r := r) (s := s) (t := t) (q := q) fun i j k hj =>
    (defect_hit hl (hq' i) (hq' j) (hq' k)).2 (ho i j k hj)

end Steering
