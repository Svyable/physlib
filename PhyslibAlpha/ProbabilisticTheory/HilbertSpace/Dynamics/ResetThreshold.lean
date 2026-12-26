/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetDecision

/-!
# Finite decision at rate two for uniform reset

## i. Overview

The infinite grid condition at rate two reduces to the cardinality of the
index type. In every failing dimension any three distinct indices supply
a rational counterexample, with no gates.

## ii. Key results

- `dimension_iff` gives the sharp dimension threshold.
- `reject_three` verifies the explicit negative certificate.
- `levels_iff` decides the conjunction over the entire infinite grid.

## iii. Table of contents

- A. Dimension threshold
- B. Rational certificates

## iv. References

Uses the two-entry inequality and three-entry separation of ResetQutrit.
-/

@[expose] public section
open Finset
namespace QuantumRelaxation.UniformReset
open Grid
variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H)

/-! ## A. Dimension threshold -/

lemma dimension_iff {u : ℝ} (hu : 0 < u) (hn : ∑ _i : ι, u = 1) :
    Admissible e (fun _ => u) (refresh fun _ => u) 2 ↔ Fintype.card ι ≤ 2 := by
  classical
  constructor
  · intro ha
    by_contra! h
    obtain ⟨i,j,k,hij,hik,hjk⟩ := Fintype.two_lt_card_iff.mp h
    obtain ⟨hp,ht,hf⟩ := three_fail hu hn hij hik hjk
    exact hf.not_ge ((diagonal_iff e hu hn 2).mp ha _ hp ht)
  intro hs ρ hp
  exact two_pass e hu hn ρ hp (S := univ) (fun i hi => (hi (mem_univ i)).elim)
    (by simpa using hs)

/-! ## B. Rational certificates -/

variable [DecidableEq ι] [Nonempty ι]

/-- Exact decision on the uniform reset family at the specified rate two. -/
def acceptsTwo (ι : Type*) [Fintype ι] := decide (Fintype.card ι ≤ 2)

/-- Rational test with three changed eigenvalues and no basis rotation. -/
def sample (i j k : ι) : Code ι :=
  ([],fun a => if a = i then 3/2 * base ι a else
    if a = j ∨ a = k then 3/4 * base ι a else base ι a)

lemma sample_spectrum {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (state e (sample i j k)).p = triple (1/Fintype.card ι) i j k := by
  have ht := (three_fail (by positivity : (0:ℝ) < 1/Fintype.card ι)
    base_norm hij hik hjk).2.1
  have he (a : ι) : (positive ((sample i j k).2 a) : ℝ) =
      triple (1/Fintype.card ι) i j k a := by
    have hb := base_pos a
    have hp : 0 < (sample i j k).2 a := by
      simp only [sample]
      split_ifs <;> positivity
    simp only [positive,hp,↓reduceIte]
    simp only [sample,base,triple]
    split_ifs <;> push_cast <;> rfl
  funext a
  simp only [state,he,ht,div_one]

include e in
lemma reject_three {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    passes (base ι) (fun _ => base ι) 2 (sample i j k) = false := by
  have hu : (0:ℝ) < 1/Fintype.card ι := by positivity
  have hh := check_iff e (sample i j k) 0
  rw [show query 0 = 2 by norm_num [query],show target 0 = 2 by norm_num [target]] at hh
  obtain ⟨hd,hi⟩ := spectral e hu base_norm _ (state_pos e (sample i j k))
  rw [← Bool.not_eq_true,hh,hd,hi,sample_spectrum e hij hik hjk]
  exact (three_fail hu base_norm hij hik hjk).2.2.not_ge

include e in
lemma levels_iff :
    (∀ n, level (base ι) (fun _ => base ι) 2 n = true) ↔ acceptsTwo ι = true := by
  rw [all_levels_iff e _ _ _ base_pos (fun i j => mul_comm _ _),acceptsTwo,decide_eq_true_eq]
  have he : (fun i => (base ι i : ℝ)) = (fun _ : ι => (1:ℝ)/Fintype.card ι) := by
    funext i
    simp [base]
  rw [he]
  exact dimension_iff e (by positivity) base_norm

end QuantumRelaxation.UniformReset
