/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.NullContraction

/-!
# Boundary certificates for nine-probe null measurements
-/

@[expose] public section

namespace GeneralRelativity.NullContraction

/-- Dropping symmetry permits an antisymmetric tensor invisible to every quadratic reading. -/
theorem nonsymmetric_ambiguity :
    ∃ A : Matrix Index Index ℝ, A t x = 1 ∧ A x t = -1 ∧
      ∀ v, contract A v = 0 := by
  let A : Matrix Index Index ℝ :=
    Matrix.of fun i j => if i = t ∧ j = x then 1 else if i = x ∧ j = t then -1 else 0
  refine ⟨A, by norm_num [A, t, x], by norm_num [A, t, x], ?_⟩
  intro v
  norm_num [contract, A, t, x, Fintype.sum_sum_type, Fin.sum_univ_succ]
  ring

/-- Two different covariant matrices agree on any eight of the selected directions. -/
theorem eight_not_enough (k : Fin 9) :
    ∃ A : Matrix Index Index ℝ, (∀ i j, A i j = A j i) ∧
      (∀ j, j ≠ k → contract A (probe j) = contract 0 (probe j)) ∧
      ¬ (∃ c : ℝ, A = c • minkowskiMatrix (d := 3)) := by
  obtain ⟨A, hs, hk, hj⟩ := omitted_probe k
  refine ⟨A, hs, ?_, ?_⟩
  · intro j hne
    rw [hj j hne]
    simp [contract]
  · rintro ⟨c, hc⟩
    have hzero : contract A (probe k) = 0 := by
      have hn : contract (minkowskiMatrix (d := 3)) (probe k) = 0 :=
        (probe_future_null k).2
      rw [hc, contract_metric_multiple, hn, mul_zero]
    linarith

end GeneralRelativity.NullContraction
