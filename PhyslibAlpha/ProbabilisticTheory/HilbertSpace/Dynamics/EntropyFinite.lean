/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropyBlindness
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ExactEntropyTest

/-!
# Limits of fixed finite quantum entropy tests

## i. Overview

Each faithful qubit state with positive entropy has strict slack at the
optimum. Any fixed finite family therefore admits a rational false positive,
even with arbitrary coherent frames. For the executable grid this means
every prefix can pass a rate which a later level rejects.

## ii. Key results

- `finite_slack` applies to any finite family of faithful states.
- `late_failure` rules out a universal finite stopping level for the unit qubit.
- `interval_width` bounds the precision of every sound cut-based interval.

## iii. Table of contents

- A. Finite slack
- B. Delayed refutations
- C. Cut information

## iv. References

Combines strict qubit dissipation with the rational grid refutation theorem.
-/

@[expose] public section
open Finset
namespace QuantumRelaxation.Blindness
open Grid Qubit Cut

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis (Fin 2) ℂ H)

/-! ## A. Finite slack -/

lemma finite_slack {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    {J : Type*} (ρ : J → Density (Fin 2) H) (hp : ∀ j i, 0 < (ρ j).p i)
    (S : Finset J) :
    ∃ t : ℚ, optimum e half (rates a b c) < t ∧
      ∀ j ∈ S, (t : ℝ) * relative e (ρ j) half ≤ dissipation e (ρ j) half (rates a b c) := by
  classical
  have hq (i) : 0 < half i := by norm_num [half]
  have hr (i j) : 0 ≤ rates a b c i j := by unfold rates; split_ifs <;> linarith
  have had := (sharp_constant e hq (by norm_num [half,Fin.sum_univ_two]) hr).1
  rw [exact_qubit e ha hb hc] at had ⊢
  let D := fun j => relative e (ρ j) half
  let I := fun j => dissipation e (ρ j) half (rates a b c)
  have aux (F : Finset J) : ∃ u : ℝ, sharp a b c < u ∧
      ∀ j ∈ F, 0 < D j → u * D j ≤ I j := by
    induction F using Finset.induction_on with
    | empty => exact ⟨sharp a b c + 1,by linarith,by simp⟩
    | @insert i F _ ih =>
      obtain ⟨u,hu,ht⟩ := ih
      by_cases hi : 0 < D i
      · have hlt : sharp a b c < I i / D i :=
          (lt_div_iff₀ hi).mpr (strict_qubit e (ρ i) ha hb hc (hp i) hi)
        refine ⟨min u (I i / D i),lt_min hu hlt,?_⟩
        intro j hj hd
        rcases mem_insert.mp hj with rfl | h
        · exact (le_div_iff₀ hd).mp (min_le_right _ _)
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hd.le).trans (ht j h hd)
      refine ⟨u,hu,?_⟩
      intro j hj hd
      rcases mem_insert.mp hj with rfl | h
      · exact (hi hd).elim
      exact ht j h hd
  obtain ⟨u,hu,ht⟩ := aux S
  obtain ⟨t,hlo,hhi⟩ := exists_rat_btwn hu
  refine ⟨t,hlo,?_⟩
  intro j hj
  by_cases hd : 0 < D j
  · exact (mul_le_mul_of_nonneg_right hhi.le hd.le).trans (ht j hj hd)
  exact (mul_le_mul_of_nonpos_right hlo.le (le_of_not_gt hd)).trans (had (ρ j) (hp j))

/-! ## B. Delayed refutations -/

include e in
lemma late_failure (N : ℕ) :
    ∃ t : ℚ, 2 < t ∧ (∀ k ≤ N, level mass (jump 0) t k = true) ∧
      ∃ k > N, level mass (jump 0) t k = false := by
  have hq (i) : 0 < mass i := by norm_num [mass]
  have hb (i j) : mass i * jump 0 i j = mass j * jump 0 j i := by
    simp [mass,jump,eq_comm]
  obtain ⟨t,ht,hpass⟩ := finite_slack e (by norm_num : (0:ℝ) < 1) le_rfl le_rfl
    (state e) (state_pos e) ((range (N+1)).biUnion (tests (Fin 2)))
  have he := (separation e).2.2.2.1
  have hprefix (k) (hk : k ≤ N) : level mass (jump 0) t k = true := by
    rw [level,decide_eq_true_eq]
    intro w hw
    rw [passes_iff e _ _ _ _ hq hb,cast_mass,cast_jump,Rat.cast_zero]
    exact hpass w (mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),hw⟩)
  have hr (i j) : 0 ≤ jump 0 i j := by unfold jump; split_ifs <;> norm_num
  have hn : ∑ i, mass i = 1 := by norm_num [Fin.sum_univ_two,mass]
  have hx := refutation_iff e mass (jump 0) hq hn hr hb t
  rw [cast_mass,cast_jump,Rat.cast_zero] at hx
  obtain ⟨k,hk⟩ := hx.mpr ht
  rw [he] at ht
  refine ⟨t,by exact_mod_cast ht,hprefix,k,?_,hk⟩
  exact lt_of_not_ge fun h => by simp [hprefix k h] at hk

/-! ## C. Cut information -/

/-- All bracket tolerances and all scores together still leave width at least two. -/
lemma interval_width
    (L U : Finset ℚ → (ℚ → Finset ((Fin 2 → Bool) × ℚ)) → ℝ)
    (sound : ∀ c : ℚ, 0 ≤ c →
      optimum e half (rates 1 0 c) ∈ Set.Icc
        (L (scores mass (jump c)) (brackets mass (jump c)))
        (U (scores mass (jump c)) (brackets mass (jump c)))) :
    2 ≤ U (scores mass (jump 0)) (brackets mass (jump 0)) -
      L (scores mass (jump 0)) (brackets mass (jump 0)) := by
  have hl := (sound 0 le_rfl).1
  have hu := (sound 2 (by norm_num)).2
  rw [Rat.cast_zero,(separation e).2.2.2.1] at hl
  rw [Rat.cast_ofNat,(separation e).2.2.2.2,same_scores 2,funext same_brackets] at hu
  linarith

end QuantumRelaxation.Blindness
