/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropyBracket
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropyDephasing

/-!
# Sharp obstruction to completeness of population and cut certificates

## i. Overview

On two sites a single diagonal jump can double the quantum constant while
preserving the output of every cut search, including the filtered brackets
at every tolerance. The factor two is optimal for the uniform qubit with
fixed off-diagonal rate.

## ii. Key results

- `same_brackets` compares the executable searches at arbitrary tolerance.
- `separation` exhibits two reversible inputs and their sharp constants.
- `sharp_ratio` bounds the ambiguity for every choice of diagonal rates.

## iii. Table of contents

- A. Rational instances
- B. Search outputs
- C. Quantum separation

## iv. References

Uses the exact uniform qubit formula from QubitEntropy.
-/

@[expose] public section
open Finset ReversibleFlow
namespace QuantumRelaxation.Blindness
open Cut Qubit

/-! ## A. Rational instances -/

/-- Identical stationary distribution in both instances. -/
def mass (_ : Fin 2) : ℚ := 1/2

/-- Unit jumps in either direction with an optional jump at site one. -/
def jump (c : ℚ) (i j : Fin 2) : ℚ := if i = j then (if i = 0 then 0 else c) else 1

lemma cast_jump (c : ℚ) :
    (fun i j => (jump c i j : ℝ)) = rates 1 0 c := by
  funext i j
  simp [jump,rates,apply_ite Rat.cast]

lemma cast_mass : (fun i => (mass i : ℝ)) = half := by
  funext i
  norm_num [mass,half]

lemma reversible {c : ℝ} (hc : 0 ≤ c) : Network half (rates 1 0 c) (1/2) 1 := by
  refine ⟨by norm_num,by norm_num,fun _ => le_rfl,by norm_num [half,Fin.sum_univ_two],
    ?_,?_,?_,?_⟩
  · intro i j
    unfold rates
    split_ifs <;> linarith
  · intro i j
    by_cases he : i = j
    · subst j
      rfl
    simp [rates,half,he,Ne.symm he]
  · intro x hx
    norm_num [quadratic,production,Fin.sum_univ_two,half,rates] at hx ⊢
    rw [show x 0 = -x 1 by linarith]
    nlinarith [sq_nonneg (x 1)]
  · intro i
    fin_cases i <;> norm_num [rates,Fin.sum_univ_two]; linarith

/-! ## B. Search outputs -/

lemma same_flux (c : ℚ) (s : Fin 2 → Bool) :
    Cut.flux mass (jump c) s = Cut.flux mass (jump 0) s := by
  unfold Cut.flux
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    by_cases he : i = j <;> simp [jump,he]

lemma same_scores (c : ℚ) : scores mass (jump c) = scores mass (jump 0) := by
  simp only [scores,same_flux c]

lemma same_trial (c : ℚ) (s : Fin 2 → Bool) (a : ℚ) :
    trial mass (jump c) s a = trial mass (jump 0) s a := by
  funext i
  simp only [trial,same_flux c]

private lemma row {c : ℚ} (hc : 0 ≤ c) (a : ℚ) :
    (∀ i, 2*a ≤ ∑ j, jump c i j) ↔ a ≤ 1/2 := by
  constructor
  · intro h
    have hi := h 0
    norm_num [jump,Fin.sum_univ_two] at hi
    linarith
  intro ha i
  fin_cases i <;> norm_num [jump,Fin.sum_univ_two] <;> linarith

private lemma small {c : ℚ} (hc : c = 0 ∨ 1 ≤ c) (s : Fin 2 → Bool) {a : ℚ}
    (ha : a ≤ 1/2) : a ∈ scales mass (jump c) s ↔ a = 0 ∨ a = 1/2 := by
  simp only [scales,mem_insert,mem_union,mem_image]
  constructor
  · rintro (hz | ⟨i,_,rfl⟩ | ⟨⟨i,j⟩,_,rfl⟩)
    · exact Or.inl hz
    · fin_cases i <;> norm_num [jump,Fin.sum_univ_two] at ha ⊢; grind
    · fin_cases i <;> fin_cases j <;> norm_num [jump,mass] at ha ⊢ <;>
        (try split_ifs at *) <;> rcases hc with hc | hc <;> first | left; exact hc | linarith
  rintro (rfl | rfl)
  · exact Or.inl rfl
  exact Or.inr (Or.inl ⟨0,mem_univ _,by norm_num [Fin.sum_univ_two,jump]⟩)

private lemma comparison (c : ℚ) (s : Fin 2 → Bool) (a : ℚ) :
    (∀ i j, i ≠ j → a * mass j * (if s i = s j then 3 else 1) ≤ jump c i j) ↔
    (∀ i j, i ≠ j → a * mass j * (if s i = s j then 3 else 1) ≤ jump 0 i j) := by
  constructor <;> intro h i j hij <;> simpa [jump,hij] using h i j hij

lemma same_brackets (ε : ℚ) : brackets mass (jump 2) ε = brackets mass (jump 0) ε := by
  unfold brackets
  refine biUnion_congr rfl fun s _ => ?_
  congr 1
  ext a
  simp only [mem_filter,same_flux 2,comparison 2,row (by norm_num : (0:ℚ) ≤ 2),
    row (le_refl (0:ℚ))]
  by_cases ha : a ≤ 1/2
  · rw [small (Or.inr (by norm_num : (1:ℚ) ≤ 2)) s ha,small (Or.inl rfl) s ha]
  simp only [ha,false_and,and_false]

/-! ## C. Quantum separation -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis (Fin 2) ℂ H)

lemma separation :
    Network half (rates 1 0 0) (1/2) 1 ∧ Network half (rates 1 0 2) (1/2) 1 ∧
    (∀ p, classicalI half (rates 1 0 2) p = classicalI half (rates 1 0 0) p) ∧
    optimum e half (rates 1 0 0) = 2 ∧ optimum e half (rates 1 0 2) = 4 := by
  refine ⟨reversible le_rfl,reversible (by norm_num),?_,?_,?_⟩
  · intro p
    have he : rates 1 0 2 = Dephasing.add (rates 1 0 0) (fun i => if i = 0 then 0 else 2) := by
      funext i j
      by_cases he : i = j <;> simp [rates,Dephasing.add,he]
    rw [he,Dephasing.population]
  · rw [exact_qubit e (by norm_num : (0:ℝ) < 1) le_rfl le_rfl]
    norm_num [sharp]
  · rw [exact_qubit e (by norm_num : (0:ℝ) < 1) le_rfl (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [sharp]

lemma sharp_ratio {a b c u v : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    optimum e half (rates a b c) ≤ 2 * optimum e half (rates a u v) := by
  rw [exact_qubit e ha hb hc,exact_qubit e ha hu hv]
  unfold sharp
  exact (min_le_left _ _).trans (by
    have hl : 2*a ≤ min (4*a) (2*a+u+v) := le_min (by linarith) (by linarith)
    linarith)

end QuantumRelaxation.Blindness
