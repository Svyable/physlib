/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.SignedDetour
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.FinCases

/-!
# Exact signed-detour controls for Kuramoto networks

A physical five-cycle exhibits a negative cosine yet a positive transverse linear energy.

## i. Overview

The five natural frequencies coincide, all cycle couplings are positive,
and the actual sine vector field vanishes at the chosen phases in the
rotating frame. One cosine is negative, but the positive detour pays
for it. The quadratic form is strictly positive on nonconstant
perturbations. This is not a nonlinear stability theorem.

A positive path has a sharp closing-edge threshold. Two overlapping
negative-edge detours demonstrate why separate checks do not compose.

## ii. Key results

- `regression_locked`: actual phase-locked configuration.
- `regression_detour_bound`: physical negative cosine is certified.
- `regression_positive_nonconstant`: positive energy on nonconstant perturbations.
- `four_edge_path_exact_cutoff`: equality threshold for a positive path.
- `two_chord_counterexample`: overlapping-detour control.

## iii. Table of contents

- A. Exact five-cycle regression
- B. Sharp path cutoff and overlapping-detour counterexample

## iv. References

The signed-energy and detour certificate are in
`Physlib.ClassicalMechanics.Kuramoto.SignedDetour`.
-/

@[expose] public section

namespace ClassicalMechanics.KuramotoNetwork

/-!
## A. Exact five-cycle regression
-/

/-- A first-quadrant angle with rational sine and cosine. -/
noncomputable def regressionAngle : ℝ := Real.arccos (5/13)

private lemma regressionAngle_cos : Real.cos regressionAngle = 5/13 := by
  rw [regressionAngle, Real.cos_arccos] <;> norm_num

private lemma regressionAngle_sin : Real.sin regressionAngle = 12/13 := by
  rw [regressionAngle, Real.sin_arccos, show 1 - (5/13 : ℝ)^2 = (12/13)^2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12/13)]

private lemma regressionAngle_cos_four : Real.cos (4 * regressionAngle) = -(239/28561) := by
  rw [show 4 * regressionAngle = 2 * (2 * regressionAngle) by ring,
    Real.cos_two_mul, Real.cos_two_mul, regressionAngle_cos]
  norm_num

private lemma regressionAngle_sin_four : Real.sin (4 * regressionAngle) = -(28560/28561) := by
  rw [show 4 * regressionAngle = 2 * (2 * regressionAngle) by ring,
    Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul, regressionAngle_sin,
    regressionAngle_cos]
  norm_num

/-- Five oscillators with equal frequencies and positive cycle couplings. -/
noncomputable def regressionNetwork : KuramotoNetwork (Fin 5) where
  frequency := fun _ ↦ 0
  coupling := fun i j ↦
    if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
    else if (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) then 2197/2380 else 0
  coupling_nonneg := by intro i j; split_ifs <;> norm_num
  coupling_symm := by intro i j; fin_cases i <;> fin_cases j <;> norm_num

/-- Real lifts of equally spaced consecutive phases. -/
noncomputable def regressionPhases (i : Fin 5) : ℝ :=
  (i.val : ℝ) * regressionAngle

private lemma regression_delta (i j : Fin 5) :
    regressionPhases j - regressionPhases i =
      ((j.val : ℝ) - i.val) * regressionAngle := by
  unfold regressionPhases
  ring

/-- No frequency tuning is needed: the actual sine velocity vanishes
at every vertex of the example in its zero-mean rotating frame. -/
lemma regression_locked (i : Fin 5) :
    regressionNetwork.phaseVelocity regressionPhases i = 0 := by
  fin_cases i <;>
    norm_num [phaseVelocity, regressionNetwork, Fin.sum_univ_succ, regression_delta,
      Real.sin_neg, regressionAngle_sin, regressionAngle_sin_four]

/-- The consecutive positive edges and closing negative stiffness. -/
lemma regression_stiffness (i j : Fin 5) (h : i < j) :
    regressionNetwork.stiffness regressionPhases i j =
      if i.val + 1 = j.val then 5/13
      else if i = 0 ∧ j = 4 then -(239/30940) else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [stiffness, regressionNetwork, regression_delta, Real.cos_neg,
      regressionAngle_cos, regressionAngle_cos_four] at *

/-- The positive backbone path traverses the four consecutive edges. -/
def regressionPath : (⊤ : SimpleGraph (Fin 5)).Walk 0 4 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide)
    (.cons (v := 3) (by decide) (.cons (v := 4) (by decide) .nil)))

/-- The certificate applies to a physically locked five-cycle with a
negative cosine on one positively coupled edge. -/
lemma regression_detour_bound (x : Fin 5 → ℝ) :
    (1 - (239/30940 : ℝ) * (52/5)) *
      regressionNetwork.backboneEnergy regressionPhases x (0,4) ≤
        regressionNetwork.signedEnergy regressionPhases x := by
  have hR : regressionNetwork.detourResistance regressionPhases regressionPath = 52/5 := by
    norm_num [detourResistance, regressionPath, SimpleGraph.Walk.darts_cons,
      regression_stiffness]
  rw [← hR]
  apply regressionNetwork.single_negative_detour_le regressionPhases x regressionPath
    (by decide) _ (by norm_num)
  · rw [regression_stiffness 0 4 (by decide)]
    norm_num
  · rintro ⟨i,j⟩ he
    have hij : i < j := (Finset.mem_filter.mp (Finset.mem_of_mem_erase he)).2
    have hne : (i,j) ≠ (0,4) := Finset.ne_of_mem_erase he
    rw [regression_stiffness i j hij]
    split_ifs with h₁ h₂
    · norm_num
    · exact (hne (Prod.ext h₂.1 h₂.2)).elim
    · norm_num
  · intro d hd
    simp [regressionPath] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      norm_num [regression_stiffness]
  · intro d hd
    simp [regressionPath, SimpleGraph.Walk.darts_cons] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      norm_num [edgeRep, orientedPairs]
  · norm_num [regressionPath, edgeRep]

private lemma regression_backbone_nonneg (e : Fin 5 × Fin 5)
    (he : e ∈ (orientedPairs (Fin 5)).erase (0,4)) :
    0 ≤ regressionNetwork.stiffness regressionPhases e.1 e.2 := by
  rcases e with ⟨i,j⟩
  have hij : i < j := (Finset.mem_filter.mp (Finset.mem_of_mem_erase he)).2
  have hne : (i,j) ≠ (0,4) := Finset.ne_of_mem_erase he
  rw [regression_stiffness i j hij]
  split_ifs with h₁ h₂
  · norm_num
  · exact (hne (Prod.ext h₂.1 h₂.2)).elim
  · norm_num

/-- Strict positivity of the actual negative-Jacobian form on every
nonconstant perturbation of the locked five-cycle. This is a linear
energy statement; no nonlinear behavior at the cutoff is asserted. -/
lemma regression_positive_nonconstant (x : Fin 5 → ℝ)
    (hx : ∃ i j, x i ≠ x j) :
    0 < regressionNetwork.signedEnergy regressionPhases x := by
  have hadj : ∀ i j : Fin 5, i.val + 1 = j.val → x i ≠ x j →
      0 < regressionNetwork.backboneEnergy regressionPhases x (0,4) := by
    intro i j hij hne
    have hlt : i < j := by exact_mod_cast (show i.val < j.val by omega)
    have he : (i,j) ∈ (orientedPairs (Fin 5)).erase (0,4) := by
      rw [Finset.mem_erase]
      refine ⟨?_, by simp [orientedPairs, hlt]⟩
      intro h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      change i = 0 at h₁
      change j = 4 at h₂
      rw [h₁, h₂] at hij
      norm_num at hij
    have hw : 0 < regressionNetwork.stiffness regressionPhases i j := by
      rw [regression_stiffness i j hlt, ite_eq_left hij]
      norm_num
    exact regressionNetwork.backboneEnergy_pos_of_edge_diff regressionPhases x
      (0,4) (i,j) regression_backbone_nonneg he hw hne
  have hE : 0 < regressionNetwork.backboneEnergy regressionPhases x (0,4) := by
    by_contra! hn
    have h01 : x 0 = x 1 := by
      by_contra h
      exact (not_lt_of_ge hn) (hadj 0 1 (by decide) h)
    have h12 : x 1 = x 2 := by
      by_contra h
      exact (not_lt_of_ge hn) (hadj 1 2 (by decide) h)
    have h23 : x 2 = x 3 := by
      by_contra h
      exact (not_lt_of_ge hn) (hadj 2 3 (by decide) h)
    have h34 : x 3 = x 4 := by
      by_contra h
      exact (not_lt_of_ge hn) (hadj 3 4 (by decide) h)
    have hc (k : Fin 5) : x k = x 0 := by
      fin_cases k
      · rfl
      · exact h01.symm
      · exact h12.symm.trans h01.symm
      · exact h23.symm.trans (h12.symm.trans h01.symm)
      · exact h34.symm.trans (h23.symm.trans (h12.symm.trans h01.symm))
    obtain ⟨i,j,hij⟩ := hx
    exact hij ((hc i).trans (hc j).symm)
  exact (mul_pos (by norm_num : 0 < (1 - (239/30940 : ℝ) * (52/5))) hE).trans_le
    (regression_detour_bound x)

/-!
## B. Sharp path cutoff and overlapping-detour counterexample
-/

/-- The exact threshold on a positive four-edge path with common
stiffness w and a single negative closing edge of magnitude κ.
The equality witness has consecutive unit drops. -/
lemma four_edge_path_exact_cutoff (w κ : ℝ) (_hw : 0 < w) (hκ : 0 ≤ κ) :
    (∀ x : Fin 5 → ℝ, 0 ≤
      w * ((x 0 - x 1)^2 + (x 1 - x 2)^2 + (x 2 - x 3)^2 + (x 3 - x 4)^2) -
        κ * (x 0 - x 4)^2) ↔ κ ≤ w/4 := by
  constructor
  · intro h
    have he := h (fun i ↦ (i.val : ℝ))
    norm_num at he
    linarith
  · intro h x
    let a := x 0 - x 1
    let b := x 1 - x 2
    let c := x 2 - x 3
    let d := x 3 - x 4
    have ht : x 0 - x 4 = a+b+c+d := by dsimp [a,b,c,d]; ring
    have hC : (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
      nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
        sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]
    have hc : 0 ≤ w - 4*κ := by linarith
    have hs : 0 ≤ a^2+b^2+c^2+d^2 := by positivity
    rw [ht]
    change 0 ≤ w*(a^2+b^2+c^2+d^2) - κ*(a+b+c+d)^2
    nlinarith [mul_nonneg hc hs, mul_le_mul_of_nonneg_left hC hκ]

/-- Exact overlapping-detour falsifier in a signed quadratic form.
Each chord individually fits the unit path budget, yet their joint
negative contribution exceeds the shared path energy. -/
lemma two_chord_counterexample :
    let x : Fin 4 → ℝ := fun i ↦ i.val
    (2/5 : ℝ) * 2 < 1 ∧
      ((x 0 - x 1)^2 + (x 1 - x 2)^2 + (x 2 - x 3)^2) -
        (2/5 : ℝ) * ((x 0 - x 2)^2 + (x 1 - x 3)^2) = -(1/5) := by
  norm_num

end ClassicalMechanics.KuramotoNetwork
