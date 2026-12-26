/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Physlib.Electromagnetism.ThreeDimension.Observation

/-!
# Invisible waves on detector arrays

Bounds for fixed sets of stationary detectors in three dimensions.

## i. Overview

Choose propagation directions perpendicular to a common line direction.
Each exponential profile then has the same time dependence and is constant
along every parallel line. The electric polarizations are parallel and the
magnetic polarizations lie in a plane. Each line therefore costs at most three
linear constraints. A Vandermonde argument excludes global cancellation.

## ii. Key results

- `four_le_invisible` gives a lower bound for every nonempty array.

## iii. Table of contents

- A. Geometry of a transverse family
- B. Polarization
- C. Detector constraints

## iv. References

* None.
-/

@[expose] public noncomputable section

namespace Electromagnetism.ThreeDimension

open Space Time ClassicalMechanics InnerProductSpace
open scoped Matrix

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-!
## A. Geometry of a transverse family
-/

/-- Wave counts realizing a nonzero field with zero electric and magnetic
records throughout the detector set. -/
def invisibleCounts (F : FreeSpace) (D : Set Space) : Set ℕ :=
  {n | ∃ w : Fin n → VacuumWave F,
    (∀ x ∈ D, ∀ t, (∑ i, planeWave (w i).e F.c (w i).dir t x) = 0 ∧
      (∑ i, planeWave (w i).b F.c (w i).dir t x) = 0) ∧
    ∃ t y, ¬ ((∑ i, planeWave (w i).e F.c (w i).dir t y) = 0 ∧
      (∑ i, planeWave (w i).b F.c (w i).dir t y) = 0)}

/-- A single detector already rules out every count below four. -/
lemma four_le_invisible {F : FreeSpace} {D : Set Space} (hne : D.Nonempty)
    {n : ℕ} (h : n ∈ invisibleCounts F D) : 4 ≤ n := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨w, hw, t, y, hy⟩ := h
  exact (least_invisible_count F).2 ⟨w, x, hw x hx, t, y, hy⟩

private lemma normal_pair (x y : Space) :
    ∃ u : Space, ‖u‖ = 1 ∧ ⟪x, u⟫_ℝ = 0 ∧ ⟪y, u⟫_ℝ = 0 := by
  classical
  have h : Submodule.span ℝ ({x, y} : Set Space) ≠ ⊤ := by
    apply ne_of_lt
    apply span_lt_top_of_card_lt_finrank
    rw [Space.finrank_eq_dim]
    by_cases hxy : x = y <;> simp [hxy]
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (mt Submodule.orthogonal_eq_bot_iff.mp h)
  have hp := (Submodule.mem_orthogonal _ _).mp hv
  refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv0, ?_, ?_⟩
  · rw [real_inner_smul_right, hp x (Submodule.subset_span (by simp)), mul_zero]
  · rw [real_inner_smul_right, hp y (Submodule.subset_span (by simp)), mul_zero]

private structure Frame (n : Space) where
  u : Space
  v : Space
  hu : ‖u‖ = 1
  hv : ‖v‖ = 1
  nu : ⟪n, u⟫_ℝ = 0
  nv : ⟪n, v⟫_ℝ = 0
  uv : ⟪u, v⟫_ℝ = 0

private lemma frame_exists (n : Space) : Nonempty (Frame n) := by
  obtain ⟨u, hu, nu, _⟩ := normal_pair n n
  obtain ⟨v, hv, nv, uv⟩ := normal_pair n u
  exact ⟨⟨u, v, hu, hv, nu, nv, uv⟩⟩

private def first (i : ℕ) : ℝ := ((i : ℝ) + 1)⁻¹
private def second (i : ℕ) : ℝ := Real.sqrt (1 - first i ^ 2)

private lemma circle (i : ℕ) : first i ^ 2 + second i ^ 2 = 1 := by
  have h : first i ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have hp : 0 ≤ first i := by unfold first; positivity
  unfold second
  rw [Real.sq_sqrt (by nlinarith)]
  ring

variable {n : Space}

private def ray (r : Frame n) (i : ℕ) : Direction where
  unit := first i • r.u + second i • r.v
  norm := by
    have h := norm_nonneg (first i • r.u + second i • r.v)
    have hs := real_inner_self_eq_norm_sq (first i • r.u + second i • r.v)
    rw [inner_add_left, inner_add_right, inner_add_right] at hs
    have vu : ⟪r.v, r.u⟫_ℝ = 0 := by rw [real_inner_comm, r.uv]
    simp only [real_inner_smul_left, real_inner_smul_right, r.uv, vu,
      real_inner_self_eq_norm_sq, r.hu, r.hv] at hs
    nlinarith [circle i]

private lemma ray_normal (r : Frame n) (i : ℕ) : ⟪n, (ray r i).unit⟫_ℝ = 0 := by
  simp [ray, inner_add_right, real_inner_smul_right, r.nu, r.nv]

private lemma ray_first (r : Frame n) (i : ℕ) : ⟪r.u, (ray r i).unit⟫_ℝ = first i := by
  simp [ray, inner_add_right, real_inner_smul_right, r.uv, real_inner_self_eq_norm_sq, r.hu]

/-!
## B. Polarization
-/

private def electricAxis (F : FreeSpace) (n : Space) : V :=
  WithLp.toLp 2 (fun i => F.c.1 * n i)

private def magneticAxis (s n : Space) : V := WithLp.toLp 2 (s.val ⨯₃ n.val)

private lemma cross_index (x y : Fin 3 → ℝ) (i : Fin 3) :
    (x ⨯₃ y) i = x (i+1) * y (i+2) - x (i+2) * y (i+1) := by
  fin_cases i <;> rfl

private lemma transverse_wave (F : FreeSpace) (s : Direction) (h : ⟪n, s.unit⟫_ℝ = 0)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    VacuumFields F (planeWave (fun z => f z • electricAxis F n) F.c s)
      (planeWave (fun z => f z • magneticAxis s.unit n) F.c s) := by
  have hs : s.unit.val ⬝ᵥ s.unit.val = 1 := by
    simpa [dotProduct, sq] using Space.direction_unit_sq_sum s
  have hn : s.unit.val ⬝ᵥ n.val = 0 := by
    rw [dotProduct_comm]
    exact (Space.inner_eq_sum n s.unit).symm.trans h
  refine polarized_vacuum F s _ _ ?_ ?_ ?_ ?_ hf
  · change (∑ i, s.unit i * (F.c.1 * n i)) = 0
    simp_rw [mul_left_comm (s.unit _) F.c.1]
    rw [← Finset.mul_sum]
    exact (congrArg (fun z : ℝ => F.c.1 * z) hn).trans (mul_zero _)
  · exact dot_self_cross s.unit.val n.val
  · intro i
    have he := cross_cross_eq_smul_sub_smul' s.unit.val s.unit.val n.val
    rw [hn, hs, zero_smul, one_smul, zero_sub] at he
    have hi := congrFun he i
    rw [cross_index, Pi.neg_apply] at hi
    have hc : F.μ₀ * F.ε₀ * F.c.1 * F.c.1 = 1 := by
      rw [mul_assoc (F.μ₀ * F.ε₀), ← sq, F.c_sq]
      field_simp
    refine hi.trans ?_
    change -n i = -(F.μ₀ * F.ε₀ * F.c.1) * (F.c.1 * n i)
    rw [neg_mul, ← mul_assoc, hc, one_mul]
  · intro i
    simp only [electricAxis, magneticAxis, PiLp.toLp_apply, cross_index]
    ring

private def beam (F : FreeSpace) (r : Frame n) (i : ℕ) (a : ℝ) : VacuumWave F where
  dir := ray r i
  e z := (a * Real.exp z) • electricAxis F n
  b z := (a * Real.exp z) • magneticAxis (ray r i).unit n
  de := by fun_prop
  db := by fun_prop
  laws := transverse_wave F _ (ray_normal r i) (f := fun z => a * Real.exp z) (by fun_prop)

/-!
## C. Detector constraints
-/

private lemma magnetic_split (r : Frame n) (i : ℕ) :
    magneticAxis (ray r i).unit n =
      first i • magneticAxis r.u n + second i • magneticAxis r.v n := by
  apply PiLp.ext
  intro j
  simp only [magneticAxis, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, cross_index, ray, Space.add_apply, Space.smul_apply]
  ring

private lemma weights {k : ℕ} (r : Frame n) (p : Fin k → Space) :
    ∃ a : Fin (3 * k + 1) → ℝ, a ≠ 0 ∧ ∀ j : Fin k,
      (∑ i, a i * Real.exp ⟪p j, (ray r i.val).unit⟫_ℝ) = 0 ∧
      (∑ i, a i * Real.exp ⟪p j, (ray r i.val).unit⟫_ℝ * first i.val) = 0 ∧
      (∑ i, a i * Real.exp ⟪p j, (ray r i.val).unit⟫_ℝ * second i.val) = 0 := by
  let col := fun (i : Fin (3 * k + 1)) (j : Fin k) =>
    let z := Real.exp ⟪p j, (ray r i.val).unit⟫_ℝ
    ![z, z * first i.val, z * second i.val]
  have h : ¬LinearIndependent ℝ col := by
    intro hi
    have hd := hi.fintype_card_le_finrank
    simp [Module.finrank_pi_fintype, mul_comm] at hd
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp h
  refine ⟨a, fun hz => hi (congrFun hz i), fun j => ?_⟩
  have eq (l : Fin 3) := congrFun (congrFun ha j) l
  exact ⟨by simpa [col, Finset.sum_apply] using eq 0,
    by simpa [col, Finset.sum_apply, mul_assoc] using eq 1,
    by simpa [col, Finset.sum_apply, mul_assoc] using eq 2⟩

private lemma survives {m : ℕ} (F : FreeSpace) (hn : n ≠ 0)
    (r : Frame n) (a : Fin m → ℝ) (ha : a ≠ 0) :
    ∃ y : Space, (∑ i, planeWave (beam F r i.val (a i)).e F.c (ray r i.val) 0 y) ≠ 0 := by
  have he : electricAxis F n ≠ 0 := by
    intro hz
    apply hn
    apply Space.eq_of_apply
    intro j
    have hj := congrArg (fun v : V => v j) hz
    simpa [electricAxis, F.c.val_ne_zero] using hj
  by_contra! h
  apply ha
  have hinj : Function.Injective (fun i : Fin m => Real.exp (first i.val)) := by
    intro i j hij
    apply Fin.ext
    simpa [first] using hij
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj
  intro j
  have hz := h ((j.val : ℝ) • r.u)
  have hphase (i : Fin m) :
      ⟪(j.val : ℝ) • r.u, (ray r i.val).unit⟫_ℝ - F.c.1 * (0 : Time).val =
      (j.val : ℝ) * first i.val := by
    rw [real_inner_smul_left, ray_first, Time.zero_val, mul_zero, sub_zero]
  change (∑ i, (a i * Real.exp (⟪(j.val : ℝ) • r.u, (ray r i.val).unit⟫_ℝ -
    F.c.1 * (0 : Time).val)) • electricAxis F n) = 0 at hz
  simp_rw [hphase, Real.exp_nat_mul] at hz
  rw [← Finset.sum_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_right he

private lemma cancels {m : ℕ} (F : FreeSpace) (r : Frame n) (a : Fin m → ℝ)
    (p : Space)
    (h₀ : (∑ i, a i * Real.exp ⟪p, (ray r i.val).unit⟫_ℝ) = 0)
    (h₁ : (∑ i, a i * Real.exp ⟪p, (ray r i.val).unit⟫_ℝ * first i.val) = 0)
    (h₂ : (∑ i, a i * Real.exp ⟪p, (ray r i.val).unit⟫_ℝ * second i.val) = 0)
    (t : Time) (l : ℝ) :
    (∑ i, planeWave (beam F r i.val (a i)).e F.c (ray r i.val) t (p + l • n)) = 0 ∧
    (∑ i, planeWave (beam F r i.val (a i)).b F.c (ray r i.val) t (p + l • n)) = 0 := by
  let z := fun i : Fin m => a i * Real.exp ⟪p, (ray r i.val).unit⟫_ℝ
  let u := Real.exp (-(F.c.1 * t.val))
  have hp (i : Fin m) :
      a i * Real.exp (⟪p + l • n, (ray r i.val).unit⟫_ℝ - F.c.1 * t.val) = u * z i := by
    rw [inner_add_left, real_inner_smul_left, ray_normal, mul_zero, add_zero,
      sub_eq_add_neg, Real.exp_add]
    unfold u z
    ring
  change (∑ i, (a i * Real.exp (⟪p + l • n, (ray r i.val).unit⟫_ℝ -
    F.c.1 * t.val)) • electricAxis F n) = 0 ∧
    (∑ i, (a i * Real.exp (⟪p + l • n, (ray r i.val).unit⟫_ℝ -
      F.c.1 * t.val)) • magneticAxis (ray r i.val).unit n) = 0
  simp_rw [hp, mul_smul, ← Finset.smul_sum]
  constructor
  · rw [← Finset.sum_smul, show ∑ i, z i = 0 from h₀, zero_smul, smul_zero]
  · simp_rw [magnetic_split, smul_add, smul_smul]
    rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul,
      show (∑ i, z i * first i.val) = 0 from h₁,
      show (∑ i, z i * second i.val) = 0 from h₂, zero_smul, zero_smul, add_zero, smul_zero]

end Electromagnetism.ThreeDimension
