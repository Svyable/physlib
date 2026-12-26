/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SpinRecombination

/-!
# Open spins with a quantum spectator

The same spin evolution acts on every block of an entangled joint state.

## i. Overview

Uniqueness for the constant generator follows by differentiating the
trajectory after applying the inverse flow. Extracting a spectator block
intertwines the lifted generator and the original one. This holds for the
off-diagonal blocks as well. Uniqueness then identifies blockwise action
with a positive evolution on the full system.

The joint trace bound follows by summing over the diagonal blocks.
No product-state assumption or bound on the finite spectator dimension
enters the argument.

## ii. Key results

- `flow_unique` identifies all differentiable solutions on the real line.
- `flow_complex` proves compatibility with complex scalar multiplication.
- `flow_cp` proves positivity after extension by any finite identity.
- `network_joint` applies the joint probability bound to anisotropic interactions.

## iii. Table of contents

- A. Uniqueness of evolution
- B. Spectator blocks
- C. Complete positivity and trace loss

## iv. References

The evolution and probability estimates are from
`QuantumInfo.Measurements.PositiveSpinFlow` and
`QuantumInfo.Measurements.SpinRecombination`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.OpenSpin

open Matrix NormedSpace
open scoped Matrix.Norms.Elementwise ComplexOrder

/-! ## A. Uniqueness of evolution -/

variable {D J A : Type*} [Fintype D] [Fintype J]

/-- Any differentiable trajectory satisfying the master equation is fixed by
its value at zero. The integrating factor is the inverse evolution. -/
lemma flow_unique (K : Op D) (L : J → Op D) (f : ℝ → Op D)
    (hf : ∀ t, HasDerivAt f (generator K L (f t)) t) (t : ℝ) :
    f t = flow K L t (f 0) := by
  have h (x : ℝ) : HasDerivAt (fun s ↦ flow K L (-s) (f s)) 0 x := by
    have hx := (hasDerivAt_exp_smul_const (generator K L) (-x)).scomp x
      (hasDerivAt_id' x).neg
    have hd := hx.clm_apply (hf x)
    simpa only [flow, Function.comp_def, Pi.neg_apply, neg_smul, one_smul,
      _root_.neg_apply, mul_apply_eq_comp, neg_add_cancel] using! hd
  have he := is_const_of_deriv_eq_zero (fun x ↦ (h x).differentiableAt)
    (fun x ↦ (h x).deriv) t 0
  have hr := congrArg (flow K L t) he
  rwa [← flow_add, add_neg_cancel, flow_zero, neg_zero, flow_zero] at hr

/-- The real-time propagator is complex linear in its initial matrix. -/
lemma flow_complex (K : Op D) (L : J → Op D) (t : ℝ) (c : ℂ) (ρ : Op D) :
    flow K L t (c • ρ) = c • flow K L t ρ := by
  have hg (X : Op D) : generator K L (c • X) = c • generator K L X := by
    simp only [generator, sandwich, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, smul_add, Finset.smul_sum, mul_smul_comm, smul_mul_assoc]
  have hd (s : ℝ) : HasDerivAt (fun x ↦ c • flow K L x ρ)
      (generator K L (c • flow K L s ρ)) s := by
    rw [hg]
    exact (flow_deriv K L ρ s).const_smul c
  simpa only [flow_zero] using (flow_unique K L _ hd t).symm

/-! ## B. Spectator blocks -/

variable [Fintype A]

/-- A block indexed by a pair of spectator basis states. -/
def slice (a b : A) : Op (D × A) →L[ℝ] Op D where
  toFun ρ := ρ.submatrix (fun i ↦ (i, a)) (fun i ↦ (i, b))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

variable [DecidableEq A]

lemma slice_left (a b : A) (K : Op D) (ρ : Op (D × A)) :
    slice a b (blockDiagonal (fun _ : A ↦ K) * ρ) = K * slice a b ρ := by
  apply Matrix.ext
  intro i j
  change (blockDiagonal (fun _ : A ↦ K) * ρ) (i, a) (j, b) = _
  simp [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]
  rfl

lemma slice_right (a b : A) (K : Op D) (ρ : Op (D × A)) :
    slice a b (ρ * blockDiagonal (fun _ : A ↦ K)) = slice a b ρ * K := by
  apply Matrix.ext
  intro i j
  change (ρ * blockDiagonal (fun _ : A ↦ K)) (i, a) (j, b) = _
  simp [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, mul_ite]
  rfl

lemma slice_generator (a b : A) (K : Op D) (L : J → Op D) (ρ : Op (D × A)) :
    slice a b (generator (blockDiagonal (fun _ : A ↦ K))
      (fun j ↦ blockDiagonal (fun _ : A ↦ L j)) ρ) = generator K L (slice a b ρ) := by
  simp only [generator, sandwich, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, map_add, map_sum, blockDiagonal_conjTranspose, slice_left, slice_right]

/-- Off-diagonal blocks obey the same evolution as diagonal blocks. -/
lemma slice_flow (a b : A) (K : Op D) (L : J → Op D) (ρ : Op (D × A)) (t : ℝ) :
    slice a b (flow (blockDiagonal (fun _ : A ↦ K)) (fun j ↦ blockDiagonal (fun _ : A ↦ L j)) t ρ) =
      flow K L t (slice a b ρ) := by
  let f := fun s : ℝ ↦ flow (blockDiagonal (fun _ : A ↦ K))
    (fun j ↦ blockDiagonal (fun _ : A ↦ L j)) s ρ
  have hd (s : ℝ) : HasDerivAt (slice a b ∘ f) (generator K L (slice a b (f s))) s := by
    have h := (slice a b).hasFDerivAt.comp_hasDerivAt s (flow_deriv
      (blockDiagonal (fun _ : A ↦ K)) (fun j ↦ blockDiagonal (fun _ : A ↦ L j)) ρ s)
    rw [← slice_generator]
    exact h
  simpa only [Function.comp_apply, f, flow_zero] using flow_unique K L (slice a b ∘ f) hd t

/-! ## C. Complete positivity and trace loss -/

omit [DecidableEq A] in
/-- Apply the same map independently to each block, including coherences. -/
def amplify (T : Map D) (ρ : Op (D × A)) : Op (D × A) :=
  Matrix.of fun i j ↦ T (slice i.2 j.2 ρ) i.1 j.1

lemma amplify_flow (K : Op D) (L : J → Op D) (t : ℝ) (ρ : Op (D × A)) :
    amplify (flow K L t) ρ =
      flow (blockDiagonal (fun _ : A ↦ K)) (fun j ↦ blockDiagonal (fun _ ↦ L j)) t ρ := by
  apply Matrix.ext
  rintro ⟨i, a⟩ ⟨j, b⟩
  exact congrArg (fun X : Op D ↦ X i j) (slice_flow a b K L ρ t).symm

variable [DecidableEq D]

omit [DecidableEq A] in
/-- Complete positivity, allowing arbitrary entanglement with a finite
spectator of any dimension. -/
lemma flow_cp (K : Op D) (L : J → Op D) {t : ℝ} (ht : 0 ≤ t) {ρ : Op (D × A)}
    (hρ : PosSemidef ρ) : PosSemidef (amplify (flow K L t) ρ) := by
  classical
  rw [amplify_flow]
  exact flow_positive _ _ ht _ hρ

omit [DecidableEq A] [DecidableEq D] in
lemma trace_blocks (ρ : Op (D × A)) : (trace ρ).re = ∑ a, (trace (slice a a ρ)).re := by
  rw [trace, Fintype.sum_prod_type, Finset.sum_comm, Complex.re_sum]
  rfl

omit [DecidableEq A] in
/-- Even on initially entangled states the surviving joint trace can only
decrease. The products leave the live system and all its spectator blocks. -/
lemma joint_budget {R : Type*} [Fintype R] {H : Op D} (hH : Hᴴ = H)
    (L : J → Op D) (B : R → Op D) {ρ : Op (D × A)} (hρ : PosSemidef ρ)
    {t : ℝ} (ht : 0 ≤ t) :
    PosSemidef (amplify (flow (drift H L B) L t) ρ) ∧
    (trace (amplify (flow (drift H L B) L t) ρ)).re ≤ (trace ρ).re := by
  refine ⟨flow_cp _ _ ht hρ, ?_⟩
  rw [trace_blocks, trace_blocks ρ]
  apply Finset.sum_le_sum
  intro a _
  have ha : PosSemidef (slice a a ρ) := hρ.submatrix (fun i ↦ (i, a))
  exact (budget hH L B ha ht).2

omit [DecidableEq A] [DecidableEq D] in
/-- The full anisotropic spin network, allowing arbitrary internal and
reaction channels, can act on one half of an entangled input. -/
lemma network_joint {σ E R : Type*} [Fintype σ] [DecidableEq σ] [Fintype E] [Fintype R]
    (z : σ → Fin 3 → ℝ) (edges : E → SpinNetwork.Bond σ)
    (L : J → Op (SpinNetwork.Config σ)) (B : R → Op (SpinNetwork.Config σ))
    {ρ : Op (SpinNetwork.Config σ × A)} (hρ : PosSemidef ρ) {t : ℝ} (ht : 0 ≤ t) :
    let T := flow (drift (SpinNetwork.hamiltonian z edges) L B) L t
    PosSemidef (amplify T ρ) ∧ (trace (amplify T ρ)).re ≤ (trace ρ).re :=
  joint_budget (SpinNetwork.hamiltonian_adjoint z edges) L B hρ ht

end GuessTrial.OpenSpin

end
