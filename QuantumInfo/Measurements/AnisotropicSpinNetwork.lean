/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.FinCases
public import QuantumInfo.Measurements.BinarySensorCapacity

/-!
# Anisotropic spin networks

Full three-axis coupling tensors act on arbitrary finite sets of spin-half sites.

## i. Overview

In angular frequency units, a bond is a sum of nine products of spin
components with real coefficients. The hyperfine convention puts the
electron first. All interactions preserve the configuration of spectators.
Sites can label either electron of any radical pair or a nucleus. The same
construction accommodates interactions between pairs. The static model
includes local effective fields but no chemical loss or environmental bath.

## ii. Key results

- `frozen_iff` characterizes absence of nuclear flips for a single tensor.
- `hamiltonian_adjoint` proves Hermiticity of the entire network.
- `exchange` isolates a two-site transition in arbitrary local fields.

## iii. Table of contents

- A. Spin operators
- B. Nuclear transitions
- C. Interacting radical pairs

## iv. References

For background see "Role of Exchange and Dipolar Interactions in the Radical Pair
Model of the Avian Magnetic Compass", https://pmc.ncbi.nlm.nih.gov/articles/PMC2242753/.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.SpinNetwork

open Matrix Kronecker Complex

/-! ## A. Spin operators -/

/-- Spin one half in angular momentum units, in the up and down basis.
The three components are ordered x, y, z. -/
def spin : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1/2; 1/2, 0]
  | 1 => !![0, -I/2; I/2, 0]
  | 2 => !![1/2, 0; 0, -1/2]

lemma spin_adjoint (i : Fin 3) : (spin i)ᴴ = spin i := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [spin]

/-- Full real interaction tensor. Neither symmetry nor diagonality is required. -/
abbrev Tensor := Matrix (Fin 3) (Fin 3) ℝ

/-- Bilinear interaction, with the first index acting on the electron and
the second acting on the nucleus in a hyperfine application. -/
def block (A : Tensor) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ i, ∑ j, (A i j : ℂ) • (spin i ⊗ₖ spin j)

lemma block_adjoint (A : Tensor) : (block A)ᴴ = block A := by
  simp only [block, conjTranspose_sum, conjTranspose_smul, conjTranspose_kronecker,
    spin_adjoint, star_def, conj_ofReal]

/-! ## B. Nuclear transitions -/

/-- Electron and nucleus both go from up to down. -/
lemma parallel_flip (A : Tensor) :
    block A (1, 1) (0, 0) = ((A 0 0 : ℂ) - A 1 1 + ((A 0 1 : ℂ) + A 1 0) * I) / 4 := by
  simp [block, Fin.sum_univ_three, Matrix.sum_apply, Matrix.smul_apply, spin]
  ring_nf
  simp [I_sq]
  ring

/-- Electron and nucleus exchange their spin projections. -/
lemma exchange_flip (A : Tensor) :
    block A (0, 1) (1, 0) = ((A 0 0 : ℂ) + A 1 1 + ((A 0 1 : ℂ) - A 1 0) * I) / 4 := by
  simp [block, Fin.sum_univ_three, Matrix.sum_apply, Matrix.smul_apply, spin]
  ring_nf
  simp [I_sq]
  ring

/-- Nuclear flip with the electron remaining up. -/
lemma single_flip (A : Tensor) :
    block A (0, 1) (0, 0) = ((A 2 0 : ℂ) + (A 2 1 : ℂ) * I) / 4 := by
  simp [block, Fin.sum_univ_three, Matrix.sum_apply, Matrix.smul_apply, spin]
  ring

/-- Exact criterion for an interaction to preserve the nuclear projection.
All transverse nuclear columns must vanish. -/
lemma frozen_iff (A : Tensor) :
    (∀ u v : Fin 2, block A (u, 1) (v, 0) = 0) ↔ ∀ i, A i 0 = 0 ∧ A i 1 = 0 := by
  constructor
  · intro h
    have ha := h 1 0
    have hb := h 0 1
    have hc := h 0 0
    rw [parallel_flip] at ha
    rw [exchange_flip] at hb
    rw [single_flip] at hc
    norm_num [Complex.ext_iff] at ha hb hc
    intro i
    fin_cases i <;> constructor <;> norm_num <;> linarith
  · intro h u v
    have hx (i) := (h i).1
    have hy (i) := (h i).2
    simp [block, Matrix.sum_apply, Fin.sum_univ_three, hx, hy, spin]

/-! ## C. Interacting radical pairs -/

/-- Two electrons for each radical pair and a separate index for nuclei. -/
abbrev Site (P N : Type*) := (P × Bool) ⊕ N

/-- Computational basis for a spin network. -/
abbrev Config (σ : Type*) := σ → Fin 2

/-- A two-site coupling can represent a hyperfine tensor, intrapair exchange,
or a link between electrons of distinct pairs. -/
structure Bond (σ : Type*) where
  left : σ
  right : σ
  distinct : left ≠ right
  tensor : Tensor

variable {σ : Type*}

open scoped Classical

/-- Embed a tensor interaction by acting as the identity on all spectators. -/
def link (b : Bond σ) : Matrix (Config σ) (Config σ) ℂ :=
  Matrix.of fun u v ↦ if ∀ k, k ≠ b.left → k ≠ b.right → u k = v k then
    block b.tensor (u b.left, u b.right) (v b.left, v b.right) else 0

lemma link_adjoint (b : Bond σ) : (link b)ᴴ = link b := by
  ext u v
  have he : (∀ k, k ≠ b.left → k ≠ b.right → v k = u k) ↔
      (∀ k, k ≠ b.left → k ≠ b.right → u k = v k) :=
    ⟨fun h k h₁ h₂ ↦ (h k h₁ h₂).symm, fun h k h₁ h₂ ↦ (h k h₁ h₂).symm⟩
  simp only [link, conjTranspose_apply, of_apply, he]
  split
  · exact congrArg (fun M ↦ M (u b.left, u b.right) (v b.left, v b.right))
      (block_adjoint b.tensor)
  · exact star_zero _

/-- A local component of the Zeeman interaction. -/
def localSpin (k : σ) (i : Fin 3) : Matrix (Config σ) (Config σ) ℂ :=
  Matrix.of fun u v ↦ if ∀ j, j ≠ k → u j = v j then spin i (u k) (v k) else 0

lemma local_adjoint (k : σ) (i : Fin 3) : (localSpin k i)ᴴ = localSpin k i := by
  ext u v
  have he : (∀ j, j ≠ k → v j = u j) ↔ (∀ j, j ≠ k → u j = v j) :=
    ⟨fun h j hj ↦ (h j hj).symm, fun h j hj ↦ (h j hj).symm⟩
  simp only [localSpin, conjTranspose_apply, of_apply, he]
  split
  · exact congrArg (fun M ↦ M (u k) (v k)) (spin_adjoint i)
  · exact star_zero _

/-- Time-independent Hamiltonian in angular frequency units. Each spin has
its own effective Zeeman vector. Each edge has its own full interaction tensor. -/
def hamiltonian {E : Type*} [Fintype σ] [Fintype E] (z : σ → Fin 3 → ℝ)
    (edges : E → Bond σ) : Matrix (Config σ) (Config σ) ℂ :=
  (∑ k, ∑ i, (z k i : ℂ) • localSpin k i) + ∑ e, link (edges e)

lemma hamiltonian_adjoint {E : Type*} [Fintype σ] [Fintype E] (z : σ → Fin 3 → ℝ)
    (edges : E → Bond σ) : (hamiltonian z edges)ᴴ = hamiltonian z edges := by
  simp only [hamiltonian, conjTranspose_add, conjTranspose_sum, conjTranspose_smul,
    local_adjoint, link_adjoint, star_def, conj_ofReal]

/-- Coupling an electron to a nucleus. -/
def hyperfine {P N : Type*} (p : P) (e : Bool) (n : N) (A : Tensor) : Bond (Site P N) :=
  ⟨.inl (p, e), .inr n, by simp, A⟩

/-- Direct coupling between two radical pairs, one electron from each. -/
def between {P N : Type*} {p q : P} (hp : p ≠ q) (e f : Bool) (A : Tensor) :
    Bond (Site P N) :=
  ⟨.inl (p, e), .inl (q, f), by simp [hp], A⟩

/-- A simultaneous flip has zero matrix element under every one-site term. -/
lemma isolated_zero {i j : σ} (hij : i ≠ j) {u v : Config σ}
    (hi : u i ≠ v i) (hj : u j ≠ v j) (k : σ) (d : Fin 3) :
    localSpin k d u v = 0 := by
  have h : ¬ ∀ l, l ≠ k → u l = v l := by
    intro he
    by_cases hk : i = k
    · exact hj (he j (hk ▸ hij.symm))
    · exact hi (he i hk)
  exact ite_eq_right h

/-- In a network with one bond, the exchange amplitude is independent of all
local fields. In particular this transition is available across radical pairs. -/
lemma exchange [Fintype σ] (b : Bond σ) (z : σ → Fin 3 → ℝ) {u v : Config σ}
    (hu : u b.left = 0) (hv : v b.left = 1) (hu' : u b.right = 1) (hv' : v b.right = 0)
    (hs : ∀ k, k ≠ b.left → k ≠ b.right → u k = v k) :
    hamiltonian z (fun _ : Unit ↦ b) u v =
      ((b.tensor 0 0 : ℂ) + b.tensor 1 1 + ((b.tensor 0 1 : ℂ) - b.tensor 1 0) * I) / 4 := by
  have hi : u b.left ≠ v b.left := by simp [hu, hv]
  have hj : u b.right ≠ v b.right := by simp [hu', hv']
  simp only [hamiltonian, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    isolated_zero b.distinct hi hj, smul_zero, Finset.sum_const_zero, zero_add,
    Fintype.sum_unique]
  rw [link, of_apply, ite_eq_left hs, hu, hv, hu', hv', exchange_flip]

end GuessTrial.SpinNetwork

end
