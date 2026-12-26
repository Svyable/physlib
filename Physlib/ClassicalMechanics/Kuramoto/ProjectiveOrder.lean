/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.Basic
public import Physlib.QuantumMechanics.HilbertSpaces.VectorState
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Projective geometry of finite classical phase configurations

The squared Kuramoto order is an exact normalized overlap of finite phase vectors.

## i. Overview

The squared order parameter is precisely the normalized squared complex overlap
with the all-ones reference vector. The same configuration defines a
ray and native Physlib vector state, invariant under common phase shift.

The chordal variance identity expresses the loss of squared order by
the average pairwise squared distance between unit phasors. It is an
exact geometric embedding of classical data, not an assertion of quantum
dynamics or a physical identification of the two models.

The two endpoints are attained by identical and antipodal phases.

## ii. Key results

- `phaseOrder_shift`: the scalar order is invariant under common phase shift.
- `phaseRay_shift`: a common phase shift preserves the projective ray.
- `phaseVectorState_shift`: the native vector state is likewise invariant.
- `phaseOrder_sq_eq_overlap`: squared order equals normalized squared overlap.
- `one_sub_phaseOrder_sq`: exact normalized pairwise chordal variance.

## iii. Table of contents

- A. Phase factors and scalar order
- B. Projective phase representation
- C. Chordal variance and exact endpoints

## iv. References

The native phase model is in `Physlib.ClassicalMechanics.Kuramoto.Basic`.
The native ray-state construction is in
`Physlib.QuantumMechanics.HilbertSpaces.VectorState`.
-/

@[expose] public section

open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace ClassicalMechanics.KuramotoNetwork

variable {ι : Type} [Fintype ι]

/-!
## A. Phase factors and scalar order
-/

/-- The unit complex phasor associated with a lifted real angle. -/
noncomputable def phasor (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

lemma phasor_norm (t : ℝ) : ‖phasor t‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I t

lemma phasor_ne_zero (t : ℝ) : phasor t ≠ 0 := by
  intro h
  have hn := phasor_norm t
  rw [h, norm_zero] at hn
  norm_num at hn

lemma phasor_add (t c : ℝ) : phasor (t + c) = phasor t * phasor c := by
  simp only [phasor, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Kuramoto order, defined directly on the phase input of the native
network model. -/
noncomputable def phaseOrder (θ : ι → ℝ) : ℝ :=
  ‖∑ i, phasor (θ i)‖ / (Fintype.card ι : ℝ)

/-- The common-origin shift rotates the order-vector without changing
the order scalar. -/
lemma phaseOrder_shift (θ : ι → ℝ) (c : ℝ) :
    phaseOrder (fun i ↦ θ i + c) = phaseOrder θ := by
  simp only [phaseOrder, phasor_add, ← Finset.sum_mul, norm_mul, phasor_norm, mul_one]

/-!
## B. Projective phase representation
-/

/-- The unscaled Hilbert-space representative. Normalized overlap is
independent of the choice of nonzero scalar representative. -/
noncomputable def phaseVector (θ : ι → ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i ↦ phasor (θ i))

/-- The all-ones coherent reference vector. -/
noncomputable def coherentVector : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℂ))

lemma phaseVector_norm_sq (θ : ι → ℝ) : ‖phaseVector θ‖ ^ 2 = Fintype.card ι := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [phaseVector, phasor_norm]

lemma coherentVector_norm_sq : ‖(coherentVector : EuclideanSpace ℂ ι)‖ ^ 2 =
    Fintype.card ι := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [coherentVector]

lemma phaseVector_ne_zero [Nonempty ι] (θ : ι → ℝ) : phaseVector θ ≠ 0 := by
  intro h
  have hs := phaseVector_norm_sq θ
  rw [h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hs.symm

/-- The native Mathlib projective ray of the classical configuration. -/
noncomputable def phaseRay [Nonempty ι] (θ : ι → ℝ) :
    ℙ ℂ (EuclideanSpace ℂ ι) :=
  Projectivization.mk ℂ (phaseVector θ) (phaseVector_ne_zero θ)

omit [Fintype ι] in
lemma phaseVector_shift (θ : ι → ℝ) (c : ℝ) :
    phaseVector (fun i ↦ θ i + c) = phasor c • phaseVector θ := by
  apply (WithLp.equiv 2 _).injective
  funext i
  change phasor (θ i + c) = phasor c * phasor (θ i)
  rw [phasor_add, mul_comm]

/-- A common phase shift is an exact ray symmetry. -/
lemma phaseRay_shift [Nonempty ι] (θ : ι → ℝ) (c : ℝ) :
    phaseRay (fun i ↦ θ i + c) = phaseRay θ := by
  unfold phaseRay
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  exact ⟨phasor c, (phaseVector_shift θ c).symm⟩

/-- The same action preserves both the native network vector field and
its projective phase representation. -/
lemma phaseVelocity_and_ray_shift [Nonempty ι] (S : KuramotoNetwork ι)
    (θ : ι → ℝ) (c : ℝ) :
    S.phaseVelocity (fun i ↦ θ i + c) = S.phaseVelocity θ ∧
      phaseRay (fun i ↦ θ i + c) = phaseRay θ :=
  ⟨funext (S.phaseVelocity_shift θ c), phaseRay_shift θ c⟩

set_option maxHeartbeats 2000000 in
/-- The existing Physlib vector-state construction is also invariant
under this classical common-origin action. -/
lemma phaseVectorState_shift [Nonempty ι] (θ : ι → ℝ) (c : ℝ) :
    QuantumMechanics.vectorState (H := EuclideanSpace ℂ ι) (phaseRay (fun i ↦ θ i + c)) =
      QuantumMechanics.vectorState (H := EuclideanSpace ℂ ι) (phaseRay θ) := by
  rw [phaseRay_shift]

lemma coherent_inner_phaseVector (θ : ι → ℝ) :
    ⟪(coherentVector : EuclideanSpace ℂ ι), phaseVector θ⟫_ℂ = ∑ i, phasor (θ i) := by
  rw [coherentVector, phaseVector, EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct]

/-- Exact normalized overlap, avoiding any special choice of unit-vector
representative. -/
lemma phaseOrder_sq_eq_overlap (θ : ι → ℝ) :
    phaseOrder θ ^ 2 =
      ‖⟪(coherentVector : EuclideanSpace ℂ ι), phaseVector θ⟫_ℂ‖ ^ 2 /
        (‖(coherentVector : EuclideanSpace ℂ ι)‖ ^ 2 * ‖phaseVector θ‖ ^ 2) := by
  rw [coherent_inner_phaseVector, coherentVector_norm_sq, phaseVector_norm_sq, phaseOrder, div_pow]
  ring

/-!
## C. Chordal variance and exact endpoints
-/

private lemma pair_sq_sum (x : ι → ℝ) :
    (∑ i, ∑ j, (x i - x j)^2) =
      2 * (Fintype.card ι : ℝ) * (∑ i, (x i)^2) - 2 * (∑ i, x i)^2 := by
  have h1 : (∑ i, ∑ _j : ι, (x i)^2) =
      (Fintype.card ι : ℝ) * ∑ i, (x i)^2 := by
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have h2 : (∑ _i : ι, ∑ j, (x j)^2) =
      (Fintype.card ι : ℝ) * ∑ j, (x j)^2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have h3 : (∑ i, ∑ j, 2 * x i * x j) = 2 * (∑ i, x i)^2 := by
    calc
      _ = ∑ i, (2 * x i) * ∑ j, x j :=
        Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
  calc
    _ = ∑ i, ∑ j, ((x i)^2 + (x j)^2 - 2 * x i * x j) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3]
      ring

/-- Unnormalized chordal sum identity. This also holds for the empty
configuration. -/
lemma phase_chordal_sum (θ : ι → ℝ) :
    (∑ i, ∑ j, ‖phasor (θ i) - phasor (θ j)‖ ^ 2) =
      2 * (Fintype.card ι : ℝ)^2 - 2 * ‖∑ i, phasor (θ i)‖ ^ 2 := by
  let x := fun i ↦ (phasor (θ i)).re
  let y := fun i ↦ (phasor (θ i)).im
  have hn (i : ι) : (x i)^2 + (y i)^2 = 1 := by
    change (phasor (θ i)).re ^ 2 + (phasor (θ i)).im ^ 2 = 1
    rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, phasor_norm, one_pow]
  have hs : (∑ i, (x i)^2) + (∑ i, (y i)^2) = Fintype.card ι := by
    rw [← Finset.sum_add_distrib]
    simp [hn]
  have hre : (∑ i, phasor (θ i)).re = ∑ i, x i :=
    map_sum Complex.reAddGroupHom _ _
  have him : (∑ i, phasor (θ i)).im = ∑ i, y i :=
    map_sum Complex.imAddGroupHom _ _
  have hnorm : ‖∑ i, phasor (θ i)‖ ^ 2 = (∑ i, x i)^2 + (∑ i, y i)^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    ring
  calc
    _ = ∑ i, ∑ j, ((x i - x j)^2 + (y i - y j)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
      change (x i - x j) * (x i - x j) + (y i - y j) * (y i - y j) = _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, pair_sq_sum, hnorm]
      linear_combination 2 * (Fintype.card ι : ℝ) * hs

/-- The exact normalized chordal variance identity. -/
lemma one_sub_phaseOrder_sq [Nonempty ι] (θ : ι → ℝ) :
    1 - phaseOrder θ ^ 2 =
      (∑ i, ∑ j, ‖phasor (θ i) - phasor (θ j)‖ ^ 2) /
        (2 * (Fintype.card ι : ℝ)^2) := by
  rw [phase_chordal_sum, phaseOrder, div_pow]
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- The coherent state attains order one. -/
lemma phaseOrder_constant [Nonempty ι] (t : ℝ) :
    phaseOrder (fun _ : ι ↦ t) = 1 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [phaseOrder, Finset.sum_const, nsmul_eq_mul, phasor_norm, hn]

/-- Opposite phases attain zero order even though both unit phasors
are individually nonzero. -/
lemma phaseOrder_antipodal : phaseOrder (fun i : Bool ↦ if i then 0 else Real.pi) = 0 := by
  have hu : (Finset.univ : Finset Bool) = {true, false} := by decide
  simp [phaseOrder, hu, phasor, Complex.exp_pi_mul_I]

end ClassicalMechanics.KuramotoNetwork
