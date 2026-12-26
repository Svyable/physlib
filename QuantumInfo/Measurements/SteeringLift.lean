/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Matrix.Order

/-!
# Lifting positive decompositions to a measurement

Every finite positive decomposition of a Gram matrix lifts to effects summing to the identity.

## i. Overview

For a rectangular amplitude matrix `V`, the receiver's marginal is `V * Vᴴ`.
A section on its range suffices to pull the target blocks back to the sender.
The missing part of the identity is positive and invisible to the receiver.
Assigning it to one outcome completes the measurement even when the marginal is singular.

## ii. Key results

- `Steering.lift_decomposition` constructs normalized effects realizing all target blocks.

## iii. Table of contents

- A. A section on the support
- B. Positive blocks and their support
- C. Completing the measurement

## iv. References

* None.

-/

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder

namespace Steering

variable {A D X : Type*} [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq D]

/-! ## A. A section on the support -/

/-- Extend a right inverse on the range to a linear map on the whole space. -/
lemma exists_section (R : Matrix D D ℂ) : ∃ H : Matrix D D ℂ, R * H * R = R := by
  let f := Matrix.mulVecLin R
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨k, hk⟩ := g.exists_extend
  refine ⟨LinearMap.toMatrix' k, Matrix.mulVecLin_injective ?_⟩
  rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix']
  apply LinearMap.ext
  intro x
  change f (k (f.range.subtype (f.rangeRestrict x))) = f x
  rw [show k (f.range.subtype (f.rangeRestrict x)) = g (f.rangeRestrict x) from
    LinearMap.congr_fun hk _]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))

/-- The section can be chosen so that its sender-side product is an orthogonal projector. -/
lemma support_section (V : Matrix D A ℂ) :
    ∃ G : Matrix A D ℂ, V * G * V = V ∧
      G * V * (G * V)ᴴ = G * V ∧ (1 - G * V).PosSemidef := by
  obtain ⟨H, hH⟩ := exists_section (V * Vᴴ)
  let G := Vᴴ * H
  have hv : V * G * V = V := by
    have h : (V * G - 1) * (V * Vᴴ) = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul,
        show V * G = V * Vᴴ * H from (Matrix.mul_assoc _ _ _).symm,
        hH, sub_self]
    exact sub_eq_zero.mp (by
      simpa only [Matrix.sub_mul, Matrix.one_mul] using
        (mul_self_mul_conjTranspose_eq_zero V _).mp h)
  have hp : (G * V)ᴴ * (G * V) = G * V := by
    have h : (G * V)ᴴ * Vᴴ = Vᴴ := by
      rw [← conjTranspose_mul, ← Matrix.mul_assoc, hv]
    change (G * V)ᴴ * (Vᴴ * H * V) = Vᴴ * H * V
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h]
  have hs : (G * V)ᴴ = G * V := by
    calc
      _ = ((G * V)ᴴ * (G * V))ᴴ := congrArg Matrix.conjTranspose hp.symm
      _ = G * V := by rw [conjTranspose_mul, conjTranspose_conjTranspose, hp]
  have hi : G * V * (G * V) = G * V := by rwa [hs] at hp
  refine ⟨G, hv, by rw [hs, hi], ?_⟩
  have hd := posSemidef_self_mul_conjTranspose (1 - G * V)
  rwa [conjTranspose_sub, conjTranspose_one, hs, Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_mul, Matrix.one_mul, hi,
    sub_self, sub_zero] at hd

/-! ## B. Positive blocks and their support -/

/-- An operator annihilating the total positive matrix annihilates each positive part. -/
lemma kill_part {R B T : Matrix D D ℂ} (hb : 0 ≤ B) (hle : B ≤ R) (ht : T * R = 0) :
    T * B = 0 := by
  have hn := ((sub_nonneg.mpr hle).posSemidef.mul_mul_conjTranspose_same T).nonneg
  rw [Matrix.mul_sub, ht, zero_sub, Matrix.neg_mul, neg_nonneg] at hn
  have hz := le_antisymm hn (hb.posSemidef.mul_mul_conjTranspose_same T).nonneg
  have hs : T * CFC.sqrt B = 0 := by
    apply Matrix.self_mul_conjTranspose_eq_zero.mp
    rw [conjTranspose_mul, (CFC.sqrt_nonneg B).posSemidef.1.eq,
      ← Matrix.mul_assoc, Matrix.mul_assoc T, CFC.sqrt_mul_sqrt_self B hb, hz]
  rw [← CFC.sqrt_mul_sqrt_self B hb, ← Matrix.mul_assoc, hs, Matrix.zero_mul]

omit [DecidableEq A] in
/-- Pulling back and pushing forward a positive part preserves it exactly. -/
lemma recover_part {V : Matrix D A ℂ} {G : Matrix A D ℂ} (hv : V * G * V = V)
    {B : Matrix D D ℂ} (hb : 0 ≤ B) (hle : B ≤ V * Vᴴ) :
    V * (G * B * Gᴴ) * Vᴴ = B := by
  have h : (V * G - 1) * (V * Vᴴ) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, hv, sub_self, Matrix.zero_mul]
  have hl := kill_part hb hle h
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hl
  have hr := congrArg Matrix.conjTranspose hl
  rw [conjTranspose_mul, hb.posSemidef.1.eq, conjTranspose_mul] at hr
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.mul_assoc, hr]

/-! ## C. Completing the measurement -/

/-- Every positive decomposition of a marginal lifts through any amplitude matrix for it. -/
lemma lift_decomposition [Fintype X] [Nonempty X] [DecidableEq X]
    (V : Matrix D A ℂ) (B : X → Matrix D D ℂ)
    (hb : ∀ x, (B x).PosSemidef) (ht : ∑ x, B x = V * Vᴴ) :
    ∃ F : X → Matrix A A ℂ, (∀ x, (F x).PosSemidef) ∧ ∑ x, F x = 1 ∧
      ∀ x, V * F x * Vᴴ = B x := by
  obtain ⟨G, hv, hp, hd⟩ := support_section V
  let y : X := Classical.arbitrary X
  refine ⟨fun x => G * B x * Gᴴ + if x = y then 1 - G * V else 0, ?_, ?_, ?_⟩
  · intro x
    apply ((hb x).mul_mul_conjTranspose_same G).add
    split
    · exact hd
    · exact Matrix.PosSemidef.zero
  · rw [Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, ht,
      ← Matrix.mul_assoc, Matrix.mul_assoc, ← conjTranspose_mul, hp]
    simp
  · intro x
    have hle : B x ≤ V * Vᴴ := by
      rw [← ht]
      exact Finset.single_le_sum (fun z _ => (hb z).nonneg) (Finset.mem_univ x)
    have hz : V * (if x = y then 1 - G * V else 0) = 0 := by
      split
      · rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hv, sub_self]
      · exact Matrix.mul_zero _
    rw [Matrix.mul_add, hz, add_zero, recover_part hv (hb x).nonneg hle]

end Steering
