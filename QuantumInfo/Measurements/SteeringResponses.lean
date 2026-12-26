/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringThreshold
import Mathlib.Tactic.Module

/-!
# Four-response matrices for qubit steering

The four response columns lie in a cube and must be affinely independent for spanning settings.

## i. Overview

Use signed biases for the three response laws and append a row of ones.
Double each generator so that the resulting positive blocks sum to the identity.
Matrix multiplication now describes the whole model, and at full rank the response
matrix determines all four blocks uniquely.

## ii. Key results

- `Steering.four_response_iff` relates four labels to a matrix with columns in the cube.
- `Steering.mix_unit` forces invertibility when the reconstructed rows are independent.

## iii. Table of contents

- A. Mixing rows
- B. Signed coefficients
- C. Matrix representation

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

/-! ## A. Mixing rows -/

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Form four real linear combinations of a list of four vectors. -/
def mixFour (M : Matrix (Fin 4) (Fin 4) ℝ) (G : Fin 4 → E) (i : Fin 4) : E :=
  ∑ j, M i j • G j

lemma mix_one (G : Fin 4 → E) : mixFour 1 G = G := by
  funext i
  simp [mixFour, Matrix.one_apply, ite_smul]

lemma mix_mul (N M : Matrix (Fin 4) (Fin 4) ℝ) (G : Fin 4 → E) :
    mixFour (N * M) G = mixFour N (mixFour M G) := by
  funext i
  simp only [mixFour, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

lemma mix_unit (M : Matrix (Fin 4) (Fin 4) ℝ) (G : Fin 4 → E)
    (h : LinearIndependent ℝ (mixFour M G)) : IsUnit M.det := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] E :=
    { toFun := fun f => ∑ i, f i • G i
      map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.smul_sum, smul_smul] }
  exact (M.isUnit_iff_isUnit_det).mp (Matrix.linearIndependent_row_iff_isUnit.mp
    (LinearIndependent.of_comp L (show LinearIndependent ℝ (L ∘ M.row) from h)))

/-! ## B. Signed coefficients -/

variable {A B C : HermitianMat Qubit ℂ}

lemma signed_cover_iff (G : Fin 4 → HermitianMat Qubit ℂ)
    (hg : ∑ i, G i = (MState.uniform : MState Qubit).M) (T : HermitianMat Qubit ℂ) :
    Covered G (noisy T 1 true) ↔
      ∃ r : Fin 4 → ℝ, (∀ i, |r i| ≤ 1) ∧ ∑ i, r i • ((2 : ℝ) • G i) = T := by
  have ht : ∑ i, G i = (1 / 2 : ℝ) • (1 : HermitianMat Qubit ℂ) := by
    rw [hg, CPTPMap.uniform_matrix]
    simp [Qubit]
  rw [covered_iff]
  constructor
  · rintro ⟨p, hp, he⟩
    refine ⟨fun i => 2 * p i - 1, ?_, ?_⟩
    · intro i
      have h0 : 0 ≤ p i := hp.1 i
      have h1 : p i ≤ 1 := hp.2 i
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · calc
        _ = (4 : ℝ) • (∑ i, p i • G i) - (2 : ℝ) • ∑ i, G i := by
          rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by module
        _ = _ := by
          rw [he, ht]
          simp only [noisy, signedCoord, ↓reduceIte]
          module
  · rintro ⟨r, hr, he⟩
    refine ⟨fun i => (1 + r i) / 2, ?_, ?_⟩
    · constructor <;> intro i <;> simp only [Pi.zero_apply, Pi.one_apply] <;>
        linarith [(abs_le.mp (hr i)).1, (abs_le.mp (hr i)).2]
    · calc
        _ = (1 / 4 : ℝ) • ((2 : ℝ) • (∑ i, G i) + ∑ i, r i • ((2 : ℝ) • G i)) := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => by module
        _ = _ := by
          rw [he, ht]
          simp only [noisy, signedCoord, ↓reduceIte]
          module

/-! ## C. Matrix representation -/

/-- Homogeneous coordinates of four points of the signed response cube. -/
def ResponseCube (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  (∀ i, M 0 i = 1) ∧ (∀ i, |M 1 i| ≤ 1) ∧ (∀ i, |M 2 i| ≤ 1) ∧ (∀ i, |M 3 i| ≤ 1)

lemma four_response_iff :
    FitsLabels A B C 4 ↔ ∃ (M : Matrix (Fin 4) (Fin 4) ℝ) (H : Fin 4 → HermitianMat Qubit ℂ),
      ResponseCube M ∧ (∀ i, 0 ≤ H i) ∧ mixFour M H = ![1, A, B, C] := by
  constructor
  · rintro ⟨G, hp, hg, ha, hb, hc⟩
    obtain ⟨r, hr, er⟩ := (signed_cover_iff G hg A).mp ha
    obtain ⟨s, hs, es⟩ := (signed_cover_iff G hg B).mp hb
    obtain ⟨t, ht, et⟩ := (signed_cover_iff G hg C).mp hc
    refine ⟨Matrix.of ![fun _ => 1, r, s, t], fun i => (2 : ℝ) • G i,
      ⟨fun _ => rfl, hr, hs, ht⟩, fun i => smul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hp i), ?_⟩
    funext j
    fin_cases j
    · change ∑ i, (1 : ℝ) • ((2 : ℝ) • G i) = 1
      simp only [one_smul, ← Finset.smul_sum, hg, CPTPMap.uniform_matrix, Qubit,
        Fintype.card_fin, Nat.cast_ofNat]
      module
    · exact er
    · exact es
    · exact et
  · rintro ⟨M, H, ⟨hm, hr, hs, ht⟩, hp, he⟩
    let G := fun i => (1 / 2 : ℝ) • H i
    have hd (i : Fin 4) : (2 : ℝ) • G i = H i := by unfold G; module
    have hu : ∑ i, H i = 1 := by simpa [mixFour, hm] using congrFun he 0
    have hg : ∑ i, G i = (MState.uniform : MState Qubit).M := by
      unfold G
      rw [← Finset.smul_sum, hu, CPTPMap.uniform_matrix]
      simp [Qubit]
    refine ⟨G, fun i => smul_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) (hp i), hg,
      (signed_cover_iff G hg A).mpr ⟨M 1, hr, ?_⟩,
      (signed_cover_iff G hg B).mpr ⟨M 2, hs, ?_⟩,
      (signed_cover_iff G hg C).mpr ⟨M 3, ht, ?_⟩⟩
    · simp only [hd]; exact congrFun he 1
    · simp only [hd]; exact congrFun he 2
    · simp only [hd]; exact congrFun he 3

end Steering
