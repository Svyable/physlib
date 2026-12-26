/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringCuts

/-!
# Response grids on the faces of the cube

Two mesh coordinates and a choice of face suffice per hidden label.

## i. Overview

Scale each nonzero response out to a face before rounding it. This can only
improve a nonpositive projection. Rounding to the nearest grid point then loses
at most the sum of the absolute direction coefficients divided by the resolution.
The extra origin code keeps the construction total on zero columns.

## ii. Key results

- `Steering.nearest_node` gives the half-step rounding guarantee.
- `Steering.face_approx` moves a response to the grid with one-sided error.

## iii. Table of contents

- A. Uniform mesh
- B. Face coordinates
- C. Radial extension

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {n : ℕ} {a b c : ℝ}

/-! ## A. Uniform mesh -/

/-- Uniform nodes of the signed interval, including both endpoints when `0 < n`. -/
def nodeValue (n : ℕ) (k : Fin (n + 1)) : ℝ := 2 * k.val / (n : ℝ) - 1

lemma node_bound (hn : 0 < n) (k : Fin (n + 1)) : |nodeValue n k| ≤ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : (k.val : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  unfold nodeValue
  rw [abs_le]
  have h : 2 * (k.val : ℝ) / n ≤ 2 := (div_le_iff₀ hn').mpr (by linarith)
  have h0 : 0 ≤ 2 * (k.val : ℝ) / n := by positivity
  constructor <;> linarith

lemma nearest_node (hn : 0 < n) (ha : |a| ≤ 1) :
    ∃ k : Fin (n + 1), |nodeValue n k - a| ≤ 1 / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  let r : ℝ := ((a + 1) * n + 1) / 2
  have hr : 0 ≤ r := by
    unfold r
    linarith [mul_nonneg (show 0 ≤ a + 1 by linarith) hn'.le]
  have hx := Nat.floor_le hr
  have hy := Nat.lt_floor_add_one r
  have hk : ⌊r⌋₊ < n + 1 := by
    have hh : (⌊r⌋₊ : ℝ) < (n : ℝ) + 1 := by
      unfold r at *
      linarith [mul_le_mul_of_nonneg_right hu hn'.le]
    exact_mod_cast hh
  refine ⟨⟨⌊r⌋₊, hk⟩, ?_⟩
  change |2 * (⌊r⌋₊ : ℝ) / n - 1 - a| ≤ 1 / (n : ℝ)
  rw [abs_le]
  generalize ⌊r⌋₊ = k at hx hy ⊢
  unfold r at hx hy
  constructor <;> field_simp <;> linarith

/-! ## B. Face coordinates -/

/-- A signed face and two mesh indices, or the origin. -/
abbrev FaceCode (n : ℕ) := Option (Fin 3 × Bool × Fin (n + 1) × Fin (n + 1))

/-- Place a signed endpoint in the indicated position. -/
def facePoint (n : ℕ) : FaceCode n → ℝ × ℝ × ℝ
  | none => (0, 0, 0)
  | some (i, d, j, k) =>
    if i = 0 then (spin d, nodeValue n j, nodeValue n k)
    else if i = 1 then (nodeValue n j, spin d, nodeValue n k)
    else (nodeValue n j, nodeValue n k, spin d)

lemma face_bound (hn : 0 < n) (u : FaceCode n) :
    |(facePoint n u).1| ≤ 1 ∧ |(facePoint n u).2.1| ≤ 1 ∧ |(facePoint n u).2.2| ≤ 1 := by
  rcases u with _ | ⟨i, d, j, k⟩
  · norm_num [facePoint]
  · fin_cases i <;> cases d <;> norm_num [facePoint, spin, node_bound hn]

lemma endpoint_spin (ha : |a| = 1) : ∃ d : Bool, spin d = a := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h] at ha
    exact ⟨true, by simp [spin, ha]⟩
  · rw [abs_of_nonpos h] at ha
    exact ⟨false, by unfold spin; norm_num; linarith⟩

lemma face_round (hn : 0 < n) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hf : |a| = 1 ∨ |b| = 1 ∨ |c| = 1) :
    ∃ u : FaceCode n, |(facePoint n u).1 - a| ≤ 1 / (n : ℝ) ∧
      |(facePoint n u).2.1 - b| ≤ 1 / (n : ℝ) ∧ |(facePoint n u).2.2 - c| ≤ 1 / (n : ℝ) := by
  obtain ⟨i, hi⟩ := nearest_node hn ha
  obtain ⟨j, hj⟩ := nearest_node hn hb
  obtain ⟨k, hk⟩ := nearest_node hn hc
  have h0 : (0 : ℝ) ≤ 1 / n := by positivity
  rcases hf with h | h | h
  · obtain ⟨d, hd⟩ := endpoint_spin h
    refine ⟨some (0, d, j, k), ?_⟩
    exact ⟨show |spin d - a| ≤ 1 / (n : ℝ) by rw [hd, sub_self, abs_zero]; exact h0, hj, hk⟩
  · obtain ⟨d, hd⟩ := endpoint_spin h
    exact ⟨some (1, d, i, k), hi, show |spin d - b| ≤ 1 / (n : ℝ) by
      rw [hd, sub_self, abs_zero]; exact h0, hk⟩
  · obtain ⟨d, hd⟩ := endpoint_spin h
    exact ⟨some (2, d, i, j), hi, hj, show |spin d - c| ≤ 1 / (n : ℝ) by
      rw [hd, sub_self, abs_zero]; exact h0⟩

/-! ## C. Radial extension -/

lemma face_approx (hn : 0 < n) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    ∃ u : FaceCode n, ∃ r : ℝ, 1 ≤ r ∧ |(facePoint n u).1 - r * a| ≤ 1 / (n : ℝ) ∧
      |(facePoint n u).2.1 - r * b| ≤ 1 / (n : ℝ) ∧
      |(facePoint n u).2.2 - r * c| ≤ 1 / (n : ℝ) := by
  let m := max |a| (max |b| |c|)
  have ma : |a| ≤ m := le_max_left _ _
  have mb : |b| ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have mc : |c| ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hm : m ≤ 1 := max_le ha (max_le hb hc)
  rcases (abs_nonneg a |>.trans ma).eq_or_lt with hz | hp
  · have h0 : (0 : ℝ) ≤ 1 / n := by positivity
    refine ⟨none, 1, le_rfl, ?_⟩
    simp only [facePoint, one_mul, zero_sub, abs_neg]
    exact ⟨ma.trans (hz.ge.trans h0), mb.trans (hz.ge.trans h0), mc.trans (hz.ge.trans h0)⟩
  have he (x : ℝ) : |m⁻¹ * x| = |x| / m := by
    rw [abs_mul, abs_inv, abs_of_pos hp, div_eq_inv_mul]
  have hs (x : ℝ) (hx : |x| ≤ m) : |m⁻¹ * x| ≤ 1 := by
    rw [he, div_le_one hp]; exact hx
  have hf : |m⁻¹ * a| = 1 ∨ |m⁻¹ * b| = 1 ∨ |m⁻¹ * c| = 1 := by
    simp only [he, div_eq_one_iff_eq hp.ne']
    unfold m
    rcases le_total (max |b| |c|) |a| with h | h
    · exact Or.inl (max_eq_left h).symm
    rw [max_eq_right h]
    rcases le_total |b| |c| with h' | h'
    · exact Or.inr (Or.inr (max_eq_right h').symm)
    · exact Or.inr (Or.inl (max_eq_left h').symm)
  obtain ⟨u, hu⟩ := face_round hn (hs a ma) (hs b mb) (hs c mc) hf
  exact ⟨u, m⁻¹, (one_le_inv₀ hp).mpr hm, hu⟩

end Steering
