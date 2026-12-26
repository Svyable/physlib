/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringResidual

/-!
# Rounding a parent without adding labels

Rounding and recentering lose at most two mesh units per scalar entry before normalization.

## i. Overview

Round all four columns independently. Subtract their mean errors and add eight
mesh units of scalar mass per block. The extra mass pays for three coordinate
errors and one weight error. Divide by the new total to recover a physical parent.

## ii. Key results

- `Steering.center_round` preserves a prescribed column sum.
- `Steering.round_balanced` preserves physicality even at zero weights.

## iii. Table of contents

- A. Centering
- B. Positivity
- C. Finite parents

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {k n : ℕ} {δ : ℝ}

/-! ## A. Centering -/

/-- Subtract the same error from every entry to enforce a prescribed sum. -/
def recenter (m : ℝ) (x : Fin k → ℝ) (i : Fin k) : ℝ :=
  x i - ((∑ j, x j) - m) / k

lemma center_total (hk : 0 < k) (m : ℝ) (x : Fin k → ℝ) : ∑ i, recenter m x i = m := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [recenter, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma sum_error {x y : Fin k → ℝ} (h : ∀ i, |x i - y i| ≤ δ) :
    |(∑ i, x i) - ∑ i, y i| ≤ k * δ := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

/-- A column of grid indices. -/
abbrev MeshRow (k n : ℕ) := Fin k → Fin (n+1)

/-- A signed grid column evaluated over the reals. -/
def readRow (u : MeshRow k n) (i : Fin k) : ℝ := nodeValue n (u i)

lemma round_column (hn : 0 < n) {x : Fin k → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    ∃ u : MeshRow k n, ∀ i, |readRow u i - x i| ≤ 1 / (n : ℝ) := by
  choose u hu using fun i => nearest_node hn (hx i)
  exact ⟨u, hu⟩

lemma center_round (hk : 0 < k) (hn : 0 < n) {x : Fin k → ℝ} {m : ℝ}
    (hx : ∀ i, |x i| ≤ 1) (hm : ∑ i, x i = m) :
    ∃ u : MeshRow k n, ∀ i, |recenter m (readRow u) i - x i| ≤ 2 * (1 / (n : ℝ)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨u, hu⟩ := round_column hn hx
  have he := sum_error hu
  rw [hm] at he
  have ha : |((∑ j, readRow u j) - m) / k| ≤ 1 / (n : ℝ) := by
    rw [abs_div, abs_of_pos hk', div_le_iff₀ hk', mul_comm]
    exact he
  refine ⟨u, fun i => ?_⟩
  rw [recenter, sub_right_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add (hu i) ha)

/-! ## B. Positivity -/

lemma padded_radius {p x y z q a b c : ℝ} (hd : 0 ≤ δ) (hp : 0 ≤ p)
    (hs : x^2 + y^2 + z^2 ≤ p^2) (hq : |q-p| ≤ 2*δ) (ha : |a-x| ≤ 2*δ)
    (hb : |b-y| ≤ 2*δ) (hc : |c-z| ≤ 2*δ) :
    0 ≤ q + 8*δ ∧ a^2 + b^2 + c^2 ≤ (q + 8*δ)^2 := by
  have hu : p + 6*δ ≤ q + 8*δ := by linarith [(abs_le.mp hq).1]
  have aux (s t : ℝ) (hst : |s-t| ≤ 2*δ) (ht : t^2 ≤ p^2) :
      s^2 ≤ t^2 + 4*p*δ + 4*δ^2 := by
    have h := abs_le_of_sq_le_sq ht hp
    have h' : |s| ≤ |t| + 2*δ := by
      have he := abs_sub_le s t 0
      simp only [sub_zero] at he
      linarith
    have h'' := pow_le_pow_left₀ (abs_nonneg _) h' 2
    rw [sq_abs] at h''
    linarith only [h'', sq_abs t, mul_le_mul_of_nonneg_right h hd]
  have hx := aux a x ha (by linarith [sq_nonneg y, sq_nonneg z])
  have hy := aux b y hb (by linarith [sq_nonneg x, sq_nonneg z])
  have hz := aux c z hc (by linarith [sq_nonneg x, sq_nonneg y])
  refine ⟨by linarith, ?_⟩
  exact le_trans (by linarith [sq_nonneg δ] : a^2+b^2+c^2 ≤ (p+6*δ)^2)
    (pow_le_pow_left₀ (by positivity) hu 2)

/-! ## C. Finite parents -/

/-- The common denominator after padding. -/
def padding (k : ℕ) (δ : ℝ) : ℝ := 1 + 8*k*δ

/-- Center and pad a grid column before the common rescaling. -/
def rawColumn (m : ℝ) (u : MeshRow k n) (i : Fin k) : ℝ :=
  recenter m (readRow u) i + m * (8 * (1 / (n : ℝ)))

/-- Four grid columns interpreted as a candidate parent. -/
def meshList (p x y z : MeshRow k n) : BlochList k where
  p i := rawColumn 1 p i / padding k (1 / (n : ℝ))
  x i := rawColumn 0 x i / padding k (1 / (n : ℝ))
  y i := rawColumn 0 y i / padding k (1 / (n : ℝ))
  z i := rawColumn 0 z i / padding k (1 / (n : ℝ))

lemma mesh_total (hk : 0 < k) (m : ℝ) (x : MeshRow k n) :
    ∑ i, rawColumn m x i / padding k (1 / (n : ℝ)) = m := by
  rw [← Finset.sum_div]
  have hd : 0 < padding k (1 / (n : ℝ)) := by unfold padding; positivity
  rw [div_eq_iff hd.ne']
  simp only [rawColumn, Finset.sum_add_distrib, center_total hk, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, padding]
  ring

lemma round_balanced (hk : 0 < k) {L : BlochList k} (h : Balanced L)
    {p x y z : MeshRow k n}
    (hp : ∀ i, |recenter 1 (readRow p) i - L.p i| ≤ 2 * (1 / (n : ℝ)))
    (hx : ∀ i, |recenter 0 (readRow x) i - L.x i| ≤ 2 * (1 / (n : ℝ)))
    (hy : ∀ i, |recenter 0 (readRow y) i - L.y i| ≤ 2 * (1 / (n : ℝ)))
    (hz : ∀ i, |recenter 0 (readRow z) i - L.z i| ≤ 2 * (1 / (n : ℝ))) :
    Balanced (meshList p x y z) := by
  refine ⟨fun i => ?_, mesh_total hk 1 p, mesh_total hk 0 x, mesh_total hk 0 y,
    mesh_total hk 0 z⟩
  have hs := padded_radius (by positivity : (0 : ℝ) ≤ 1 / n) (h.1 i).1 (h.1 i).2
    (hp i) (hx i) (hy i) (hz i)
  simp only [meshList, rawColumn, one_mul, zero_mul, add_zero, div_pow, ← add_div]
  exact ⟨div_nonneg hs.1 (by unfold padding; positivity),
    div_le_div_of_nonneg_right hs.2 (sq_nonneg _)⟩

end Steering
