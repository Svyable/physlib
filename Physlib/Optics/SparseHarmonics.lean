/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Optics.FringeContrast
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!

# Sharp harmonic sampling of sparse sources

Total flux and the first s positive Fourier harmonics determine any real sky on at
most s distinct phase nodes.

## i. Overview

One projected frequency defines a node on the complex unit circle for each
emitting position. Positions with the same node are combined. The data are
calibrated complex moments. Reality supplies negative harmonics by conjugation.
Elimination on the union of the supports needs no matrix inversion.
Rotating a regular polygon gives the matching obstruction for consecutive samples.

## ii. Key results

- `Optics.SparseHarmonics.unique` recovers the flux at every node.
- `Optics.SparseHarmonics.sharp` gives indistinguishable equal-flux polygons.

## iii. Table of contents

- A. Moment elimination
- B. Recovery from consecutive harmonics
- C. The polygon obstruction

## iv. References

- See `Physlib.Optics.FringeContrast` for the finite phasor convention.

-/

@[expose] public section

noncomputable section

namespace Optics.SparseHarmonics

open Finset FringeContrast
open scoped ComplexConjugate

/-!

## A. Moment elimination

-/

/-- Fourier sample at nonnegative harmonic order `k`. -/
def moment (S : Finset ℂ) (w : ℂ → ℝ) (k : ℕ) : ℂ := ∑ z ∈ S, (w z : ℂ) * z ^ k

private lemma eliminate (S : Finset ℂ) (w : ℂ → ℂ)
    (h : ∀ k < S.card, ∑ z ∈ S, w z * z ^ k = 0) :
    ∀ z ∈ S, w z = 0 := by
  classical
  induction S using Finset.induction_on generalizing w with
  | empty => simp
  | @insert a S ha ih =>
    have hz (k : ℕ) (hk : k < S.card) :
        ∑ z ∈ S, (w z * (z - a)) * z ^ k = 0 := by
      rw [show (∑ z ∈ S, w z * (z - a) * z ^ k) =
          (∑ z ∈ S, w z * z ^ (k + 1)) - a * ∑ z ∈ S, w z * z ^ k by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring]
      rw [card_insert_of_notMem ha] at h
      have hl := h k (by omega)
      have hu := h (k + 1) (by omega)
      rw [sum_insert ha, pow_succ] at hu
      rw [sum_insert ha] at hl
      rw [eq_neg_of_add_eq_zero_right hu, eq_neg_of_add_eq_zero_right hl]
      ring
    have hs (z : ℂ) (hmem : z ∈ S) : w z = 0 := by
      have he := ih (fun y => w y * (y - a)) hz z hmem
      exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (ne_of_mem_of_not_mem hmem ha))
    intro z hmem
    rcases mem_insert.mp hmem with rfl | hmem
    · have he := h 0 (card_pos.mpr (insert_nonempty _ _))
      rw [sum_insert ha, sum_eq_zero (fun y hy => by rw [hs y hy, zero_mul])] at he
      simpa using he
    · exact hs z hmem

/-!

## B. Recovery from consecutive harmonics

-/

/-- Recenter a harmonic window using the conjugate of a unit node. -/
lemma shift {z : ℂ} (hz : ‖z‖ = 1) (s k : ℕ) :
    conj z ^ s * z ^ k = if s ≤ k then z ^ (k - s) else conj z ^ (s - k) := by
  have hc : conj z * z = 1 := by rw [Complex.conj_mul', hz]; simp
  split
  next h =>
    calc
      _ = conj z ^ s * (z ^ s * z ^ (k - s)) := by rw [← pow_add, Nat.add_sub_of_le h]
      _ = _ := by rw [← mul_assoc, ← mul_pow, hc, one_pow, one_mul]
  next h =>
    calc
      _ = conj z ^ (s - k) * conj z ^ k * z ^ k := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ = _ := by rw [mul_assoc, ← mul_pow, hc, one_pow, mul_one]

private lemma centered {S : Finset ℂ} {s : ℕ} (w : ℂ → ℝ)
    (hu : ∀ z ∈ S, ‖z‖ = 1) (hm : ∀ k ≤ s, moment S w k = 0) (k : ℕ) (hk : k ≤ 2 * s) :
    ∑ z ∈ S, ((w z : ℂ) * conj z ^ s) * z ^ k = 0 := by
  by_cases h : s ≤ k
  · rw [← hm (k - s) (by omega)]
    exact sum_congr rfl fun z hz => by rw [mul_assoc, shift (hu z hz), ite_eq_left h]
  · have he := congrArg (starRingEnd ℂ) (hm (s - k) (by omega))
    simp only [moment, map_sum, map_mul, Complex.conj_ofReal, map_pow, map_zero] at he
    exact Eq.trans (sum_congr rfl fun z hz => by rw [mul_assoc, shift (hu z hz), ite_eq_right h]) he

/-- Coinciding moments at orders zero through s force equal flux everywhere, provided
the union contains at most twice s unit nodes. -/
lemma unique {S : Finset ℂ} {s : ℕ} (x y : ℂ → ℝ)
    (hc : S.card ≤ 2 * s) (hu : ∀ z ∈ S, ‖z‖ = 1)
    (h : ∀ k ≤ s, moment S x k = moment S y k) : ∀ z ∈ S, x z = y z := by
  have hm (k : ℕ) (hk : k ≤ s) : moment S (x - y) k = 0 := by
    simp only [moment, Pi.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (h k hk)
  intro z hz
  have he := eliminate S (fun u => ((x - y) u : ℂ) * conj u ^ s)
    (fun k hk => centered _ hu hm k (by omega)) z hz
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hu z hz]; exact one_ne_zero)
  have hw := (mul_eq_zero.mp he).resolve_right (pow_ne_zero s (by simpa using hn))
  simpa [sub_eq_zero] using hw

/-- In particular each of two skies may have its own support of size at most s.
Weights outside the listed support are required to vanish. -/
lemma unique_sparse {S T : Finset ℂ} {s : ℕ} (x y : ℂ → ℝ)
    (hs : S.card ≤ s) (ht : T.card ≤ s)
    (hx : ∀ z ∉ S, x z = 0) (hy : ∀ z ∉ T, y z = 0)
    (hu : ∀ z ∈ S ∪ T, ‖z‖ = 1)
    (h : ∀ k ≤ s, moment S x k = moment T y k) : x = y := by
  classical
  have he (k : ℕ) (hk : k ≤ s) : moment (S ∪ T) x k = moment (S ∪ T) y k := by
    calc
      _ = moment S x k := (sum_subset subset_union_left
        (fun z _ hz => by simp [hx z hz])).symm
      _ = moment T y k := h k hk
      _ = _ := sum_subset subset_union_right (fun z _ hz => by simp [hy z hz])
  funext z
  by_cases hz : z ∈ S ∪ T
  · exact unique x y (by have := card_union_le S T; omega) hu he z hz
  · rw [hx z (fun h => hz (mem_union_left _ h)), hy z (fun h => hz (mem_union_right _ h))]

/-!

## C. The polygon obstruction

-/

private lemma power_phase (t : ℝ) (k : ℕ) : phasor t ^ k = phasor (k * t) := by
  unfold phasor
  rw [← Complex.exp_natCast_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

private lemma polygon_root {s : ℕ} (hs : 0 < s) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ r ^ s = 1 ∧ ∀ k : ℕ, 0 < k → k < s → r ^ k ≠ 1 := by
  have hp : (0 : ℝ) < s := by exact_mod_cast hs
  let t := 2 * Real.pi / s
  refine ⟨phasor t, Complex.norm_exp_ofReal_mul_I _, ?_, ?_⟩
  · rw [power_phase, mul_div_cancel₀ _ hp.ne', ← show phasor 0 = 1 by simp [phasor],
      phasor_eq_iff]
    exact ⟨1, by simp⟩
  · intro k hk hks he
    rw [power_phase, ← show phasor 0 = 1 by simp [phasor], phasor_eq_iff] at he
    obtain ⟨n, hn⟩ := he
    rw [sub_zero] at hn
    have h₂ : 0 < 2 * Real.pi := by positivity
    have ht : 0 < t := div_pos h₂ hp
    have hn₀ : 0 < (n : ℝ) := pos_of_mul_pos_left
      (hn ▸ mul_pos (show (0 : ℝ) < k by exact_mod_cast hk) ht) h₂.le
    have hn₁ : (1 : ℝ) ≤ n := by
      have hn' : 0 < n := by exact_mod_cast hn₀
      exact_mod_cast (show (1 : ℤ) ≤ n by omega)
    have hlt := mul_lt_mul_of_pos_right (show (k : ℝ) < s by exact_mod_cast hks) ht
    have hst : (s : ℝ) * t = 2 * Real.pi := mul_div_cancel₀ _ hp.ne'
    linarith [mul_le_mul_of_nonneg_right hn₁ h₂.le]

/-- A regular polygon with unit sources, rotated by the unit factor `u`. -/
def polygon (s : ℕ) (r u : ℂ) : Finset ℂ := by
  classical
  exact (range s).image fun i => u * r ^ i

private lemma polygon_sample {s : ℕ} {r u : ℂ} (hr : ‖r‖ = 1) (hu : ‖u‖ = 1)
    (hp : ∀ k : ℕ, 0 < k → k < s → r ^ k ≠ 1) (k : ℕ) :
    moment (polygon s r u) (fun _ => 1) k = u ^ k * ∑ i ∈ range s, (r ^ k) ^ i := by
  classical
  have hn : r ≠ 0 := norm_ne_zero_iff.mp (by rw [hr]; exact one_ne_zero)
  have un : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have aux (i j : ℕ) (hj : j < s) (h : i < j) (he : r ^ i = r ^ j) : False := by
    apply hp (j - i) (by omega) (by omega)
    apply mul_left_cancel₀ (pow_ne_zero i hn)
    rw [← pow_add, Nat.add_sub_of_le h.le, mul_one, he]
  unfold moment polygon
  rw [sum_image, mul_sum]
  · apply sum_congr rfl
    intro i _
    simp [mul_pow, ← pow_mul, Nat.mul_comm i k]
  · intro i hi j hj he
    have he' := mul_left_cancel₀ un he
    rcases lt_trichotomy i j with h | h | h
    · exact (aux i j (mem_range.mp hj) h he').elim
    · exact h
    · exact (aux j i (mem_range.mp hi) h he'.symm).elim

/-- Even positive equal-flux skies can agree through order s minus one and disagree
at order s. Both configurations have at most s distinct unit nodes. -/
lemma sharp {s : ℕ} (hs : 0 < s) :
    ∃ S T : Finset ℂ, S.card ≤ s ∧ T.card ≤ s ∧ (∀ z ∈ S ∪ T, ‖z‖ = 1) ∧
      (∀ k < s, moment S (fun _ => 1) k = moment T (fun _ => 1) k) ∧
      moment S (fun _ => 1) s ≠ moment T (fun _ => 1) s := by
  classical
  obtain ⟨r, hr, hr₁, hp⟩ := polygon_root hs
  let u := phasor (Real.pi / s)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hu₁ : u ^ s = -1 := by
    unfold u
    rw [power_phase, mul_div_cancel₀ _ (by positivity : (s : ℝ) ≠ 0)]
    exact Complex.exp_pi_mul_I
  have size (a : ℂ) : (polygon s r a).card ≤ s := by
    unfold polygon
    exact card_image_le.trans (card_range s).le
  have unit (a : ℂ) (ha : ‖a‖ = 1) (z : ℂ) (hz : z ∈ polygon s r a) : ‖z‖ = 1 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    simp [norm_pow, ha, hr]
  refine ⟨polygon s r 1, polygon s r u, size _, size _, fun z hz =>
    (mem_union.mp hz).elim (unit 1 norm_one z) (unit u hu z), ?_, ?_⟩
  · intro k hk
    rw [polygon_sample hr norm_one hp, polygon_sample hr hu hp]
    by_cases h : k = 0
    · simp [h]
    have hg := geom_sum_mul (r ^ k) s
    rw [← pow_mul, Nat.mul_comm k s, pow_mul, hr₁, one_pow, sub_self] at hg
    rw [(mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr (hp k (by omega) hk))]
    simp
  · rw [polygon_sample hr norm_one hp, polygon_sample hr hu hp, hr₁, hu₁]
    have total : (∑ i ∈ range s, (1 : ℂ) ^ i) = (s : ℂ) := by simp
    rw [total, one_pow, one_mul, neg_one_mul]
    intro he
    have hh := congrArg Complex.re he
    simp only [Complex.neg_re, Complex.natCast_re] at hh
    linarith [show (0 : ℝ) < s by exact_mod_cast hs]

end Optics.SparseHarmonics

end
