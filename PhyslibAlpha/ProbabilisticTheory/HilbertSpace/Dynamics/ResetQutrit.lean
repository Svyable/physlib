/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.QubitEntropy
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetSpectrum

/-!
# The first obstruction to two-eigenvalue probes

## i. Overview

At rate two every faithful spectrum that differs from equilibrium in at most
two entries passes the uniform reset test. Three changed entries suffice to
refute the rate, with no basis restrictions.

## ii. Key results

- `two_pass` allows arbitrary rotations and bias.
- `three_fail` gives a violation in every dimension at least three.

## iii. Table of contents

- A. Localized spectra
- B. Two entries
- C. Three entries

## iv. References

Uses the binary inequality of QubitEntropy.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace QuantumRelaxation.UniformReset
open Qubit

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {u : ℝ} {p : ι → ℝ} {S : Finset ι}

/-! ## A. Localized spectra -/

/-- Only entries in S may differ from their equilibrium values. -/
def Localized (u : ℝ) (p : ι → ℝ) (S : Finset ι) := ∀ i ∉ S, p i = u

lemma restrict_sum (hl : Localized u p S) (f : ℝ → ℝ) (hf : f u = 0) :
    ∑ i, f (p i) = ∑ i ∈ S, f (p i) :=
  (sum_subset (subset_univ S) fun i _ hi => by rw [hl i hi,hf]).symm

lemma local_mass (hn : ∑ _i : ι, u = 1) (hp : ∑ i, p i = 1) (hl : Localized u p S) :
    ∑ i ∈ S, p i = S.card * u := by
  have hh := restrict_sum hl (fun x => x - u) (sub_self _)
  simp only [sum_sub_distrib,hp,hn,sub_self] at hh
  simpa [nsmul_eq_mul] using sub_eq_zero.mp hh.symm

lemma local_formula (hu : 0 < u) (hl : Localized u p S) :
    entropy u p = ∑ i ∈ S, p i * log (p i / u) ∧
    loss u p = ∑ i ∈ S, (p i - u) * log (p i / u) :=
  ⟨restrict_sum hl (fun x => x * log (x/u)) (by simp [hu.ne']),
    restrict_sum hl (fun x => (x-u) * log (x/u)) (by simp)⟩

/-! ## B. Two entries -/

private lemma pair_bound {x y : ℝ} (hu : 0 < u) (hx : 0 < x) (hy : 0 < y)
    (hs : x + y = 2*u) :
    2*(x * log (x/u) + y * log (y/u)) ≤
      (x-u) * log (x/u) + (y-u) * log (y/u) := by
  let v := x/u - 1
  have h1 : x/u = 1+v := by unfold v; ring
  have h2 : y/u = 1-v := by unfold v; field_simp; linarith
  have hx' := (div_eq_iff hu.ne').mp h1
  have hy' := (div_eq_iff hu.ne').mp h2
  have hl : -1 < v := by linarith [div_pos hx hu]
  have hr : v < 1 := by linarith [div_pos hy hu]
  rw [h1,h2,hx',hy']
  by_cases hv : v = 0
  · simp [hv]
  have hh := mul_lt_mul_of_pos_left (tilted hl hr hv).2 hu
  unfold binary odds at hh
  linarith only [hh]

variable (e : OrthonormalBasis ι ℂ H)

lemma two_pass (hu : 0 < u) (hn : ∑ _i : ι, u = 1) (ρ : Density ι H)
    (hp : ∀ i, 0 < ρ.p i) (hl : Localized u ρ.p S) (hs : S.card ≤ 2) :
    2 * relative e ρ (fun _ => u) ≤ dissipation e ρ (fun _ => u) (refresh fun _ => u) := by
  classical
  obtain ⟨hd,hi⟩ := spectral e hu hn ρ hp
  obtain ⟨hf,hg⟩ := local_formula hu hl
  have hm := local_mass hn ρ.norm hl
  rw [hd,hi,hf,hg]
  interval_cases h : S.card
  · rw [card_eq_zero.mp h]
    simp
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    simp only [sum_singleton,Nat.cast_one,one_mul] at hm
    simp [hm,hu.ne']
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp h
  simp only [sum_pair hij,Nat.cast_ofNat] at hm ⊢
  exact pair_bound hu (hp i) (hp j) hm

/-! ## C. Three entries -/

private lemma log_gap : 0 < 5 * log (3/2) + 7 * log (3/4) := by
  have hh := log_pos (show (1:ℝ) < (3/2)^5 * (3/4)^7 by norm_num)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hh
  norm_num at hh
  exact hh

variable [DecidableEq ι]

/-- The three ratios are 3/2, 3/4 and 3/4. -/
def triple (u : ℝ) (i j k a : ι) :=
  if a = i then 3/2*u else if a = j ∨ a = k then 3/4*u else u

lemma three_fail (hu : 0 < u) (hn : ∑ _i : ι, u = 1) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    let p := triple u i j k
    (∀ a, 0 < p a) ∧ ∑ a, p a = 1 ∧
    loss u p < 2 * entropy u p := by
  let p := triple u i j k
  have hl : Localized u p {i,j,k} := by
    intro a ha
    simp only [mem_insert,mem_singleton,not_or] at ha
    simp [p,triple,ha.1,ha.2.1,ha.2.2]
  have hi : p i = 3/2*u := by simp [p,triple]
  have hj : p j = 3/4*u := by simp [p,triple,hij.symm]
  have hk : p k = 3/4*u := by simp [p,triple,hik.symm]
  have hmem : i ∉ ({j,k} : Finset ι) := by simp [hij,hik]
  refine ⟨fun a => ?_,?_,?_⟩
  · unfold triple
    split_ifs <;> positivity
  · have hh := restrict_sum hl (fun x => x-u) (sub_self _)
    rw [sum_sub_distrib,hn,sum_insert hmem,sum_pair hjk,hi,hj,hk] at hh
    change ∑ a, p a = 1
    linarith
  obtain ⟨hd,he⟩ := local_formula hu hl
  change loss u p < 2 * entropy u p
  rw [he,hd,sum_insert hmem,sum_insert hmem,sum_pair hjk,sum_pair hjk,hi,hj,hk,
    mul_div_cancel_right₀ _ hu.ne',mul_div_cancel_right₀ _ hu.ne']
  linarith only [mul_pos hu log_gap]

lemma below_two [Nontrivial ι] (hu : 0 < u) (hn : ∑ _i : ι, u = 1) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    optimum e (fun _ => u) (refresh fun _ => u) < 2 := by
  have h := reset_network hu (fun _ : ι => le_rfl) hn
  have ha := (diagonal_iff e hu hn _).mp (sharp_constant e h.positive hn h.rates).1
  obtain ⟨hp,ht,hf⟩ := three_fail hu hn hij hik hjk
  have hd : 0 < entropy u (triple u i j k) := by
    have hi : 0 ≤ loss u (triple u i j k) := by
      refine sum_nonneg fun a _ => ?_
      rw [log_div (hp a).ne' hu.ne']
      rcases le_total u (triple u i j k a) with hle | hle
      · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (log_le_log hu hle))
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (log_le_log (hp a) hle))
    linarith
  exact lt_of_mul_lt_mul_right ((ha _ hp ht).trans_lt hf) hd.le

end QuantumRelaxation.UniformReset
