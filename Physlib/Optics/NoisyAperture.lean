/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Optics.SpatialAliasing
public import Physlib.Optics.SparseHarmonics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Noise bounds for sparse Fourier imaging

A product of phase separations controls the flux error at an individual source.

## i. Overview

Compare two candidate skies on the union of their supports, filling missing weights
with zero. Each competing position may use its own baseline. The required samples
are the subset sums of those baselines, including zero. Repeated baselines yield
ordinary harmonics. At a common observation, each candidate's error contributes
to the difference bound.

## ii. Key results

- `Optics.NoisyAperture.isolate` bounds one coefficient by successive cancellations.
- `Optics.NoisyAperture.planar` allows different projected baselines for each rival.

## iii. Table of contents

- A. Cancellation of competing sources
- B. Planar Fourier data
- C. Consecutive harmonics
- D. Binomial obstruction

## iv. References

- See `Physlib.Optics.SpatialAliasing` for the spatial frequency convention.

-/

@[expose] public section

noncomputable section

namespace Optics.NoisyAperture

open Finset FringeContrast SpatialAliasing

/-!

## A. Cancellation of competing sources

-/

variable {X : Type*}

/-- A sample of a signed or complex flux difference using a product of responses. -/
def mixed (S : Finset X) (w : X → ℂ) (R : X → X → ℂ) (T : Finset X) : ℂ :=
  ∑ x ∈ S, w x * ∏ i ∈ T, R i x

private lemma cancel_bound (S T : Finset X) (w : X → ℂ) (R : X → X → ℂ)
    (hu : ∀ i ∈ T, ‖R i i‖ = 1) {ε : ℝ} (h : ∀ U ⊆ T, ‖mixed S w R U‖ ≤ ε) :
    ‖∑ x ∈ S, w x * ∏ i ∈ T, (R i x - R i i)‖ ≤ 2 ^ T.card * ε := by
  classical
  induction T using Finset.induction_on generalizing w ε with
  | empty => simpa [mixed] using h ∅ (by simp)
  | @insert a T ha ih =>
    let v := fun x => w x * (R a x - R a a)
    have hv (U : Finset X) (hU : U ⊆ T) : ‖mixed S v R U‖ ≤ 2 * ε := by
      have he : mixed S v R U = mixed S w R (insert a U) - R a a * mixed S w R U := by
        unfold mixed
        rw [mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro x _
        rw [prod_insert (fun hx => ha (hU hx))]
        unfold v
        ring
      rw [he]
      apply (norm_sub_le _ _).trans
      rw [norm_mul, hu a (mem_insert_self _ _), one_mul, two_mul]
      exact add_le_add (h _ (insert_subset_insert hU)) (h U (hU.trans (subset_insert _ _)))
    simp only [prod_insert ha, card_insert_of_notMem ha, ← mul_assoc]
    simpa only [v, pow_succ, mul_assoc] using ih v (fun i hi => hu i (mem_insert_of_mem hi)) hv

/-- The coefficient times the product of all rival chord lengths is controlled by
the uniform sample discrepancy. No separation assumption is needed for this form. -/
lemma isolate [DecidableEq X] (S : Finset X) (w : X → ℂ) (R : X → X → ℂ)
    (z : X) (hu : ∀ i ∈ S.erase z, ‖R i i‖ = 1) (hz : z ∈ S) {ε : ℝ}
    (h : ∀ U ⊆ S.erase z, ‖mixed S w R U‖ ≤ ε) :
    ‖w z‖ * ∏ i ∈ S.erase z, ‖R i z - R i i‖ ≤ 2 ^ (S.erase z).card * ε := by
  have he := cancel_bound S (S.erase z) w R hu h
  rw [sum_eq_single_of_mem z hz, norm_mul, norm_prod] at he
  · exact he
  · intro x hx hne
    rw [prod_eq_zero (mem_erase.mpr ⟨hne, hx⟩) (sub_self _), mul_zero]

/-!

## B. Planar Fourier data

-/

/-- Signed flux visibility on a finite support at a projected frequency. -/
def fourier (S : Finset Point) (w : Point → ℝ) (u : Point) : ℂ :=
  ∑ x ∈ S, (w x : ℂ) * phasor (phase u x)

private lemma combine (b : Point → Point) (T : Finset Point) (x : Point) :
    ∏ i ∈ T, phasor (phase (b i) x) = phasor (phase (∑ i ∈ T, b i) x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [phase, cycles, phasor]
  | @insert a T ha ih =>
    have he (u v : Point) : phase (u + v) x = phase u x + phase v x := by
      simp only [phase, cycles, Prod.fst_add, Prod.snd_add]
      ring
    rw [prod_insert ha, sum_insert ha, ih, he]
    simp only [phasor, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Two candidate skies fitting the same noisy complex readings. Each rival may use
a different baseline, provided all their subset sums are sampled. -/
lemma planar (S : Finset Point) (f g : Point → ℝ) (b : Point → Point)
    (z : Point) (hz : z ∈ S) (y : Point → ℂ) {ε : ℝ}
    (hf : ∀ T ⊆ S.erase z, ‖fourier S f (∑ i ∈ T, b i) - y (∑ i ∈ T, b i)‖ ≤ ε)
    (hg : ∀ T ⊆ S.erase z, ‖fourier S g (∑ i ∈ T, b i) - y (∑ i ∈ T, b i)‖ ≤ ε) :
    |f z - g z| * ∏ i ∈ S.erase z, ‖phasor (phase (b i) z) - phasor (phase (b i) i)‖ ≤
      2 ^ (S.erase z).card * (2 * ε) := by
  let R := fun i x => phasor (phase (b i) x)
  have hu (i : Point) : ‖R i i‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have ha (U : Finset Point) (hU : U ⊆ S.erase z) :
      ‖mixed S (fun x => ↑(f x - g x)) R U‖ ≤ 2 * ε := by
    simp only [mixed, R, combine, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
    let u := ∑ i ∈ U, b i
    change ‖fourier S f u - fourier S g u‖ ≤ 2 * ε
    rw [show fourier S f u - fourier S g u =
      (fourier S f u - y u) - (fourier S g u - y u) by ring, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hf U hU) (hg U hU))
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    isolate S (fun x => ↑(f x - g x)) R z (fun i _ => hu i) hz ha

/-!

## C. Consecutive harmonics

-/

open SparseHarmonics
open scoped ComplexConjugate

private lemma window (S : Finset ℂ) (w : ℂ → ℝ) (hu : ∀ x ∈ S, ‖x‖ = 1)
    {s : ℕ} {ε : ℝ} (h : ∀ k ≤ s, ‖moment S w k‖ ≤ ε) (k : ℕ) (hk : k ≤ 2 * s) :
    ‖∑ x ∈ S, ((w x : ℂ) * conj x ^ s) * x ^ k‖ ≤ ε := by
  by_cases hs : s ≤ k
  · apply le_trans _ (h (k - s) (by omega))
    apply le_of_eq
    congr 1
    exact sum_congr rfl fun x hx => by rw [mul_assoc, shift (hu x hx), ite_eq_left hs]
  · apply le_trans _ (h (s - k) (by omega))
    apply le_of_eq
    rw [← Complex.norm_conj (moment S w (s - k))]
    simp only [moment, map_sum, map_mul, Complex.conj_ofReal, map_pow]
    congr 1
    exact sum_congr rfl fun x hx => by rw [mul_assoc, shift (hu x hx), ite_eq_right hs]

/-- A noisy version of harmonic uniqueness. The real signed weights are the flux
differences on the union of two supports. Only orders zero through s are used. -/
lemma harmonic (S : Finset ℂ) (w : ℂ → ℝ) (hu : ∀ x ∈ S, ‖x‖ = 1)
    (z : ℂ) (hz : z ∈ S) {s : ℕ} (hs : (S.erase z).card ≤ 2 * s)
    {ε : ℝ} (h : ∀ k ≤ s, ‖moment S w k‖ ≤ ε) :
    |w z| * ∏ x ∈ S.erase z, ‖z - x‖ ≤ 2 ^ (S.erase z).card * ε := by
  let v := fun x => (w x : ℂ) * conj x ^ s
  have ha (U : Finset ℂ) (hU : U ⊆ S.erase z) :
      ‖mixed S v (fun _ x => x) U‖ ≤ ε := by
    simp only [mixed, v, prod_const]
    exact window S w hu h U.card ((card_le_card hU).trans hs)
  have he := isolate S v (fun _ x => x) z (fun i hi => hu i (mem_erase.mp hi).2) hz ha
  simpa [v, norm_pow, hu z hz] using he

/-- An omitted source of flux at least m cannot be separated by d from every
competitor if the measured discrepancy falls below the indicated threshold. -/
lemma nearby (S : Finset ℂ) (w : ℂ → ℝ) (hu : ∀ x ∈ S, ‖x‖ = 1)
    (z : ℂ) (hz : z ∈ S) {s : ℕ} (hs : (S.erase z).card ≤ 2 * s)
    {ε d m : ℝ} (hd : 0 ≤ d) (hm : m ≤ |w z|) (h : ∀ k ≤ s, ‖moment S w k‖ ≤ ε)
    (ht : 2 ^ (S.erase z).card * ε < m * d ^ (S.erase z).card) :
    ∃ x ∈ S.erase z, ‖z - x‖ < d := by
  by_contra! hn
  have hp : d ^ (S.erase z).card ≤ ∏ x ∈ S.erase z, ‖z - x‖ := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => hd) hn
  exact ht.not_ge ((mul_le_mul hm hp (pow_nonneg hd _) (abs_nonneg _)).trans
    (harmonic S w hu z hz hs h))

/-!

## D. Binomial obstruction

-/

/-- Two interleaved skies. The offset is zero for the even sky and one for the odd sky.
Each has s + 1 indexed emitters and positive binomial fluxes. -/
def cluster (s offset : ℕ) (r : ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ range (s + 1), (((2 * s + 1).choose (2 * i + offset) : ℕ) : ℂ) *
    (r ^ (2 * i + offset)) ^ k

private lemma pairs (f : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

/-- Exact order of cancellation. The skies agree at DC, yet differ at order one
whenever the adjacent nodes differ. For s = 1 this is a pair of binaries. -/
lemma cluster_gap (s : ℕ) (r : ℂ) (k : ℕ) :
    cluster s 0 r k - cluster s 1 r k = (1 - r ^ k) ^ (2 * s + 1) := by
  unfold cluster
  rw [← sum_sub_distrib, sub_eq_neg_add (1 : ℂ), add_pow,
    show 2 * s + 1 + 1 = 2 * (s + 1) by omega, pairs]
  apply sum_congr rfl
  intro i _
  simp only [Nat.add_zero, one_pow, pow_succ (- (r ^ k)), pow_mul (- (r ^ k)),
    neg_sq, ← pow_mul, Nat.mul_comm k (2 * i), pow_succ r, mul_pow]
  ring

private lemma chord_power (r : ℂ) (hr : ‖r‖ = 1) (k : ℕ) :
    ‖1 - r ^ k‖ ≤ k * ‖1 - r‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 1 - r ^ (k + 1) = (1 - r ^ k) + r ^ k * (1 - r) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_pow, hr, one_pow, one_mul, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left ih _

/-- On any bounded harmonic band the discrepancy vanishes at least as fast as
the adjacent chord raised to twice the number of emitters minus one. -/
lemma cluster_band (s : ℕ) (r : ℂ) (hr : ‖r‖ = 1) {k K : ℕ} (hk : k ≤ K) :
    ‖cluster s 0 r k - cluster s 1 r k‖ ≤ (K * ‖1 - r‖) ^ (2 * s + 1) := by
  rw [cluster_gap, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((chord_power r hr k).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (norm_nonneg _))) _

end Optics.NoisyAperture

end
