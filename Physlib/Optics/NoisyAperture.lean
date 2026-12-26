/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Optics.SourceCoherence
public import Mathlib.Basic.ENNReal.Basic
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

For at most s emitters per sky, the counterpart radius scales with the noise
raised to the power 1 / (2s - 1) at fixed minimum flux. Interleaved binomial
clusters witness this exponent for a fixed positive harmonic bandwidth. The
constants in the upper and lower estimates need not agree.

## ii. Key results

- `Optics.NoisyAperture.isolate` bounds one coefficient by successive cancellations.
- `Optics.NoisyAperture.planar` allows different projected baselines for each rival.
- `Optics.NoisyAperture.counterpart` forces a nearby source in every consistent sky.
- `Optics.NoisyAperture.obstruction` constructs indistinguishable binomial clusters.
- `Optics.NoisyAperture.design` optimizes separation under per-baseline risk limits.

## iii. Table of contents

- A. Cancellation of competing sources
- B. Planar Fourier data
- C. Consecutive harmonics
- D. Binomial obstruction
- E. Calibration constrained baseline choice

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
      exact add_le_add (h _ (insert_subset_insert a hU)) (h U (hU.trans (subset_insert _ _)))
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
    exact prod_le_prod₀ (fun _ _ => hd) hn
  exact ht.not_ge ((mul_le_mul hm hp (pow_nonneg hd _) (abs_nonneg _)).trans
    (harmonic S w hu z hz hs h))

/-- A sufficiently bright isolated source must have a nearby counterpart in every
sparse reconstruction consistent with the data. No separation is required inside
the proposed reconstruction. The threshold uses only the sparsity cap. -/
lemma counterpart (S T : Finset ℂ) (f g : ℂ → ℝ) (z : ℂ) (hz : z ∈ S)
    {s : ℕ} (hs : S.card ≤ s) (ht : T.card ≤ s) (hu : ∀ x ∈ S ∪ T, ‖x‖ = 1)
    (hf : ∀ x ∉ S, f x = 0) (hg : ∀ x ∉ T, g x = 0)
    (y : ℕ → ℂ) {ε d : ℝ} (hd : 0 < d) (hd' : d ≤ 2)
    (hsep : ∀ x ∈ S.erase z, d ≤ ‖z - x‖)
    (ha : ∀ k ≤ s, ‖moment S f k - y k‖ ≤ ε)
    (hb : ∀ k ≤ s, ‖moment T g k - y k‖ ≤ ε)
    (h : 2 * ε < |f z| * (d / 2) ^ (2 * s - 1)) :
    ∃ x ∈ T, ‖z - x‖ < d := by
  by_cases hzt : z ∈ T
  · exact ⟨z, hzt, by simpa using hd⟩
  have hz' : z ∈ S ∪ T := mem_union_left _ hz
  have hm (k : ℕ) (hk : k ≤ s) : ‖moment (S ∪ T) (f - g) k‖ ≤ 2 * ε := by
    have h₁ : moment (S ∪ T) f k = moment S f k :=
      (sum_subset subset_union_left (fun x _ hx => by simp [hf x hx])).symm
    have h₂ : moment (S ∪ T) g k = moment T g k :=
      (sum_subset subset_union_right (fun x _ hx => by simp [hg x hx])).symm
    have he : moment (S ∪ T) (f - g) k = moment (S ∪ T) f k - moment (S ∪ T) g k := by
      simp only [moment, Pi.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
    rw [he, h₁, h₂, show moment S f k - moment T g k =
      (moment S f k - y k) - (moment T g k - y k) by ring, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (ha k hk) (hb k hk))
  let n := ((S ∪ T).erase z).card
  have hn : n ≤ 2 * s - 1 := by
    unfold n
    rw [card_erase_of_mem hz']
    have := card_union_le S T
    omega
  have hp := pow_le_pow_of_le_one (by linarith : 0 ≤ d / 2) (by linarith) hn
  have he := h.trans_le (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
  rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity), mul_comm (2 * ε)] at he
  obtain ⟨x, hx, hnear⟩ := nearby (S ∪ T) (f - g) hu z hz' (by omega : n ≤ 2 * s)
    hd.le (by simp [hg z hzt] : |f z| ≤ |(f - g) z|) hm he
  obtain ⟨hne, hx⟩ := mem_erase.mp hx
  exact ⟨x, (mem_union.mp hx).resolve_left fun hx =>
    hnear.not_ge (hsep x (mem_erase.mpr ⟨hne, hx⟩)), hnear⟩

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
  simp only [Nat.add_zero, one_pow]
  have even : (-r ^ k) ^ (2 * i) = (r ^ (2 * i)) ^ k := by
    rw [pow_mul, neg_sq, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm k]
  rw [pow_succ (-r ^ k), even, pow_succ r, mul_pow]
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

/-- At twice the error radius, the midpoint gives one data set fitting both skies. -/
lemma shared_data (s : ℕ) (r : ℂ) (hr : ‖r‖ = 1) (K : ℕ) {ε : ℝ}
    (h : (K * ‖1 - r‖) ^ (2 * s + 1) ≤ 2 * ε) :
    ∃ y : ℕ → ℂ, ∀ k ≤ K, ‖cluster s 0 r k - y k‖ ≤ ε ∧ ‖cluster s 1 r k - y k‖ ≤ ε := by
  have half (a b : ℂ) (hab : ‖a - b‖ ≤ 2 * ε) : ‖a - (a + b) / 2‖ ≤ ε := by
    rw [show a - (a + b) / 2 = (a - b) / 2 by ring, norm_div, Complex.norm_ofNat]
    linarith
  refine ⟨fun k => (cluster s 0 r k + cluster s 1 r k) / 2, fun k hk => ?_⟩
  have he := (cluster_band s r hr hk).trans h
  refine ⟨half _ _ he, ?_⟩
  dsimp only
  rw [add_comm]
  rw [norm_sub_rev] at he
  exact half _ _ he

/-- Both offsets give strictly positive flux at each listed emitter. -/
lemma cluster_positive (s i offset : ℕ) (hi : i ≤ s) (ho : offset ≤ 1) :
    0 < (2 * s + 1).choose (2 * i + offset) := Nat.choose_pos (by omega)

private lemma short_arc (r : ℂ) (hr : ‖r‖ = 1) (n : ℕ) (h : n * ‖1 - r‖ ≤ 1)
    (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : ‖1 - r‖ ≤ ‖1 - r ^ k‖ := by
  have hpos (i : ℕ) (hi : i ∈ range k) : 0 ≤ (r ^ i).re := by
    have hil : (i : ℝ) ≤ n := by exact_mod_cast (mem_range.mp hi).le.trans hkn
    have he := (Complex.re_le_norm (1 - r ^ i)).trans ((chord_power r hr i).trans
      ((mul_le_mul_of_nonneg_right hil (norm_nonneg _)).trans h))
    rw [Complex.sub_re, Complex.one_re] at he
    linarith
  have hl : 1 ≤ ‖∑ i ∈ range k, r ^ i‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [Complex.re_sum]
    simpa using single_le_sum hpos (mem_range.mpr hk)
  rw [norm_sub_rev, norm_sub_rev (1 : ℂ) (r ^ k), ← geom_sum_mul, norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) hl

/-- Arbitrarily tight positive clusters exhibit the same exponent as the recovery
bound. The even sky has unit flux at 1. Every other listed node, in either sky,
is at least the adjacent chord away from 1. Both fit the displayed error radius. -/
lemma obstruction (s K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ 0 < ‖1 - r‖ ∧ ‖1 - r‖ < δ ∧
      (∀ k : ℕ, 0 < k → k ≤ 2 * s + 1 → ‖1 - r‖ ≤ ‖1 - r ^ k‖) ∧
      ∃ y : ℕ → ℂ, ∀ k ≤ K,
        ‖cluster s 0 r k - y k‖ ≤ (K * ‖1 - r‖) ^ (2 * s + 1) / 2 ∧
        ‖cluster s 1 r k - y k‖ ≤ (K * ‖1 - r‖) ^ (2 * s + 1) / 2 := by
  let n := 2 * s + 1
  have hn : (0 : ℝ) < n := by unfold n; positivity
  let t := min 1 (min (δ / 4) (1 / (2 * n)))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := min_le_left _ _
  have hb : t ≤ min (δ / 4) (1 / (2 * n)) := min_le_right _ _
  let r := phasor t
  have hr : ‖r‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he : ‖1 - r‖ ≤ 2 * t := by
    rw [norm_sub_rev]
    have ha : ‖(t : ℂ) * Complex.I‖ = t := by simp [abs_of_pos ht]
    simpa only [r, phasor, ha] using Complex.norm_exp_sub_one_le (ha.le.trans ht')
  have hsmall : (n : ℝ) * ‖1 - r‖ ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left he hn.le).trans
    have ha := (le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mp (le_min_iff.mp hb).2
    linarith
  refine ⟨r, hr, ?_, by linarith [(le_min_iff.mp hb).1], short_arc r hr n hsmall,
    shared_data s r hr K (by linarith)⟩
  apply norm_pos_iff.mpr
  intro hz
  have ha := congrArg Complex.im (sub_eq_zero.mp hz)
  have hp := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.two_le_pi])
  simp only [r, phasor, Complex.one_im, Complex.exp_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, sub_zero, add_zero, Real.exp_zero, one_mul] at ha
  linarith

/-!

## E. Calibration constrained baseline choice

-/

open scoped ENNReal

/-- Chord product in the planar flux error certificate. -/
def gain (S : Finset Point) (z : Point) (b : Point → Point) : ℝ :=
  ∏ i ∈ S.erase z, ‖phasor (phase (b i) z) - phasor (phase (b i) i)‖

/-- With independent risk limits on each chosen frequency, optimizing each chord
maximizes the product. The best product vanishes exactly when a rival aliases
on every affordable baseline. Sampling their subset sums is still required. -/
lemma design (S : Finset Point) (z : Point) (menu : Finset Point) (risk : Point → ℝ≥0∞)
    (B : ℝ≥0∞) (h : ∃ u ∈ menu, risk u ≤ B) :
    ∃ b : Point → Point, (∀ i, b i ∈ menu ∧ risk (b i) ≤ B) ∧
      (∀ c : Point → Point, (∀ i ∈ S.erase z, c i ∈ menu ∧ risk (c i) ≤ B) →
        gain S z c ≤ gain S z b) ∧
      (gain S z b = 0 ↔ ∃ i ∈ S.erase z, ∀ u ∈ menu, risk u ≤ B →
        ∃ n : ℤ, cycles u (z - i) = n) := by
  classical
  let chord := fun (i u : Point) => ‖phasor (phase u z) - phasor (phase u i)‖
  obtain ⟨u, hu, hr⟩ := h
  have best (i : Point) : ∃ v ∈ menu, risk v ≤ B ∧
      ∀ w ∈ menu, risk w ≤ B → chord i w ≤ chord i v := by
    obtain ⟨v, hv, hm⟩ := (menu.filter (fun w => risk w ≤ B)).exists_max_image (chord i)
      ⟨u, mem_filter.mpr ⟨hu, hr⟩⟩
    exact ⟨v, (mem_filter.mp hv).1, (mem_filter.mp hv).2,
      fun w hw hw' => hm w (mem_filter.mpr ⟨hw, hw'⟩)⟩
  choose b hb hrisk hm using best
  refine ⟨b, fun i => ⟨hb i, hrisk i⟩, ?_, ?_⟩
  · intro c hc
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i hi => hm i (c i) (hc i hi).1 (hc i hi).2)
  · rw [gain, prod_eq_zero_iff]
    constructor
    · rintro ⟨i, hi, he⟩
      refine ⟨i, hi, fun w hw hw' => (SourceCoherence.phase_class _ _ _).mp ?_⟩
      apply sub_eq_zero.mp
      exact norm_eq_zero.mp (le_antisymm ((hm i w hw hw').trans he.le) (norm_nonneg _))
    · rintro ⟨i, hi, he⟩
      exact ⟨i, hi, norm_eq_zero.mpr (sub_eq_zero.mpr
        ((SourceCoherence.phase_class _ _ _).mpr (he _ (hb i) (hrisk i))))⟩

end Optics.NoisyAperture

end
