/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import QuantumInfo.Measurements.RadicalPairHyperfine

/-!
# Capacity of a binary sensor

The extreme trigger probabilities determine the exact capacity of a finite stimulus alphabet.

## i. Overview

Information is output entropy minus mean conditional entropy, in nats per
use of the channel. For two distinct trigger probabilities the chord of
binary entropy determines a parallel tangent. The vertical separation is
the largest possible mutual information. A mixture of the two endpoints
realizes it. Intermediate trigger probabilities cannot improve the result.

The physical application assumes a single binary product readout per trial.
This is a channel law. No estimates of environmental noise, stimulus
frequencies or organism-level data rates enter the calculation.

## ii. Key results

- `info_le` and `attained` establish the two-input formula including boundary cases.
- `finite_capacity` proves optimality of an input supported on two extreme settings.
- `sensor_le` bounds transmission through the readout of a radical pair.
- `field_capacity_zero` characterizes exact on/off information loss.

## iii. Table of contents

- A. Entropy geometry
- B. Attainable capacity
- C. Arbitrary finite inputs

## iv. References

The entropy convention is that of `Mathlib.Analysis.SpecialFunctions.BinaryEntropy`.
The physical channel is defined in `QuantumInfo.Measurements.RadicalPairHyperfine`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.BinaryChannel

open Real

/-! ## A. Entropy geometry -/

/-- Trigger probability at the optimum of binary entropy minus a linear cost. -/
def center (m : ℝ) : ℝ := 1 / (1 + exp m)

lemma center_mem (m : ℝ) : 0 < center m ∧ center m < 1 := by
  have h := add_pos zero_lt_one (exp_pos m)
  exact ⟨div_pos zero_lt_one h, (div_lt_one h).mpr (lt_add_of_pos_right _ (exp_pos _))⟩

lemma center_deriv (m : ℝ) : HasDerivAt binEntropy m (center m) := by
  obtain ⟨hp, hq⟩ := center_mem m
  apply (hasDerivAt_binEntropy hp.ne' hq.ne).congr_deriv
  rw [← log_div (sub_pos.mpr hq).ne' hp.ne', show (1 - center m) / center m = exp m by
    rw [div_eq_iff hp.ne']
    unfold center
    have h := add_pos zero_lt_one (exp_pos m)
    field_simp
    ring, log_exp]

/-- Supporting line for binary entropy with a prescribed slope. -/
lemma tangent (m : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    binEntropy x ≤ binEntropy (center m) + m * (x - center m) := by
  obtain ⟨hp, hq⟩ := center_mem m
  have hc : center m ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.le, hq.le⟩
  have h := strictConcave_binEntropy.concaveOn
  rcases lt_trichotomy x (center m) with hl | he | hg
  · have hs := h.le_slope_of_hasDerivAt hx hc hl (center_deriv m)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hl)] at hs
    linarith only [hs]
  · rw [he, sub_self, mul_zero, add_zero]
  · have hs := h.slope_le_of_hasDerivAt hc hx hg (center_deriv m)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hg)] at hs
    linarith only [hs]

/-- The supporting point for a chord is strictly inside its endpoints.
This also covers deterministic endpoint channels. -/
lemma center_between {a b : Prob} (hab : (a : ℝ) < (b : ℝ)) :
    center (slope binEntropy (a : ℝ) b) ∈ Set.Ioo (a : ℝ) (b : ℝ) := by
  have hd (x : ℝ) (hx : x ∈ Set.Ioo (a : ℝ) (b : ℝ)) :
      HasDerivAt binEntropy (log (1 - x) - log x) x :=
    hasDerivAt_binEntropy (a.2.1.trans_lt hx.1).ne' (hx.2.trans_le b.2.2).ne
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope binEntropy _ hab
    binEntropy_continuous.continuousOn hd
  have hp := a.2.1.trans_lt hx.1
  have hq := hx.2.trans_le b.2.2
  rw [slope_def_field, ← he, center, ← log_div (sub_pos.mpr hq).ne' hp.ne',
    exp_log (div_pos (sub_pos.mpr hq) hp)]
  have hu : 1 + (1 - x) / x = 1 / x := by
    field_simp
    ring
  rw [hu, one_div_one_div]
  exact hx

/-! ## B. Attainable capacity -/

/-- Mutual information in nats between an input bit and the trigger.
The probability of selecting the second input is `u`. -/
def info (a b u : Prob) : ℝ :=
  binEntropy (Receptor.mix u a b : ℝ) -
    ((1 - (u : ℝ)) * binEntropy a + (u : ℝ) * binEntropy b)

/-- Closed formula for the maximum information per use, in nats. -/
def capacity (a b : Prob) : ℝ :=
  if a = b then 0 else
    let m := slope binEntropy (a : ℝ) b
    binEntropy (center m) - (binEntropy a + m * (center m - a))

lemma chord (a b u : Prob) :
    (1 - (u : ℝ)) * binEntropy a + (u : ℝ) * binEntropy b =
      binEntropy a + slope binEntropy (a : ℝ) b * ((Receptor.mix u a b : ℝ) - a) := by
  have he : slope binEntropy (a : ℝ) b * ((b : ℝ) - a) = binEntropy b - binEntropy a := by
    rw [slope_def_field]
    by_cases h : (b : ℝ) = a
    · rw [h, sub_self, sub_self, mul_zero]
    · exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  simp only [Receptor.mix]
  linarith only [congrArg (fun x ↦ (u : ℝ) * x) he]

lemma mix_same (a u : Prob) : Receptor.mix u a a = a := by
  apply Subtype.ext
  simp only [Receptor.mix]
  ring

lemma info_le (a b u : Prob) : info a b u ≤ capacity a b := by
  rw [info, chord, capacity]
  split
  · subst b
    rw [mix_same, sub_self, mul_zero, add_zero, sub_self]
  · have h := tangent (slope binEntropy (a : ℝ) b) (Receptor.mix u a b).2
    dsimp only
    linarith only [h]

lemma mix_between {a b : Prob} {z : ℝ} (hz : z ∈ Set.Ioo (a : ℝ) (b : ℝ)) :
    ∃ u : Prob, (Receptor.mix u a b : ℝ) = z := by
  have hp := sub_pos.mpr (hz.1.trans hz.2)
  refine ⟨⟨(z - a) / ((b : ℝ) - a), div_nonneg (sub_nonneg.mpr hz.1.le) hp.le,
    (div_le_one hp).mpr (by linarith only [hz.2])⟩, ?_⟩
  simp only [Receptor.mix]
  field_simp
  ring

/-- An input prior reaches the formula for every channel, in either order. -/
lemma attained (a b : Prob) : ∃ u, info a b u = capacity a b := by
  by_cases h : a = b
  · subst b
    exact ⟨0, by simp [info, capacity, mix_same]⟩
  have hm : ∃ u, (Receptor.mix u a b : ℝ) = center (slope binEntropy (a : ℝ) b) := by
    rcases lt_or_gt_of_ne (show (a : ℝ) ≠ b from fun he ↦ h (Subtype.ext he)) with hab | hab
    · exact mix_between (center_between hab)
    · obtain ⟨u, hu⟩ := mix_between (center_between hab)
      refine ⟨⟨1 - (u : ℝ), sub_nonneg.mpr u.2.2, sub_le_self _ u.2.1⟩, ?_⟩
      rw [slope_comm, ← hu]
      simp only [Receptor.mix]
      ring
  obtain ⟨u, hu⟩ := hm
  exact ⟨u, by rw [info, chord, hu, capacity, ite_eq_right h]⟩

/-- A nonconstant binary sensor transmits strictly positive information,
already under a fair prior. -/
lemma capacity_pos {a b : Prob} (h : a ≠ b) : 0 < capacity a b := by
  let u : Prob := ⟨1/2, by constructor <;> norm_num⟩
  apply lt_of_lt_of_le _ (info_le a b u)
  rw [info, sub_pos]
  exact strictConcave_binEntropy.2 a.2 b.2 (fun he ↦ h (Subtype.ext he))
    (show 0 < 1 - (u : ℝ) by change (0:ℝ) < 1 - 1/2; norm_num)
    (show 0 < (u : ℝ) by change (0:ℝ) < 1/2; norm_num) (sub_add_cancel _ _)

lemma capacity_zero_iff (a b : Prob) : capacity a b = 0 ↔ a = b := by
  constructor
  · exact fun h ↦ by_contra fun hn ↦ (capacity_pos hn).ne' h
  · intro h
    rw [capacity, ite_eq_left h]

/-! ## C. Arbitrary finite inputs -/

variable {ι : Type*} [Fintype ι]

/-- Mutual information for a finite stimulus distribution and a binary output. -/
def finiteInfo (μ : ProbDistribution ι) (p : ι → Prob) : ℝ :=
  binEntropy (∑ i, (μ i : ℝ) * (p i : ℝ)) - ∑ i, (μ i : ℝ) * binEntropy (p i)

/-- Intermediate trigger probabilities cannot improve on the two endpoints.
Each input may induce a different mixture of the two extreme laws. -/
lemma finite_le (μ : ProbDistribution ι) (a b : Prob) (u : ι → Prob) :
    finiteInfo μ (fun i ↦ Receptor.mix (u i) a b) ≤ capacity a b := by
  let v := ∑ i, (μ i : ℝ) * (u i : ℝ)
  have hv : v ≤ 1 := by
    apply le_trans _ μ.normalized.le
    exact Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (μ i).2.1 (u i).2.2
  let prior : Prob := ⟨v, Finset.sum_nonneg (fun i _ ↦ mul_nonneg (μ i).2.1 (u i).2.1), hv⟩
  have affine (x y : ℝ) :
      ∑ i, (μ i : ℝ) * ((1 - (u i : ℝ)) * x + (u i : ℝ) * y) =
        (1 - (prior : ℝ)) * x + (prior : ℝ) * y := by
    change _ = (1 - v) * x + v * y
    simp only [v, mul_add, ← mul_assoc, mul_sub, mul_one, Finset.sum_add_distrib,
      ← Finset.sum_mul, Finset.sum_sub_distrib, μ.normalized]
  have ho : ∑ i, (μ i : ℝ) * (Receptor.mix (u i) a b : ℝ) =
      (Receptor.mix prior a b : ℝ) := affine a b
  rw [finiteInfo, ho]
  apply le_trans _ (info_le a b prior)
  unfold info
  apply sub_le_sub_left
  rw [← affine]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (μ i).2.1
  exact strictConcave_binEntropy.concaveOn.2 a.2 b.2 (sub_nonneg.mpr (u i).2.2)
    (u i).2.1 (sub_add_cancel _ _)

/-- A channel with any finite set of stimuli is bounded by its least and
greatest trigger probabilities. No ordering of the stimuli is required. -/
lemma range_le (μ : ProbDistribution ι) (p : ι → Prob) {a b : Prob}
    (ha : ∀ i, (a : ℝ) ≤ (p i : ℝ)) (hb : ∀ i, (p i : ℝ) ≤ (b : ℝ)) :
    finiteInfo μ p ≤ capacity a b := by
  have h (i) : ∃ u, Receptor.mix u a b = p i := by
    rcases (ha i).eq_or_lt with he | hl
    · refine ⟨0, Subtype.ext ?_⟩
      simpa [Receptor.mix] using he
    rcases (hb i).eq_or_lt with he | hu
    · refine ⟨1, Subtype.ext ?_⟩
      simpa [Receptor.mix] using he.symm
    obtain ⟨u, hm⟩ := mix_between (a := a) (b := b) (z := (p i : ℝ)) ⟨hl, hu⟩
    exact ⟨u, Subtype.ext hm⟩
  choose u hu using h
  rw [← funext hu]
  exact finite_le μ a b u

/-- The prior that puts mass `u` on stimulus `j` and the remainder on `i`. -/
def twoPoint [DecidableEq ι] (i j : ι) (u : Prob) : ProbDistribution ι := by
  let mass := fun k ↦ (if k = i then 1 - (u : ℝ) else 0) + (if k = j then (u : ℝ) else 0)
  have h (k) : mass k ∈ Set.Icc (0 : ℝ) 1 := by
    unfold mass
    split <;> split <;> constructor <;> linarith only [u.2.1, u.2.2]
  refine ⟨fun k ↦ ⟨mass k, h k⟩, ?_⟩
  change ∑ k, mass k = 1
  simp [mass, Finset.sum_add_distrib]

lemma twoPoint_mean [DecidableEq ι] (i j : ι) (u : Prob) (f : ι → ℝ) :
    ∑ k, (twoPoint i j u k : ℝ) * f k = (1 - (u : ℝ)) * f i + (u : ℝ) * f j := by
  change ∑ k, ((if k = i then 1 - (u : ℝ) else 0) + (if k = j then (u : ℝ) else 0)) *
    f k = _
  simp [add_mul, Finset.sum_add_distrib, ite_mul]

/-- Exact capacity with an attaining prior supported on just the two extreme
settings. The extrema may coincide, in which case the capacity is zero. -/
lemma finite_capacity (p : ι → Prob) (i j : ι)
    (hi : ∀ k, (p i : ℝ) ≤ (p k : ℝ)) (hj : ∀ k, (p k : ℝ) ≤ (p j : ℝ)) :
    IsGreatest (Set.range (fun μ ↦ finiteInfo μ p)) (capacity (p i) (p j)) := by
  classical
  constructor
  · obtain ⟨u, hu⟩ := attained (p i) (p j)
    refine ⟨twoPoint i j u, ?_⟩
    change finiteInfo (twoPoint i j u) p = _
    rw [finiteInfo, twoPoint_mean i j u (fun k ↦ (p k : ℝ)),
      twoPoint_mean i j u (fun k ↦ binEntropy (p k : ℝ))]
    exact hu
  · rintro _ ⟨μ, rfl⟩
    exact range_le μ p hi hj

/-- A finite collection of field settings with uncertain nuclear sectors can
transmit at most the capacity of its downstream biological readout. -/
lemma sensor_le (r : RadicalPair.Rates) (dark bright : Prob) (A : ℝ)
    (μ : ProbDistribution ι) (x : ι → ℝ) :
    finiteInfo μ (fun i ↦ r.readout dark bright (x i) A) ≤ capacity dark bright :=
  finite_le μ dark bright (fun i ↦ r.averaged (x i) A)

/-- Exact loss of information for zero versus nonzero applied splitting.
The last alternative is cancellation between the two nuclear sectors. -/
lemma field_capacity_zero (r : RadicalPair.Rates) (dark bright : Prob) (x h : ℝ) :
    capacity (r.readout dark bright x (2 * h)) (r.readout dark bright 0 (2 * h)) = 0 ↔
      bright = dark ∨ x = 0 ∨ r.scale x = 3 * (r.s + r.t) * h ^ 2 := by
  rw [capacity_zero_iff, r.blind_iff]

end GuessTrial.BinaryChannel

end
