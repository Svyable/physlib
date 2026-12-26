/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import QuantumInfo.Measurements.SensorEvidence

/-!
# Sharp field thresholds for induction coils

Uniform normal field changes admit exact deterministic and probabilistic inverse bounds.

## i. Overview

The per-turn flux change is effective area times field change. All quantities
use a common system of units. A robust trigger must survive every bounded
offset. For reverse inference, a conditional trigger probability lower bound
and a conditional second moment upper bound constrain the coupling to a
known drive. The probability is a property of the law, not a sample fraction.
Offsets may have nonzero mean. A two-point law realizes the boundary.

## ii. Key results

- `GuessTrial.Coil.guaranteed_iff` gives the minimum guaranteed field change.
- `GuessTrial.Coil.coupling_floor` works for arbitrary finite noise laws.
- `GuessTrial.Coil.coupling_iff` proves attainability with a single random pulse.

## iii. Table of contents

- A. Guaranteed detection
- B. Inference under a second moment budget
- C. Attainment

## iv. References

The finite-window induction model and trigger convention are from
`QuantumInfo.Measurements.SensorEvidence`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.Coil

variable {ι : Type*} [Fintype ι]

/-! ## A. Guaranteed detection -/

/-- Gain from a uniform change of normal field to average voltage magnitude. -/
def gain (c : Coil ι) (area : ℝ) : ℝ := c.turns * area / c.duration

lemma abs_emf (c : Coil ι) {area field : ℝ} (ha : 0 < area)
    (hf : c.fluxChange = area * field) : |c.emf| = |field| * c.gain area := by
  rw [emf, hf, abs_div, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _),
    abs_mul, abs_of_pos ha, abs_of_pos c.duration_pos, gain]
  ring

/-- The least favorable offset cancels as much of the signal as possible. -/
lemma robust_iff {u v r : ℝ} (hv : 0 < v) (hr : 0 ≤ r) :
    (∀ e : ℝ, |e| ≤ r → v ≤ |u + e|) ↔ v + r ≤ |u| := by
  constructor
  · intro h
    have hu : r < |u| := by
      by_contra! hr'
      have := h (-u) (by rwa [abs_neg])
      rw [add_neg_cancel, abs_zero] at this
      exact hv.not_ge this
    rcases le_total 0 u with hpos | hneg
    · rw [abs_of_nonneg hpos] at hu ⊢
      have := h (-r) (by rw [abs_neg, abs_of_nonneg hr])
      rw [abs_of_nonneg (by linarith : 0 ≤ u + -r)] at this
      linarith
    · rw [abs_of_nonpos hneg] at hu ⊢
      have := h r (by rw [abs_of_nonneg hr])
      rw [abs_of_nonpos (by linarith : u + r ≤ 0)] at this
      linarith
  · intro h e he
    have := abs_add_le (u + e) (-e)
    rw [add_neg_cancel_right, abs_neg] at this
    linarith

/-- Exact minimum magnitude of a field change guaranteeing a voltage trigger
for every additive disturbance of magnitude at most `r`. -/
lemma guaranteed_iff (c : Coil ι) {area field v r : ℝ} (ha : 0 < area)
    (hn : 0 < c.turns) (hf : c.fluxChange = area * field) (hv : 0 < v) (hr : 0 ≤ r) :
    (∀ e : ℝ, |e| ≤ r → v ≤ |c.emf + e|) ↔ (v + r) / c.gain area ≤ |field| := by
  rw [robust_iff hv hr, c.abs_emf ha hf, div_le_iff₀
    (show 0 < c.gain area from div_pos (mul_pos (Nat.cast_pos.mpr hn) ha) c.duration_pos)]

/-! ## B. Inference under a second moment budget -/

/-- Mean squared voltage noise, including any systematic offset. -/
def noisePower (c : Coil ι) : ℝ := ∑ i, (c.mass i : ℝ) * c.noise i ^ 2

/-- Each trigger pays at least the squared shortfall in noise power. -/
lemma trigger_cost (c : Coil ι) (v : ℝ) :
    (c.trigger v : ℝ) * (max 0 (v - |c.emf|)) ^ 2 ≤ c.noisePower := by
  unfold noisePower
  change (∑ i, if v ≤ |c.emf + c.noise i| then (c.mass i : ℝ) else 0) * _ ≤ _
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split
  · have h : max 0 (v - |c.emf|) ≤ |c.noise i| :=
      max_le (abs_nonneg _) (by
        linarith only [‹v ≤ |c.emf + c.noise i|›, abs_add_le c.emf (c.noise i)])
    apply mul_le_mul_of_nonneg_left _ (c.mass i).2.1
    simpa only [sq_abs] using pow_le_pow_left₀ (le_max_left _ _) h 2
  · rw [zero_mul]
    exact mul_nonneg (c.mass i).2.1 (sq_nonneg _)

/-- A lower bound on the true trigger probability and an upper bound on the
second moment force a minimum signal voltage. -/
lemma emf_floor (c : Coil ι) {p v m : ℝ} (hp : 0 < p) (ht : p ≤ (c.trigger v : ℝ))
    (hm : c.noisePower ≤ m) : v - Real.sqrt (m / p) ≤ |c.emf| := by
  rw [sub_le_comm]
  apply (le_max_right 0 _).trans
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hp, mul_comm]
  exact (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans ((c.trigger_cost v).trans hm)

/-- Infer a coupling magnitude from a calibrated drive, including the case in
which the noise budget alone explains the entire response. -/
lemma coupling_floor (c : Coil ι) {area drive g p v m : ℝ} (ha : 0 < area)
    (hn : 0 < c.turns) (hd : drive ≠ 0) (hf : c.fluxChange = area * (g * drive))
    (hp : 0 < p) (ht : p ≤ (c.trigger v : ℝ)) (hm : c.noisePower ≤ m) :
    max 0 (v - Real.sqrt (m / p)) / (|drive| * c.gain area) ≤ |g| := by
  have hg : 0 < c.gain area := div_pos (mul_pos (Nat.cast_pos.mpr hn) ha) c.duration_pos
  rw [div_le_iff₀ (mul_pos (abs_pos.mpr hd) hg), ← mul_assoc, ← abs_mul, ← c.abs_emf ha hf]
  exact max_le (abs_nonneg _) (c.emf_floor hp ht hm)

/-! ## C. Attainment -/

/-- Keep the geometry and flux. Apply a voltage pulse `e` with probability `p`. -/
def pulsed (c : Coil ι) (p : Prob) (e : ℝ) : Coil Bool where
  turns := c.turns
  fluxChange := c.fluxChange
  duration := c.duration
  duration_pos := c.duration_pos
  noise b := if b then e else 0
  mass := ⟨fun b ↦ if b then p else
    ⟨1 - (p : ℝ), sub_nonneg.mpr p.2.2, sub_le_self _ p.2.1⟩, by
      rw [Fintype.sum_bool]
      change (p : ℝ) + (1 - (p : ℝ)) = 1
      ring⟩

lemma pulsed_power (c : Coil ι) (p : Prob) (e : ℝ) :
    (c.pulsed p e).noisePower = (p : ℝ) * e ^ 2 := by
  rw [noisePower, Fintype.sum_bool]
  change (p : ℝ) * e ^ 2 + (1 - (p : ℝ)) * 0 ^ 2 = _
  ring

lemma pulsed_trigger (c : Coil ι) (p : Prob) {e v : ℝ} (he : v ≤ |c.emf + e|) :
    (p : ℝ) ≤ ((c.pulsed p e).trigger v : ℝ) := by
  let d := c.pulsed p e
  change _ ≤ ∑ i, if v ≤ |d.emf + d.noise i| then (d.mass i : ℝ) else 0
  rw [Fintype.sum_bool, ite_eq_left (show v ≤ |d.emf + d.noise true| from he)]
  apply le_add_of_nonneg_right
  split
  · exact (d.mass false).2.1
  · exact le_rfl

/-- Sharpness for every fixed coil. A two-point law suffices whenever any
noise law of the specified second moment budget could explain the rate. -/
lemma possible_iff (c : Coil ι) (p : Prob) {v m : ℝ} (hp : 0 < (p : ℝ)) (hm : 0 ≤ m) :
    (∃ e : ℝ, (p : ℝ) ≤ ((c.pulsed p e).trigger v : ℝ) ∧
      (c.pulsed p e).noisePower ≤ m) ↔ v - Real.sqrt (m / (p : ℝ)) ≤ |c.emf| := by
  constructor
  · rintro ⟨e, ht, hb⟩
    exact (c.pulsed p e).emf_floor hp ht hb
  · intro h
    let r := Real.sqrt (m / (p : ℝ))
    have hr : (p : ℝ) * r ^ 2 = m := by
      rw [Real.sq_sqrt (div_nonneg hm hp.le), mul_div_cancel₀ _ hp.ne']
    change v - r ≤ _ at h
    rcases le_total 0 c.emf with hs | hs
    · rw [abs_of_nonneg hs] at h
      refine ⟨r, c.pulsed_trigger p ((sub_le_iff_le_add.mp h).trans (le_abs_self _)), ?_⟩
      rw [pulsed_power, hr]
    · rw [abs_of_nonpos hs] at h
      refine ⟨-r, c.pulsed_trigger p ?_, ?_⟩
      · exact le_trans (by linarith : v ≤ -(c.emf + -r)) (neg_le_abs _)
      · rw [pulsed_power, neg_sq, hr]

/-- The inferred lower bound is the exact feasibility boundary for the
coupling, even when the noise law can only have two atoms. -/
lemma coupling_iff (c : Coil ι) (p : Prob) {area drive g v m : ℝ} (ha : 0 < area)
    (hn : 0 < c.turns) (hd : drive ≠ 0) (hf : c.fluxChange = area * (g * drive))
    (hp : 0 < (p : ℝ)) (hm : 0 ≤ m) :
    (∃ e : ℝ, (p : ℝ) ≤ ((c.pulsed p e).trigger v : ℝ) ∧
      (c.pulsed p e).noisePower ≤ m) ↔
      max 0 (v - Real.sqrt (m / (p : ℝ))) / (|drive| * c.gain area) ≤ |g| := by
  have hg : 0 < c.gain area := div_pos (mul_pos (Nat.cast_pos.mpr hn) ha) c.duration_pos
  rw [c.possible_iff p hp hm, div_le_iff₀ (mul_pos (abs_pos.mpr hd) hg),
    ← mul_assoc, ← abs_mul, ← c.abs_emf ha hf, max_le_iff, and_iff_right (abs_nonneg _)]

end GuessTrial.Coil

end
