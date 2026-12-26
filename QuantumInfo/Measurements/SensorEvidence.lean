/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.AdaptiveStopping

/-!
# Adaptive evidence for weak signals and receptor binding

Two binary sensors use the same test with no fixed monitoring deadline.

## i. Overview

At each history the experimenter specifies a trigger probability cap and
a stake before obtaining the next binary reading. The coil uses a bound on
the conditional second moment of additive voltage noise. The receptor uses
single-site equilibrium occupancy with partial relaxation toward equilibrium
and an imperfect binary readout. In both models the assumptions are conditional
on the observed past. A marginal calibration alone does not suffice.

## ii. Key results

- `GuessTrial.sensor_mean` gives the conditional gain of the adaptive score.
- `GuessTrial.Coil.ever_le` controls two-sided voltage alarms.
- `GuessTrial.Receptor.trigger_lt_iff` characterizes strict concentration sensitivity.
- `GuessTrial.Receptor.ever_le` controls alarms under a concentration ceiling.

## iii. Table of contents

- A. Binary readout
- B. Induction coil
- C. Receptor occupancy

## iv. References

The sensor laws are model assumptions. The monitoring theorem is derived in
`QuantumInfo.Measurements.AdaptiveStopping`.
-/

@[expose] public section

noncomputable section

namespace GuessTrial

/-! ## A. Binary readout -/

/-- The sensor either triggers or stays quiet. -/
def binaryLaw (p : Prob) : Law where
  hitMass := p
  missMass := 1 - (p : ℝ)
  valid := ⟨p.2.1, sub_nonneg.mpr p.2.2, by simp⟩

/-- Bet a predictable fraction against a predictable upper bound on trigger probability. -/
def sensorScore (cap stake : History → Prob) : Strategy where
  up h := 1 + (stake h : ℝ) * (1 - (cap h : ℝ))
  down h := 1 - (stake h : ℝ) * (cap h : ℝ)
  nonneg h := ⟨add_nonneg zero_le_one (mul_nonneg (stake h).2.1 (sub_nonneg.mpr (cap h).2.2)),
    sub_nonneg.mpr ((mul_le_of_le_one_right (stake h).2.1 (cap h).2.2).trans (stake h).2.2)⟩

/-- The exact conditional gain is the stake times the excess trigger probability. -/
lemma sensor_mean (cap stake : History → Prob) (h : History) (p : Prob) :
    (binaryLaw p).mean ((sensorScore cap stake).up h) ((sensorScore cap stake).down h) 1 =
      1 + (stake h : ℝ) * ((p : ℝ) - (cap h : ℝ)) := by
  simp only [Law.mean, binaryLaw, sensorScore]
  ring

lemma sensor_ever_le (p cap stake : History → Prob)
    (hc : ∀ h, (p h : ℝ) ≤ (cap h : ℝ)) {T : ℝ} (hT : 0 < T) :
    (sensorScore cap stake).ever (fun h ↦ binaryLaw (p h)) T ≤ 1 / T := by
  apply ever_le _ _ hT
  intro h
  rw [sensor_mean]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (stake h).2.1
    (sub_nonpos.mpr (hc h)))

/-! ## B. Induction coil -/

/-- One measurement window. Flux change is signed and per turn. The noise law
is conditional on past reports and can include a systematic offset. -/
structure Coil (ι : Type*) [Fintype ι] where
  turns : ℕ
  fluxChange : ℝ
  duration : ℝ
  duration_pos : 0 < duration
  noise : ι → ℝ
  mass : ProbDistribution ι

namespace Coil

variable {ι : Type*} [Fintype ι]

/-- Signed average electromotive force in the ideal induction model. -/
def emf (c : Coil ι) : ℝ := -(c.turns : ℝ) * c.fluxChange / c.duration

/-- Conditional probability of a two-sided voltage trigger. -/
def trigger (c : Coil ι) (threshold : ℝ) : Prob :=
  ⟨∑ i, if threshold ≤ |c.emf + c.noise i| then (c.mass i : ℝ) else 0, by
    constructor
    · refine Finset.sum_nonneg fun i _ ↦ ?_
      split
      · exact (c.mass i).2.1
      · exact le_rfl
    · rw [← c.mass.normalized]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split
      · exact le_rfl
      · exact (c.mass i).2.1⟩

/-- If signal voltage is bounded by `base`, triggering above `base + gap`
requires noise magnitude at least `gap`. No zero-mean assumption is used. -/
lemma trigger_le (c : Coil ι) (base gap : ℝ) (cap : Prob) (hg : 0 < gap)
    (hf : (c.turns : ℝ) * |c.fluxChange| ≤ base * c.duration)
    (hn : ∑ i, (c.mass i : ℝ) * c.noise i ^ 2 ≤ (cap : ℝ) * gap ^ 2) :
    (c.trigger (base + gap) : ℝ) ≤ (cap : ℝ) := by
  have he : |c.emf| ≤ base := by
    rw [emf, abs_div, abs_mul, abs_neg, abs_of_pos c.duration_pos, abs_of_nonneg
      (Nat.cast_nonneg c.turns), div_le_iff₀ c.duration_pos]
    exact hf
  apply le_of_mul_le_mul_right _ (pow_pos hg 2)
  apply le_trans _ hn
  change (∑ i, if base + gap ≤ |c.emf + c.noise i| then (c.mass i : ℝ) else 0) * gap ^ 2 ≤ _
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split
  · have h : gap ≤ |c.noise i| := by
      linarith only [‹base + gap ≤ |c.emf + c.noise i|›, abs_add_le c.emf (c.noise i), he]
    apply mul_le_mul_of_nonneg_left _ (c.mass i).2.1
    simpa only [sq_abs] using pow_le_pow_left₀ hg.le h 2
  · rw [zero_mul]
    exact mul_nonneg (c.mass i).2.1 (sq_nonneg _)

/-- Unlimited monitoring with history-dependent windows, voltage thresholds,
noise budgets and stakes. -/
lemma ever_le (c : History → Coil ι) (base gap : History → ℝ) (cap stake : History → Prob)
    (hg : ∀ h, 0 < gap h)
    (hf : ∀ h, ((c h).turns : ℝ) * |(c h).fluxChange| ≤ base h * (c h).duration)
    (hn : ∀ h, ∑ i, ((c h).mass i : ℝ) * (c h).noise i ^ 2 ≤ (cap h : ℝ) * gap h ^ 2)
    {T : ℝ} (hT : 0 < T) :
    (sensorScore cap stake).ever
      (fun h ↦ binaryLaw ((c h).trigger (base h + gap h))) T ≤ 1 / T :=
  sensor_ever_le (fun h ↦ (c h).trigger (base h + gap h)) cap stake
    (fun h ↦ (c h).trigger_le _ _ _ (hg h) (hf h) (hn h)) hT

end Coil

/-! ## C. Receptor occupancy -/

/-- A single binding site with a positive dissociation constant. A fraction
`memory` of the previous conditional occupancy persists. The remaining
fraction relaxes to equilibrium. The two trigger rates describe the readout. -/
structure Receptor where
  kd : ℝ
  kd_pos : 0 < kd
  memory : Prob
  previous : Prob
  unbound : Prob
  bound : Prob
  ordered : (unbound : ℝ) ≤ (bound : ℝ)

namespace Receptor

open NNReal

/-- Mixture of two trigger probabilities with weight `t` on the second. -/
def mix (t a b : Prob) : Prob :=
  ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), by
    have h := sub_nonneg.mpr t.2.2
    refine ⟨add_nonneg (mul_nonneg h a.2.1) (mul_nonneg t.2.1 b.2.1), ?_⟩
    linarith only [mul_le_of_le_one_right h a.2.2, mul_le_of_le_one_right t.2.1 b.2.2]⟩

/-- Equilibrium occupancy at free ligand concentration `c`. -/
def equilibrium (q : Receptor) (c : ℝ≥0) : Prob :=
  ⟨(c : ℝ) / (q.kd + c), by
    have h := add_pos_of_pos_of_nonneg q.kd_pos (show 0 ≤ (c : ℝ) from c.2)
    exact ⟨div_nonneg c.2 h.le, (div_le_one h).mpr (le_add_of_nonneg_left q.kd_pos.le)⟩⟩

/-- Conditional trigger probability after relaxation and imperfect readout. -/
def trigger (q : Receptor) (c : ℝ≥0) : Prob :=
  mix (mix q.memory (q.equilibrium c) q.previous) q.unbound q.bound

/-- The common previous occupancy cancels when comparing concentrations.
Memory and contrast determine the attenuation of the equilibrium response. -/
lemma trigger_sub (q : Receptor) (c C : ℝ≥0) :
    (q.trigger c : ℝ) - (q.trigger C : ℝ) =
      ((q.bound : ℝ) - (q.unbound : ℝ)) * (1 - (q.memory : ℝ)) *
        ((q.equilibrium c : ℝ) - (q.equilibrium C : ℝ)) := by
  simp only [trigger, mix]
  ring

lemma trigger_mono (q : Receptor) {c C : ℝ≥0} (hc : c ≤ C) :
    (q.trigger c : ℝ) ≤ (q.trigger C : ℝ) := by
  rw [← sub_nonneg, trigger_sub]
  apply mul_nonneg (mul_nonneg (sub_nonneg.mpr q.ordered) (sub_nonneg.mpr q.memory.2.2))
  apply sub_nonneg.mpr
  exact (div_le_div_iff₀ (add_pos_of_pos_of_nonneg q.kd_pos (show 0 ≤ (c : ℝ) from c.2))
    (add_pos_of_pos_of_nonneg q.kd_pos (show 0 ≤ (C : ℝ) from C.2))).mpr
    (by
      rw [mul_add, mul_add, mul_comm (c : ℝ) (C : ℝ)]
      exact add_le_add (mul_le_mul_of_nonneg_right (show (c : ℝ) ≤ C from hc) q.kd_pos.le) le_rfl)

/-- An increase is detectable in the mean precisely when the readout has
positive contrast and the receptor is not completely frozen. -/
lemma trigger_lt_iff (q : Receptor) {c C : ℝ≥0} (hc : c < C) :
    (q.trigger c : ℝ) < (q.trigger C : ℝ) ↔
      (q.unbound : ℝ) < (q.bound : ℝ) ∧ (q.memory : ℝ) < 1 := by
  rw [← sub_pos, trigger_sub]
  have he : (q.equilibrium c : ℝ) < (q.equilibrium C : ℝ) := by
    apply (div_lt_div_iff₀ (add_pos_of_pos_of_nonneg q.kd_pos (show 0 ≤ (c : ℝ) from c.2))
      (add_pos_of_pos_of_nonneg q.kd_pos (show 0 ≤ (C : ℝ) from C.2))).mpr
    rw [mul_add, mul_add, mul_comm (c : ℝ) (C : ℝ)]
    exact add_lt_add_left (mul_lt_mul_of_pos_right (show (c : ℝ) < C from hc) q.kd_pos) _
  constructor
  · intro h
    constructor
    · by_contra! hn
      rw [le_antisymm hn q.ordered, sub_self, zero_mul, zero_mul] at h
      exact lt_irrefl _ h
    · by_contra! hn
      rw [le_antisymm hn q.memory.2.2, sub_self, mul_zero, zero_mul] at h
      exact lt_irrefl _ h
  · rintro ⟨ha, hb⟩
    exact mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)) (sub_pos.mpr he)

/-- No upper limit on the number of readings is required. The cap accounts
for residual occupancy as well as false and true positive rates. -/
lemma ever_le (q : History → Receptor) (c C : History → ℝ≥0) (stake : History → Prob)
    (hc : ∀ h, c h ≤ C h) {T : ℝ} (hT : 0 < T) :
    (sensorScore (fun h ↦ (q h).trigger (C h)) stake).ever
      (fun h ↦ binaryLaw ((q h).trigger (c h))) T ≤ 1 / T :=
  sensor_ever_le (fun h ↦ (q h).trigger (c h)) (fun h ↦ (q h).trigger (C h)) stake
    (fun h ↦ (q h).trigger_mono (hc h)) hT

end Receptor

end GuessTrial

end
