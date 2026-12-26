/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.LossRigidity
public import QuantumInfo.Measurements.PairInstrument

/-!
# Optimal information from an axial radical pair

A strict survival bound and an exact one-bit measurement with recombination.

## i. Overview

Starting fully live, the first exposure loses half the population. This
excludes saturation of the survival-only bound for every adaptive probe
with finite mean duration. For an independent fair stopping clock we can
compute the cumulative loss, optimal measurement and exact gap. The
example uses an idealized spin register and dimensionless parameters.

## ii. Key results

- `pair_strict` rules out survival-envelope equality for all probes.
- `clock_loss` computes cumulative loss under geometric stopping.
- `clock_readout` identifies a measurement attaining the Holevo quantity.
- `clock_gap` proves the one-bit identity and the exact strict gap.

## iii. Table of contents

- A. No full saturation for any adaptive probe
- B. Limits for the geometric protocol
- C. Exact measurement and strict gap

## iv. References

The bound and attainment question come from the `AccessibleStopped` and
`PositiveHolevo` modules. The dynamics use `AxialPair` and `PairInstrument`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open BinaryChannel BinaryChannel.Feedback Real Filter
open scoped Topology

/-! ## A. No full saturation for any adaptive probe -/

/-- The first exposure removes half the incoming live mass independently
of the state, including arbitrary initial coherences. -/
lemma initial_loss (s : Bank PairBasis PairBasis) (w : PairBasis → ℝ) :
    intervalLoss chemistry s w = liveMass s.2 w / 2 := by
  have he (i : PairBasis) :
      (alive (priorSpin chemistry s i) : ℝ) = (alive (s.2 i) : ℝ) / 2 :=
    half_trace _
  rw [intervalLoss, liveMass, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [he]
  ring

/-- No adaptive measurement of this network attains the survival
envelope once a half-life interval has elapsed. -/
lemma pair_strict (a b : Prob) (stop : List Bool → Bool) (probe : List Bool → Probe PairBasis)
    (s : Bank PairBasis PairBasis) (w : PairBasis → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hx : ∀ i, (alive (s.2 i) : ℝ) = 1) (hs : stop s.1 = false)
    (hf : IntegrableLength (retained a b stop probe chemistry) s w) :
    let P := retained a b stop probe chemistry
    let q := value P (fun t ↦ liveMass t.2) s w
    accessible P Prod.snd s w ≤ joint P Prod.snd s w ∧
      joint P Prod.snd s w < meanLength P s w * capacity a b +
        binEntropy q + q * log 8 := by
  have hp : 0 < intervalLoss chemistry s w := by
    simp only [initial_loss, liveMass, hx, mul_one, hn]
    norm_num
  have he := strict_first a b stop probe chemistry s w hw hn
    (fun i _ ↦ by rw [hx]; exact zero_lt_one) hf (by change stop s.1 ≠ true; simp [hs]) hp
  dsimp only at he
  rw [pair_card] at he
  push_cast at he
  exact ⟨accessible_le _ _ _ _ hw, he⟩

/-! ## B. Limits for the geometric protocol -/

/-- Start with one equally likely label per spin configuration, all live. -/
def loaded : Bank PairBasis PairBasis := tray [] 1

lemma uniform_nonneg (i : PairBasis) : 0 ≤ uniformPair 1 i := by
  norm_num [uniformPair]

lemma clock_duration :
    IntegrableLength clockedPair loaded (uniformPair 1) ∧
      NoDeadline clockedPair loaded (uniformPair 1) ∧
      meanLength clockedPair loaded (uniformPair 1) = 2 ∧
      totalInfo clockedPair loaded (uniformPair 1) = 0 := by
  have hp : 0 < (Receptor.mix coin coin coin : ℝ) := by rw [mix_same]; norm_num [coin]
  have hq : (Receptor.mix coin coin coin : ℝ) < 1 := by rw [mix_same]; norm_num [coin]
  have h := extended_limits coin coin coin (.stop : Feedback.Tree PairBasis)
    (k := 0) rfl (uniformPair 1) uniform_nonneg (uniform_total 1) hp hq
  have he (n : ℕ) : cut clockedPair n loaded =
      cut (extended coin coin coin) n (some (Feedback.Tree.stop : Feedback.Tree PairBasis)) :=
    clock_cut n [] 1 rfl
  simp only [IntegrableLength, NoDeadline, meanLength, totalInfo, he]
  have h2 : (↑(0 : ℕ) : ℝ) + 1 / (1 - (Receptor.mix coin coin coin : ℝ)) = 2 := by
    rw [mix_same]
    norm_num [coin]
  simpa only [IntegrableLength, NoDeadline, meanLength, totalInfo, h2, detect,
    information, Feedback.residual, sub_self] using h

/-- A terminal reward proportional to surviving mass retains a third
of its initial value. -/
lemma clock_value (r : Bank PairBasis PairBasis → (PairBasis → ℝ) → ℝ) (K : ℝ)
    (hr : ∀ h q c, 0 ≤ c → r (tray h q) (uniformPair c) = c * (q : ℝ) * K)
    {C : ℝ} (hb : Bounded r C) :
    value clockedPair r loaded (uniformPair 1) = 1 / 3 * K := by
  apply tendsto_nhds_unique (value_limit clockedPair r hb _ _ uniform_nonneg)
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
  simp only [loaded, clock_paid r K hr _ [] rfl 1 1 zero_le_one, Set.Icc.coe_one, one_mul]
  simpa only [sub_zero] using (((h.const_sub 1).div_const 3).mul_const K)

lemma clock_live :
    value clockedPair (fun t ↦ liveMass t.2) loaded (uniformPair 1) = 1 / 3 := by
  have h := clock_value (fun t ↦ liveMass t.2) 1
    (fun _ q c _ ↦ by rw [mul_one]; exact uniform_live c q) (live_bound Prod.snd)
  rwa [mul_one] at h

lemma clock_loss :
    Tendsto (fun n ↦ absorbed coin coin haltPair (fun _ ↦ idleProbe) chemistry n loaded
      (uniformPair 1)) atTop (𝓝 (2 / 3 : ℝ)) := by
  have h := absorbed_limit coin coin haltPair (fun _ ↦ idleProbe) chemistry loaded
    (uniformPair 1) uniform_nonneg clock_duration.1
  have he : liveMass loaded.2 (uniformPair 1) = 1 := by
    change liveMass (modes (fun _ ↦ (1 : Prob))) (uniformPair 1) = 1
    simpa only [Set.Icc.coe_one, mul_one] using uniform_live 1 1
  change Tendsto (fun n ↦ absorbed coin coin haltPair (fun _ ↦ idleProbe) chemistry n loaded
    (uniformPair 1)) atTop (𝓝 (liveMass loaded.2 (uniformPair 1) -
      value clockedPair (fun t ↦ liveMass t.2) loaded (uniformPair 1))) at h
  rw [he, clock_live, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h
  exact h

/-! ## C. Exact measurement and strict gap -/

/-- The coordinate measurement is optimal on all reachable terminal
states. The transcript contributes zero information. -/
lemma clock_readout :
    let I := 1 / 3 * log 8
    let X := fun s : Bank PairBasis PairBasis ↦ s.2
    readout clockedPair X (fun _ ↦ basis (PairBasis ⊕ Unit)) loaded (uniformPair 1) = I ∧
      accessible clockedPair X loaded (uniformPair 1) = I ∧
      joint clockedPair X loaded (uniformPair 1) = I := by
  let X := fun s : Bank PairBasis PairBasis ↦ s.2
  let Λ := fun _ : Bank PairBasis PairBasis ↦ basis (PairBasis ⊕ Unit)
  have hc := clock_value (fun t ↦ chi (X t)) (log 8)
    (fun _ q c h ↦ uniform_chi c h q) (memory_bound X)
  have hb : Bounded (fun t ↦ measured (Λ t) (X t)) (log 2 + log (Fintype.card PairBasis)) :=
    ⟨(memory_bound X).1, fun t v hv ↦ ⟨(measured_bounds _ _ v hv).1,
      (measured_bounds _ _ v hv).2.trans ((memory_bound X).2 t v hv).2⟩⟩
  have hm := clock_value (fun t ↦ measured (Λ t) (X t)) (log 8) (by
    intro h q c hp
    change measured (basis _) (modes (fun _ ↦ q)) (uniformPair c) = _
    rw [measured_diag _ (fun _ ↦ Matrix.isDiag_diagonal _)]
    exact uniform_chi c hp q) hb
  have hr : readout clockedPair X Λ loaded (uniformPair 1) = 1 / 3 * log 8 := by
    rw [readout, clock_duration.2.2.2, zero_add, hm]
  have hj : joint clockedPair X loaded (uniformPair 1) = 1 / 3 * log 8 := by
    rw [joint, clock_duration.2.2.2, zero_add, hc]
  exact ⟨hr, ((accessible_le _ X _ _ uniform_nonneg).trans hj.le).antisymm
    (hr.symm.trans_le (readout_le_accessible _ X Λ _ _ uniform_nonneg)), hj⟩

lemma clock_flag :
    value clockedPair (fun t ↦ flag t.2) loaded (uniformPair 1) = 0 := by
  have h := clock_value (fun t ↦ flag t.2) 0 (by
    intro h q c _
    simp [tray, flag, modes_alive, constant_step]) (flag_bound Prod.snd)
  rwa [mul_zero] at h

/-- The actual flag bound is attained, while the survival-only envelope
overestimates the optimal information by the strictly positive entropy
of a Bernoulli variable with parameter one third. -/
lemma clock_gap :
    let I := accessible clockedPair Prod.snd loaded (uniformPair 1)
    let t := meanLength clockedPair loaded (uniformPair 1)
    let q := value clockedPair (fun s ↦ liveMass s.2) loaded (uniformPair 1)
    let f := value clockedPair (fun s ↦ flag s.2) loaded (uniformPair 1)
    I = log 2 ∧ I = t * capacity coin coin + f + q * log 8 ∧
      t * capacity coin coin + binEntropy q + q * log 8 - I = binEntropy (1 / 3) ∧
      0 < binEntropy q := by
  dsimp only
  rw [clock_readout.2.1, clock_flag, clock_live, (capacity_zero_iff coin coin).mpr rfl]
  refine ⟨?_, by ring, by ring, binEntropy_pos (by norm_num) (by norm_num)⟩
  have h : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, log_pow]
    norm_num
  rw [h]
  ring

end GuessTrial.OpenSpin.Holevo

end
