/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.AxialPair
public import QuantumInfo.Measurements.RecombinationHolevo

/-!
# Interrogating an axial pair at successive half-lives

An exact retained-state protocol with independent termination reports.

## i. Overview

Every exposure uses the same anisotropic Hamiltonian, dephasing jump and
recombination operator. A fair coin decides whether to continue. The raw
probe acts as the identity. The report supplies a stopping clock with no
message information. All information is read from the terminal memory.

## ii. Key results

- `half_mode` derives the surviving coordinate states from the propagator.
- `clock_update` identifies the exact Bayesian update after either report.
- `clock_paid` computes terminal rewards at every finite deadline.

## iii. Table of contents

- A. Repeated half-life intervals
- B. A fair stopping clock
- C. Exact terminal weights

## iv. References

The open evolution in `QuantumInfo.Measurements.AxialPair` and the
conditional state update in `QuantumInfo.Measurements.RetainedSpinMemory`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open BinaryChannel BinaryChannel.Feedback Matrix Real
open scoped ComplexOrder

/-! ## A. Repeated half-life intervals -/

/-- Evolve for one half-life between interrogations. -/
def halfLife : IntervalData PairBasis Unit Unit :=
  ⟨pairEnergy, pair_adjoint, pairJump, pairProduct, log 2, log_nonneg (by norm_num)⟩

/-- The same chemical dynamics on every branch and for every input. -/
def chemistry (_ : List Bool) (_ : PairBasis) := halfLife

/-- Halve a survival probability without conditioning on survival. -/
def decay (q : Prob) : Prob :=
  ⟨(q : ℝ) / 2, div_nonneg q.2.1 (by norm_num), by linarith [q.2.2]⟩

lemma half_trace (x : Memory PairBasis) :
    (alive (advance halfLife.hermitian halfLife.jumps halfLife.products halfLife.nonneg x) : ℝ) =
      (alive x : ℝ) / 2 := by
  change (trace (pairFlow x.live (log 2))).re = (trace x.live).re / 2
  rw [pair_survival, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
  ring

lemma memory_ext {x y : Memory PairBasis} (h : x.live = y.live) : x = y := by
  cases x
  cases y
  rw [Memory.mk.injEq]
  exact h

/-- Each coordinate state stays in its mode, with precisely half the live trace. -/
lemma half_mode (q : Prob) (i : PairBasis) :
    advance halfLife.hermitian halfLife.jumps halfLife.products halfLife.nonneg
      (modes (fun _ ↦ q) i) = modes (fun _ ↦ decay q) i := by
  apply memory_ext
  apply Matrix.ext
  intro u v
  change pairFlow (modes (fun _ ↦ q) i).live (log 2) u v =
    (modes (fun _ ↦ decay q) i).live u v
  by_cases h : u = v
  · subst v
    rw [pair_population, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
    by_cases h : u = i <;> simp [modes, decay, h]
    ring
  · rw [pair_entry]
    simp [modes, h]

/-! ## B. A fair stopping clock -/

/-- A fair report independent of the raw signal. -/
def coin : Prob := ⟨1 / 2, by constructor <;> norm_num⟩

/-- A nondisturbing interrogation, with only the negative raw branch. -/
def idleProbe : Probe PairBasis := ⟨0, 1, by simp⟩

/-- Stop on the first negative report. The newest report is at the front. -/
def haltPair : List Bool → Bool
  | false :: _ => true
  | _ => false

/-- The protocol uses the actual retained quantum update on both outcomes. -/
def clockedPair := retained coin coin haltPair (fun _ ↦ idleProbe) chemistry

/-- State of the bank after a given history when every label has survival q. -/
def tray (h : List Bool) (q : Prob) : Bank PairBasis PairBasis :=
  (h, modes (fun _ ↦ q))

lemma coin_likelihood (y : Bool) : likelihood coin y = coin := by
  cases y
  · apply Subtype.ext
    norm_num [likelihood, coin]
  · rfl

lemma idle_condition (x : Memory PairBasis) :
    condition idleProbe x coin coin = x := by
  have he : weighted idleProbe x coin coin = (coin : ℝ) • x.live := by
    change (coin : ℝ) • ((1 : Op PairBasis) * x.live * (1 : Op PairBasis)ᴴ) +
      (coin : ℝ) • ((0 : Op PairBasis) * x.live * (0 : Op PairBasis)ᴴ) = _
    simp
  have hp : (coin : ℝ) ≠ 0 := by norm_num [coin]
  have hm : (condition idleProbe x coin coin).live = x.live := by
    change (Receptor.mix (raw idleProbe x) coin coin : ℝ)⁻¹ • weighted idleProbe x coin coin = _
    rw [mix_same, he, inv_smul_smul₀ hp]
  exact memory_ext hm

lemma clock_channel (h : List Bool) (q : Prob) :
    clockedPair.channel (tray h q) = fun _ ↦ coin := by
  funext i
  exact mix_same _ _

lemma clock_update (h : List Bool) (q : Prob) (y : Bool) :
    clockedPair.next (tray h q) y = tray (y :: h) (decay q) := by
  apply Prod.ext
  · rfl
  funext i
  change condition idleProbe (advance halfLife.hermitian halfLife.jumps halfLife.products
    halfLife.nonneg (modes (fun _ ↦ q) i)) (likelihood coin y) (likelihood coin y) = _
  rw [coin_likelihood, idle_condition, half_mode]
  rfl

lemma clock_cut (n : ℕ) (h : List Bool) (q : Prob) (hh : haltPair h = false) :
    cut clockedPair n (tray h q) =
      cut (extended coin coin coin) n (some (Feedback.Tree.stop : Feedback.Tree PairBasis)) := by
  induction n generalizing h q with
  | zero => rfl
  | succ n ih =>
    have hd : clockedPair.done (tray h q) = false := hh
    have hf : cut clockedPair n (tray (false :: h) (decay q)) = .stop := by
      cases n <;> rfl
    rw [cut, hd, clock_channel, clock_update, clock_update, hf, ih _ _ rfl]
    change Feedback.Tree.ask (fun _ ↦ coin)
      (cut (extended coin coin coin) n (some (Feedback.Tree.stop : Feedback.Tree PairBasis)))
      .stop = Feedback.Tree.ask (fun _ ↦ Receptor.mix coin coin coin)
        (cut (extended coin coin coin) n (some .stop)) (cut (extended coin coin coin) n none)
    rw [finished, mix_same]

/-! ## C. Exact terminal weights -/

/-- Uniform message masses with total incoming weight c. -/
def uniformPair (c : ℝ) (_ : PairBasis) := c / 8

lemma uniform_total (c : ℝ) : ∑ i, uniformPair c i = c := by
  simp [uniformPair]
  ring

lemma uniform_live (c : ℝ) (q : Prob) :
    liveMass (modes (fun _ : PairBasis ↦ q)) (uniformPair c) = c * (q : ℝ) := by
  simp only [liveMass, modes_alive, ← Finset.sum_mul, uniform_total]

lemma uniform_chi (c : ℝ) (hc : 0 ≤ c) (q : Prob) :
    chi (modes (fun _ : PairBasis ↦ q)) (uniformPair c) = c * (q : ℝ) * log 8 := by
  have hw (i : PairBasis) : 0 ≤ uniformPair c i := div_nonneg hc (by norm_num)
  rw [balanced _ _ hw, uniform_live, pair_card]
  · simp [flag, modes_alive, constant_step]
  · intro i
    rw [uniform_live, pair_card, uniformPair]
    push_cast
    ring

/-- The stopping clock and the survivor weight each supply one factor of
one half per round. Their product gives the geometric tail with ratio one quarter. -/
lemma clock_paid (r : Bank PairBasis PairBasis → (PairBasis → ℝ) → ℝ) (K : ℝ)
    (hr : ∀ h q c, 0 ≤ c → r (tray h q) (uniformPair c) = c * (q : ℝ) * K)
    (n : ℕ) (h : List Bool) (hh : haltPair h = false) (q : Prob) (c : ℝ) (hc : 0 ≤ c) :
    paid clockedPair r n (tray h q) (uniformPair c) =
      c * (q : ℝ) * ((1 - (1 / 4 : ℝ) ^ n) / 3) * K := by
  induction n generalizing h q c with
  | zero =>
    have hd : clockedPair.done (tray h q) = false := hh
    simp [paid, hd]
  | succ n ih =>
    have hd : clockedPair.done (tray h q) = false := hh
    have hy : hit (uniformPair c) (fun _ ↦ coin) = uniformPair (c / 2) := by
      funext i
      simp only [hit, uniformPair, coin]
      ring
    have hn : miss (uniformPair c) (fun _ ↦ coin) = uniformPair (c / 2) := by
      funext i
      simp only [miss, uniformPair, coin]
      ring
    have he : paid clockedPair r n (tray (false :: h) (decay q)) (uniformPair (c / 2)) =
        r (tray (false :: h) (decay q)) (uniformPair (c / 2)) := by cases n <;> rfl
    have hp := div_nonneg hc (by norm_num : (0 : ℝ) ≤ 2)
    rw [paid, ite_eq_right (by simp [hd]), clock_channel, clock_update, clock_update,
      hy, hn, he, hr _ _ _ hp, ih (true :: h) rfl _ _ hp, pow_succ]
    simp only [decay]
    ring

end GuessTrial.OpenSpin.Holevo

end
