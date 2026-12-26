/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SequentialGuessing

/-!
# Adaptive evidence at unbounded stopping times

A conditional mean bound controls the score at the first stop without a deadline.

## i. Overview

Every stopping rule is a Boolean decision on the observed prefix. It can
continue indefinitely. A nonnegative payment is made only on finite stops.
Its expected value is the increasing limit of the finite tree calculations.
No independence or finite mean stopping time is assumed.

The two multipliers are picked from past outcomes, before the next trial.
A discarded trial preserves the score but may change future decisions.

## ii. Key results

- `GuessTrial.stopped_limit` proves convergence and a bound for stopped payments.
- `GuessTrial.stopped_wealth_le` bounds the expected score at any first stop.
- `GuessTrial.ever_le` controls unbounded monitoring.
- `GuessTrial.quantum_calibrated` uses history-dependent trace-distance bounds.

## iii. Table of contents

- A. First stopping times
- B. Adaptive evidence
- C. Quantum trials

## iv. References

The proof extends the finite recursion in `QuantumInfo.Measurements.SequentialGuessing`.
-/

@[expose] public section

noncomputable section

namespace GuessTrial

open Outcome

/-- Outcomes are stored most recent first. -/
abbrev History := List Outcome

/-- Conditional probabilities after one observed history. -/
structure Law where
  hitMass : ℝ
  missMass : ℝ
  valid : 0 ≤ hitMass ∧ 0 ≤ missMass ∧ 0 ≤ 1 - hitMass - missMass

/-! ## A. First stopping times -/

/-- One-step conditional expectation, including discarded observations. -/
def Law.mean (q : Law) (x y z : ℝ) : ℝ :=
  q.hitMass * x + q.missMass * y + (1 - q.hitMass - q.missMass) * z

lemma Law.mono (q : Law) {x y z x' y' z' : ℝ} (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') :
    q.mean x y z ≤ q.mean x' y' z' :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx q.valid.1)
    (mul_le_mul_of_nonneg_left hy q.valid.2.1)) (mul_le_mul_of_nonneg_left hz q.valid.2.2)

variable (law : History → Law) (stop : History → Bool) (pay : History → ℝ)

/-- Expected payment at the first stop within the remaining horizon. A path
that does not stop in time pays zero. Only the observed prefix is available. -/
def payBy : ℕ → History → ℝ
  | 0, h => if stop h then pay h else 0
  | n + 1, h => if stop h then pay h else
      (law h).mean (payBy n (hit :: h)) (payBy n (miss :: h)) (payBy n (discard :: h))

/-- Expected payment at a possibly unbounded first stopping time, with zero
on nontermination. Used with nonnegative payments and a finite upper bound. -/
def stopped : ℝ := ⨆ n, payBy law stop pay n []

lemma payBy_nonneg (hp : ∀ h, 0 ≤ pay h) (n : ℕ) (h : History) :
    0 ≤ payBy law stop pay n h := by
  induction n generalizing h with
  | zero =>
    rw [payBy]
    split
    · exact hp h
    · exact le_rfl
  | succ n ih =>
    rw [payBy]
    split
    · exact hp h
    · simpa only [Law.mean, mul_zero, add_zero] using
        (law h).mono (ih (hit :: h)) (ih (miss :: h)) (ih (discard :: h))

lemma payBy_mono (hp : ∀ h, 0 ≤ pay h) (h : History) :
    Monotone (fun n ↦ payBy law stop pay n h) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing h with
  | zero =>
    by_cases hs : stop h = true
    · simp [payBy, hs]
    · rw [payBy, ite_eq_right hs]
      exact payBy_nonneg law stop pay hp 1 h
  | succ n ih =>
    simp only [payBy]
    split
    · exact le_rfl
    · exact (law h).mono (ih _) (ih _) (ih _)

/-! ## B. Adaptive evidence -/

/-- Predictable hit and miss multipliers. A discard leaves the score unchanged. -/
structure Strategy where
  up : History → ℝ
  down : History → ℝ
  nonneg : ∀ h, 0 ≤ up h ∧ 0 ≤ down h

/-- The multiplier is chosen before seeing the next observation. -/
def Strategy.wealth (s : Strategy) : History → ℝ
  | [] => 1
  | hit :: h => s.up h * s.wealth h
  | miss :: h => s.down h * s.wealth h
  | Outcome.discard :: h => s.wealth h

lemma Strategy.wealth_nonneg (s : Strategy) (h : History) : 0 ≤ s.wealth h := by
  induction h with
  | nil => exact zero_le_one
  | cons x h ih =>
    cases x with
    | hit => exact mul_nonneg (s.nonneg h).1 ih
    | miss => exact mul_nonneg (s.nonneg h).2 ih
    | discard => exact ih

/-- The conditional mean multiplier never exceeds one. -/
def Calibrated (s : Strategy) : Prop :=
  ∀ h, (law h).mean (s.up h) (s.down h) 1 ≤ 1

variable {law} (s : Strategy)

lemma payBy_le (hc : Calibrated law s) {T : ℝ}
    (hpay : ∀ h, stop h = true → pay h * T ≤ s.wealth h) (n : ℕ) (h : History) :
    payBy law stop pay n h * T ≤ s.wealth h := by
  induction n generalizing h with
  | zero =>
    rw [payBy]
    split
    · exact hpay h ‹_›
    · rw [zero_mul]
      exact s.wealth_nonneg h
  | succ n ih =>
    rw [payBy]
    split
    · exact hpay h ‹_›
    have scale (x y z : ℝ) :
        (law h).mean x y z * T = (law h).mean (x * T) (y * T) (z * T) := by
      simp only [Law.mean, add_mul, mul_assoc]
    rw [scale]
    apply le_trans ((law h).mono (ih _) (ih _) (ih _))
    refine le_trans ?_ (mul_le_of_le_one_left (s.wealth_nonneg h) (hc h))
    simp only [Strategy.wealth, Law.mean, mul_one, add_mul, mul_assoc, le_refl]

/-- The stopped expectation is the actual increasing limit of bounded-horizon
expectations. No bound on the time to stop or its expectation is required. -/
lemma stopped_limit (hc : Calibrated law s) {T : ℝ} (hT : 0 < T)
    (hp : ∀ h, 0 ≤ pay h) (hpay : ∀ h, stop h = true → pay h * T ≤ s.wealth h) :
    Filter.Tendsto (fun n ↦ payBy law stop pay n []) Filter.atTop
      (nhds (stopped law stop pay)) ∧ stopped law stop pay ≤ 1 / T := by
  have bound (n : ℕ) : payBy law stop pay n [] ≤ 1 / T :=
    (le_div_iff₀ hT).mpr (payBy_le stop pay s hc hpay n [])
  exact ⟨tendsto_atTop_ciSup (payBy_mono law stop pay hp [])
    ⟨1 / T, by
      rintro _ ⟨n, rfl⟩
      exact bound n⟩, ciSup_le bound⟩

/-- Optional stopping for nonnegative adaptive evidence. -/
lemma stopped_wealth_le (hc : Calibrated law s) :
    stopped law stop s.wealth ≤ 1 := by
  simpa using (stopped_limit stop s.wealth s hc zero_lt_one s.wealth_nonneg
    (fun h _ ↦ by simp)).2

/-- Probability of a threshold crossing at any finite time, with no deadline. -/
def Strategy.ever (s : Strategy) (law : History → Law) (T : ℝ) : ℝ :=
  stopped law (fun h ↦ decide (T ≤ s.wealth h)) (fun _ ↦ 1)

/-- The probability that adaptive evidence ever reaches a fixed threshold
is at most its reciprocal. -/
lemma ever_le (hc : Calibrated law s) {T : ℝ} (hT : 0 < T) :
    s.ever law T ≤ 1 / T := by
  exact (stopped_limit (fun h ↦ decide (T ≤ s.wealth h)) (fun _ ↦ 1) s hc hT
    (fun _ ↦ zero_le_one) (fun h hh ↦ by simpa using hh)).2

/-! ## C. Quantum trials -/

variable {X d : Type*} [Fintype X] [DecidableEq X] [Fintype d] [DecidableEq d]

/-- Use the actual three outcome probabilities of a selectively reported trial. -/
def reportLaw (q : GuessTrial X d) : Law := ⟨q.hits, q.misses, q.valid⟩

/-- Both the model budgets and multipliers may change after each observation. -/
lemma quantum_calibrated (trial : History → GuessTrial X d) (b r : History → ℝ)
    (model : ∀ h, (trial h).Within (b h) (r h)) (hr : ∀ h, 0 ≤ r h)
    (hu : ∀ h, 1 ≤ s.up h) (hv : ∀ h, s.down h ≤ 1)
    (hc : ∀ h, (s.up h - 1) * b h ≤ (1 - s.down h) * ((1 - b h) * r h)) :
    Calibrated (fun h ↦ (trial h).reportLaw) s := by
  intro h
  simpa only [Law.mean, reportLaw, mul_one] using
    (trial h).mean_le_one (model h) (hr h) (hu h) (hv h) (hc h)

/-- Fixed multipliers reproduce the original finite-horizon crossing recursion. -/
lemma payBy_eq_crossing (trial : History → GuessTrial X d) (u v T : ℝ)
    (n : ℕ) (h : History) :
    payBy (fun t ↦ (trial t).reportLaw) (fun t ↦ decide (T ≤ score u v t))
      (fun _ ↦ 1) n h = crossing trial u v T n h := by
  induction n generalizing h with
  | zero => simp [payBy, crossing]
  | succ n ih =>
    rw [payBy, crossing, ih, ih, ih]
    simp only [decide_eq_true_eq, Law.mean, reportLaw]

end GuessTrial

end
