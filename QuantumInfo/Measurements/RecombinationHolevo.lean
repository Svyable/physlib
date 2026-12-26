/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.StoppedHolevo

/-!
# Holevo information and cumulative spin loss

Reaction losses on the open intervals determine the live mass at stopping.

## i. Overview

At each interval the conditional live matrix evolves by the open spin
flow. Its trace decreases by the probability of recombination. Averaging
over the following noisy measurement restores the trace immediately before
that measurement. This allows the interval losses to telescope without
any independence hypothesis.

At a deadline the unaccounted live mass is between zero and the
probability of still running. Finite expected length makes this gap
vanish. The information budget charges for the flag separately.

## ii. Key results

- `report_balance` includes impossible measurement branches.
- `accounting` bounds the missing live mass at any finite deadline.
- `absorbed_limit` gives the infinite-horizon mass identity.
- `reaction_bound` charges quantum memory after cumulative loss.

## iii. Table of contents

- A. Survival through a noisy measurement
- B. Cumulative reaction loss
- C. Information with physical loss

## iv. References

This applies `QuantumInfo.Measurements.StoppedHolevo` to the open
measurement model of `QuantumInfo.Measurements.RetainedSpinMemory`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open Matrix BinaryChannel BinaryChannel.Feedback Filter Real
open scoped ComplexOrder Topology

/-! ## A. Survival through a noisy measurement -/

variable {D M J R : Type*} [Fintype D] [DecidableEq D] [Fintype M] [Fintype J] [Fintype R]

/-- Averaging the two posteriors restores the incoming live probability.
The result also holds when one of the noisy reports is impossible. -/
lemma report_balance (A : Probe D) (x : Memory D) (a b : Prob) :
    let p := (Receptor.mix (raw A x) a b : ℝ)
    p * (alive (condition A x (likelihood a true) (likelihood b true)) : ℝ) +
    (1 - p) * (alive (condition A x (likelihood a false) (likelihood b false)) : ℝ) =
      (alive x : ℝ) := by
  have he := congrArg (fun X : Op D ↦ (trace X).re) (forget_report A x a b)
  simp only [Fintype.sum_bool, trace_add, Complex.add_re, trace_smul, Complex.real_smul,
    Complex.re_ofReal_mul] at he
  exact he.trans ((add_comm _ _).trans (split_live A x))

/-- Common history together with one conditional memory per message. -/
abbrev Bank (D M : Type*) [Fintype D] := List Bool × (M → Memory D)

variable (a b : Prob) (stop : List Bool → Bool) (probe : List Bool → Probe D)
  (model : List Bool → M → IntervalData D J R)

/-- Unnormalized surviving state immediately before the next raw reading. -/
def priorSpin (s : Bank D M) (i : M) : Memory D :=
  let d := model s.1 i
  advance d.hermitian d.jumps d.products d.nonneg (s.2 i)

/-- Joint mass lost to the product channels across one open interval. -/
def intervalLoss (s : Bank D M) (w : M → ℝ) : ℝ :=
  ∑ i, w i * ((alive (s.2 i) : ℝ) - alive (priorSpin model s i))

lemma interval_nonneg (s : Bank D M) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ intervalLoss model s w := by
  apply Finset.sum_nonneg
  intro i _
  let d := model s.1 i
  exact mul_nonneg (hw i) (sub_nonneg.mpr
    (budget d.hermitian d.jumps d.products (s.2 i).positive d.nonneg).2)

lemma interval_balance (s : Bank D M) (w : M → ℝ) :
    let P := retained a b stop probe model
    liveMass (P.next s true).2 (hit w (P.channel s)) +
      liveMass (P.next s false).2 (miss w (P.channel s)) +
      intervalLoss model s w = liveMass s.2 w := by
  dsimp only
  unfold intervalLoss liveMass hit miss
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, mul_assoc, ← mul_add]
  have h := congrArg (fun z : ℝ ↦ w i * z + w i *
    ((alive (s.2 i) : ℝ) - alive (priorSpin model s i)))
    (report_balance (probe s.1) (priorSpin model s i) a b)
  exact h.trans (by ring)

/-! ## B. Cumulative reaction loss -/

/-- Sum of actual reaction losses in intervals started before the deadline. -/
def absorbed : ℕ → Bank D M → (M → ℝ) → ℝ
  | 0, _, _ => 0
  | n + 1, s, w =>
    let P := retained a b stop probe model
    if P.done s then 0 else intervalLoss model s w +
      (absorbed n (P.next s true) (hit w (P.channel s)) +
        absorbed n (P.next s false) (miss w (P.channel s)))

/-- The difference between initial survival and the sum of accumulated
loss and stopped live mass lies between zero and the unfinished mass. -/
lemma accounting (n : ℕ) (s : Bank D M) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    let P := retained a b stop probe model
    let gap := liveMass s.2 w - absorbed a b stop probe model n s w -
      paid P (fun t ↦ liveMass t.2) n s w
    0 ≤ gap ∧ gap ≤ mass s w - paid P mass n s w := by
  let P := retained a b stop probe model
  induction n generalizing s w with
  | zero =>
    simp only [absorbed, paid, sub_zero]
    split
    · simp
    · simp only [sub_zero]
      exact ⟨(live_bound (fun t : Bank D M ↦ t.2)).2 s w hw |>.1, live_le _ _ hw⟩
  | succ n ih =>
    simp only [absorbed, paid]
    split
    · simp
    · have hy := ih (P.next s true) _ (hit_nonneg hw (P.channel s))
      have hn := ih (P.next s false) _ (miss_nonneg hw (P.channel s))
      have hm : mass (P.next s true) (hit w (P.channel s)) +
          mass (P.next s false) (miss w (P.channel s)) = mass s w := mass_split _ _
      have he := interval_balance a b stop probe model s w
      dsimp only [P] at hy hn hm he
      constructor <;> linarith only [hy.1, hy.2, hn.1, hn.2, hm, he]

lemma absorbed_nonneg (n : ℕ) (s : Bank D M) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ absorbed a b stop probe model n s w := by
  induction n generalizing s w with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [absorbed]
    split
    · exact le_rfl
    · exact add_nonneg (interval_nonneg _ _ _ hw)
        (add_nonneg (ih _ _ (hit_nonneg hw _)) (ih _ _ (miss_nonneg hw _)))

/-- Under finite mean the total loss is exactly the initial live mass
less the live mass at genuine terminal histories. -/
lemma absorbed_limit (s : Bank D M) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : IntegrableLength (retained a b stop probe model) s w) :
    let P := retained a b stop probe model
    Tendsto (fun n ↦ absorbed a b stop probe model n s w) atTop
      (𝓝 (liveMass s.2 w - value P (fun t ↦ liveMass t.2) s w)) := by
  let P := retained a b stop probe model
  have hu := (value_limit P _ (live_bound (fun t : Bank D M ↦ t.2)) s w hw).const_sub
    (liveMass s.2 w)
  have hl := hu.sub ((mass_limit P s w hw hf).const_sub (mass s w))
  rw [sub_self, sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
  · intro n
    have h := (accounting a b stop probe model n s w hw).2
    dsimp only [P]
    linarith only [h]
  · intro n
    have h := (accounting a b stop probe model n s w hw).1
    dsimp only [P]
    linarith only [h]

/-! ## C. Information with physical loss -/

/-- The loss in the information bound is the limit of the accumulated
reaction losses of the actual open spin intervals. -/
lemma reaction_bound [Nonempty M] [Nonempty D] (s : Bank D M)
    (w : M → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : IntegrableLength (retained a b stop probe model) s w) :
    let P := retained a b stop probe model
    ∃ loss : ℝ, 0 ≤ loss ∧
      Tendsto (fun n ↦ absorbed a b stop probe model n s w) atTop (𝓝 loss) ∧
      joint P Prod.snd s w ≤ meanLength P s w * capacity a b +
        value P (fun t ↦ flag t.2) s w + (liveMass s.2 w - loss) * log (Fintype.card D) := by
  let P := retained a b stop probe model
  have hc : Feedback.Calibrated P a b := fun t ↦
    ⟨fun i ↦ raw (probe t.1) (priorSpin model t i), rfl⟩
  have ht := absorbed_limit a b stop probe model s w hw hf
  refine ⟨_, ge_of_tendsto' ht (fun n ↦ absorbed_nonneg a b stop probe model n s w hw), ht, ?_⟩
  rw [sub_sub_cancel]
  exact stopped_le P Prod.snd hc s w hw hf

end GuessTrial.OpenSpin.Holevo

end
