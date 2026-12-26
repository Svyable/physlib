/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.HolevoEquality
public import QuantumInfo.Measurements.SurvivalEnvelope

/-!
# Sharpness at fixed survival

One absorbing message and equally weighted live modes attain the entire survival envelope.

## i. Overview

Assign the absorbing state to one message and a pure orthogonal spin
state to each other message. The average state has one loss eigenvalue
and a flat live block. The same construction survives an independent
geometric observation clock with strictly unbounded stopping time.

This is a sharpness example over terminal ensembles with prescribed
overall survival. It permits information in the loss flag. It does
not require every fixed spin Hamiltonian to prepare this ensemble.

## ii. Key results

- `allocation_chi` computes the weighted Holevo information exactly.
- `envelope_sharp` attains the bound without a deterministic deadline.
- `peak_chi` realizes the dimension bound with the extra absorbing mode.

## iii. Table of contents

- A. Adding a loss symbol
- B. Attainment at every survival probability

## iv. References

The converse and clock are from `QuantumInfo.Measurements.SurvivalEnvelope`
and `QuantumInfo.Measurements.HolevoEquality`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open Matrix BinaryChannel BinaryChannel.Feedback Real Filter
open scoped ComplexOrder Topology

/-! ## A. Adding a loss symbol -/

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- A distinct message for the absorbing state, in addition to one message
per surviving basis mode. -/
def alphabet : Option D → Memory D
  | none => ⟨0, PosSemidef.zero, by simp⟩
  | some i => modes (fun _ ↦ 1) i

/-- Prior allocating mass `q` equally to the live modes. -/
def allocation (q : Prob) : Option D → ℝ
  | none => 1 - (q : ℝ)
  | some _ => (q : ℝ) / Fintype.card D

omit [DecidableEq D] in
lemma allocation_nonneg (q : Prob) (i : Option D) : 0 ≤ allocation q i := by
  cases i
  · exact sub_nonneg.mpr q.2.2
  · exact div_nonneg q.2.1 (by positivity)

lemma alphabet_pure [Nonempty D] (i : Option D) :
    flagged (alphabet i).live (alphabet i).positive 1 = 0 := by
  rw [flagged]
  cases i with
  | none =>
    have h := entropy_ceiling (alphabet (D := D) none).positive
    have hl := entropy_floor (alphabet (D := D) none).positive
    have ht : (trace (alphabet (D := D) none).live).re = 0 := by simp [alphabet]
    rw [ht] at h hl ⊢
    simp only [negMulLog_zero, zero_mul, add_zero, sub_zero, negMulLog_one] at *
    exact le_antisymm h hl
  | some i =>
    have ht : (trace (alphabet (some i)).live).re = 1 :=
      congrArg Subtype.val (modes_alive (fun _ ↦ 1) i)
    rw [ht, sub_self, negMulLog_zero, add_zero]
    exact (modes_entropy (fun _ ↦ 1) i).trans negMulLog_one

variable [Nonempty D]

omit [DecidableEq D] in
lemma allocation_sum (q : Prob) : ∑ i : Option D, allocation q i = 1 := by
  have hd : (Fintype.card D : ℝ) ≠ 0 := by positivity
  rw [Fintype.sum_option]
  simp only [allocation, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ hd, sub_add_cancel]

lemma allocation_live (q : Prob) (c : ℝ) :
    liveMass (alphabet (D := D)) (fun i ↦ c * allocation q i) = c * (q : ℝ) := by
  have hd : (Fintype.card D : ℝ) ≠ 0 := by positivity
  have h : (alive (alphabet (D := D) none) : ℝ) = 0 := by simp [alphabet, alive]
  rw [liveMass, Fintype.sum_option, h, mul_zero, zero_add]
  simp only [alphabet, modes_alive, allocation, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Set.Icc.coe_one, mul_one]
  field_simp

omit [Nonempty D] in
lemma allocation_pool (q : Prob) (c : ℝ) :
    pool (alphabet (D := D)) (fun i ↦ c * allocation q i) =
      diagonal (fun _ : D ↦ ((c * (q : ℝ) / Fintype.card D : ℝ) : ℂ)) := by
  rw [pool, Fintype.sum_option, show (alphabet (D := D) none).live = 0 from rfl,
    smul_zero, zero_add]
  change pool (modes (fun _ : D ↦ 1)) (fun _ ↦ c * ((q : ℝ) / Fintype.card D)) = _
  rw [modes_pool]
  simp [mul_div_assoc]

/-! ## B. Attainment at every survival probability -/

lemma allocation_entropy (q : Prob) (c : ℝ)
    (h : PosSemidef (pool (alphabet (D := D)) (fun i ↦ c * allocation q i))) :
    entropy _ h = negMulLog (c * (q : ℝ)) + (c * (q : ℝ)) * log (Fintype.card D) := by
  revert h
  rw [allocation_pool]
  intro h
  exact (diagonal_entropy (p := fun _ : D ↦ c * (q : ℝ) / Fintype.card D) h).trans
    (flat_entropy (D := D) _)

/-- The full loss-dependent envelope is attained at any incoming mass. -/
lemma allocation_chi (q : Prob) (c : ℝ) (hc : 0 ≤ c) :
    chi (alphabet (D := D)) (fun i ↦ c * allocation q i) =
      c * (binEntropy q + (q : ℝ) * log (Fintype.card D)) := by
  have hw (i : Option D) : 0 ≤ c * allocation q i := mul_nonneg hc (allocation_nonneg q i)
  rw [chi, dite_eq_left hw, flagged, allocation_entropy, pool_trace, allocation_live,
    ← Finset.mul_sum, allocation_sum, mul_one]
  simp only [alphabet_pure, mul_zero, Finset.sum_const_zero, sub_zero]
  rw [show c - c * (q : ℝ) = c * (1 - (q : ℝ)) by ring]
  linarith only [split_entropy c (q : ℝ)]

/-- A geometric clock, finite mean, no deterministic deadline, and exact
attainment of the survival-only information bound. -/
lemma envelope_sharp (q p : Prob) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    let P := extended (M := Option D) p p p
    let s := some (Feedback.Tree.stop : Feedback.Tree (Option D))
    let w := allocation (D := D) q
    let x := fun _ : Option (Feedback.Tree (Option D)) ↦ alphabet (D := D)
    IntegrableLength P s w ∧ NoDeadline P s w ∧
      value P (fun t ↦ liveMass (x t)) s w = (q : ℝ) ∧
      joint P x s w = meanLength P s w * capacity p p +
        binEntropy q + (q : ℝ) * log (Fintype.card D) := by
  let P := extended (M := Option D) p p p
  let s := some (Feedback.Tree.stop : Feedback.Tree (Option D))
  let w := allocation (D := D) q
  let x := fun _ : Option (Feedback.Tree (Option D)) ↦ alphabet (D := D)
  obtain ⟨hf, hu, _, hi⟩ := extended_limits p p p (.stop : Feedback.Tree (Option D))
    (k := 0) rfl w (allocation_nonneg q) (allocation_sum q)
    (by rwa [mix_same]) (by rwa [mix_same])
  have hc (t : Option (Feedback.Tree (Option D))) : ∃ r, ∀ i, P.channel t i = r := by
    obtain ⟨v, hv⟩ := extended_calibrated (M := Option D) p p p t
    exact ⟨p, fun i ↦ (congrFun hv i).trans (mix_same p _)⟩
  have H := preserve P hc s w (allocation_nonneg q) (allocation_sum q) hf
  have hl : liveMass (alphabet (D := D)) w = (q : ℝ) := by
    simpa [w] using allocation_live (D := D) q 1
  have he : chi (alphabet (D := D)) w = binEntropy q + (q : ℝ) * log (Fintype.card D) := by
    simpa [w] using allocation_chi (D := D) q 1 zero_le_one
  have hz : totalInfo P s w = 0 := by
    simpa [detect, information, Feedback.residual] using hi
  refine ⟨hf, hu, (H (liveMass alphabet) (live_bound x) ?_).trans hl, ?_⟩
  · intro c _
    rw [hl]
    exact allocation_live _ _
  · change totalInfo P s w + value P (fun _ ↦ chi alphabet) s w = _
    rw [hz, zero_add, (capacity_zero_iff p p).mpr rfl, mul_zero, zero_add]
    apply Eq.trans (H (chi alphabet) (memory_bound x) _) he
    intro c h
    rw [he]
    exact allocation_chi q c h

/-- The additional absorbing symbol makes the global dimension constant
optimal. The maximizing prior puts equal weight on all output modes. -/
lemma peak_chi :
    ∃ q : Prob, chi (alphabet (D := D)) (allocation q) =
      log ((Fintype.card D : ℝ) + 1) := by
  let d := (Fintype.card D : ℝ)
  have hd : 0 < d := by unfold d; positivity
  let q : Prob := ⟨d / (d + 1), div_nonneg hd.le (by positivity),
    (div_le_one (by positivity : 0 < d + 1)).mpr (by linarith)⟩
  refine ⟨q, ?_⟩
  have h := allocation_chi (D := D) q 1 zero_le_one
  simp only [one_mul] at h
  exact h.trans (envelope_peak (D := D))

end GuessTrial.OpenSpin.Holevo

end
