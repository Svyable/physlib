/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.GoldenFeedback
public import QuantumInfo.Measurements.ReceiverLimits

/-!
# Simultaneous equality in the stopped Holevo bound

A positive detector rate and arbitrary survival are jointly attainable.

## i. Overview

Three rotating labels drive a calibrated detector at capacity until the
first negative report. An independent message chooses a live basis vector
or the absorbing state. The update cycle keeps that marginal independent
on every completed history. The memory is an allowed encoding in the
ensemble model. No particular reaction network is assumed to realize it.

## ii. Key results

- `marginal_chi` combines repeated copies of the same signal.
- `positive_cut` computes the exact optimum at every finite cutoff.
- `positive_sharp` gives simultaneous equality with positive capacity.

## iii. Table of contents

- A. Retaining an independent message
- B. Terminal rewards along the rotation
- C. Optimal finite deadlines
- D. Simultaneous equality

## iv. References

The rotating protocol of `QuantumInfo.Measurements.GoldenFeedback` and
the optimal cutoffs of `QuantumInfo.Measurements.ReceiverLimits`.
-/

@[expose] public section

noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open BinaryChannel BinaryChannel.Feedback Real Filter
open scoped Topology

/-! ## A. Retaining an independent message -/

variable {T J D : Type} [Fintype T] [Fintype J] [Fintype D] [DecidableEq D]

omit [DecidableEq D] in
lemma marginal_live (x : T → Memory D) (w : T × J → ℝ) :
    liveMass (fun i ↦ x i.1) w = liveMass x (fun i ↦ ∑ j, w (i, j)) := by
  simp only [liveMass, Fintype.sum_prod_type, Finset.sum_mul]

/-- Repeated labels with the same memory state contribute only their total mass. -/
lemma marginal_chi (x : T → Memory D) (w : T × J → ℝ) (hw : ∀ i, 0 ≤ w i) :
    chi (fun i ↦ x i.1) w = chi x (fun i ↦ ∑ j, w (i, j)) := by
  have hm (i : T) : 0 ≤ ∑ j, w (i, j) := Finset.sum_nonneg fun _ _ ↦ hw _
  have hp : pool (fun i ↦ x i.1) w = pool x (fun i ↦ ∑ j, w (i, j)) := by
    simp only [pool, Fintype.sum_prod_type, Finset.sum_smul]
  rw [chi, dite_eq_left hw, chi, dite_eq_left hm]
  simp only [flagged, entropy_roots, hp, Fintype.sum_prod_type, Finset.sum_mul]

/-! ## B. Terminal rewards along the rotation -/

variable (v : T → ℝ) (r : (T × Fin 3 → ℝ) → ℝ) (K : ℝ)

omit [Fintype T] in
lemma rotate_paid (hr : ∀ t c, 0 ≤ c →
    r (miss (rotating v t c) ((rotate T).channel (some t))) = c / 2 * K)
    (n : ℕ) (t : Fin 3) (c : ℝ) (hc : 0 ≤ c) :
    paid (rotate T) (fun _ ↦ r) n (some t) (rotating v t c) =
      c * (1 - (1 / 2 : ℝ) ^ n) * K := by
  have he (k : ℕ) (w : T × Fin 3 → ℝ) : paid (rotate T) (fun _ ↦ r) k none w = r w := by
    cases k <;> rfl
  induction n generalizing t c with
  | zero => simp [paid, rotate]
  | succ n ih =>
    change paid (rotate T) (fun _ ↦ r) n (some (t + 1))
      (hit (rotating v t c) ((rotate T).channel (some t))) +
      paid (rotate T) (fun _ ↦ r) n none
        (miss (rotating v t c) ((rotate T).channel (some t))) = _
    rw [he, hr t c hc, rotate_hit, ih _ _ (div_nonneg hc (by norm_num)), pow_succ]
    ring

lemma rotate_value (hv : ∀ i, 0 ≤ v i) {C : ℝ}
    (hb : Bounded (fun _ : Option (Fin 3) ↦ r) C)
    (hr : ∀ t c, 0 ≤ c →
      r (miss (rotating v t c) ((rotate T).channel (some t))) = c / 2 * K) :
    value (rotate T) (fun _ ↦ r) (some 0) (rotating v 0 1) = K := by
  apply tendsto_nhds_unique (value_limit (rotate T) _ hb _ _
    (rotating_nonneg v hv 0 zero_le_one))
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [rotate_paid v r K hr _ _ 1 zero_le_one, one_mul]
  simpa only [sub_zero, one_mul] using ((h.const_sub 1).mul_const K)

/-! ## C. Optimal finite deadlines -/

variable [Nonempty D]

/-- For diagonal conditional states, the truncated entropy bound is exact too. -/
lemma deadline_diag {M S : Type} [Fintype M] [Nonempty M]
    (P : Protocol M S) (x : S → M → Memory D) (hx : ∀ s i, (x s i).live.IsDiag)
    (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    deadline P x s w n = partialInfo P x s w n := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, D ⊕ Unit, inferInstance, inferInstance, fun _ ↦ basis _, rfl⟩
    rintro _ ⟨A, inst, dec, Λ, rfl⟩
    exact add_le_add le_rfl (paid_le P (fun t ↦ measured (Λ t) (x t)) (fun t ↦ chi (x t))
      (fun t v hv ↦ (measured_bounds (Λ t) (x t) v hv).2) n s w hw)
  · have h := (deadline_error P x s w hw n).2
    rw [accessible_diag P x hx s w hw] at h
    linarith

/-- A negative report fixes the observer's posterior on the independent
memory label, so the terminal charge is its branch mass times the envelope. -/
lemma rotating_reward (q : Prob) (t : Fin 3) (c : ℝ) (hc : 0 ≤ c) :
    let v := allocation (D := D) q
    let y := fun i : Option D × Fin 3 ↦ alphabet i.1
    chi y (miss (rotating v t c) ((rotate (Option D)).channel (some t))) =
      c / 2 * (binEntropy q + (q : ℝ) * log (Fintype.card D)) := by
  have hw := rotating_nonneg (allocation (D := D) q) (allocation_nonneg q) t hc
  dsimp only
  rw [marginal_chi _ _ (miss_nonneg hw _)]
  simp only [rotate_miss]
  exact allocation_chi q _ (div_nonneg hc (by norm_num))

/-- The optimal finite-deadline receiver retains exactly one minus the
geometric tail fraction of the asymptotic information. -/
lemma positive_cut (q : Prob) (n : ℕ) :
    let v := allocation (D := D) q
    let x := fun (_ : Option (Fin 3)) (i : Option D × Fin 3) ↦ alphabet i.1
    deadline (rotate (Option D)) x (some 0) (rotating v 0 1) n =
      (1 - (1 / 2 : ℝ) ^ n) *
        (2 * capacity falling rising + binEntropy q + (q : ℝ) * log (Fintype.card D)) := by
  let v := allocation (D := D) q
  let y := fun i : Option D × Fin 3 ↦ alphabet i.1
  have hw := rotating_nonneg v (allocation_nonneg q) 0 zero_le_one
  obtain ⟨hl, hi⟩ := rotate_cut v (allocation_sum q) n 0 1
  have hr := rotate_paid v (chi y) _ (rotating_reward (D := D) q) n 0 1 zero_le_one
  change deadline (rotate (Option D)) (fun _ ↦ y) (some 0) (rotating v 0 1) n = _
  rw [deadline_diag (rotate (Option D)) (fun _ ↦ y) (fun _ i ↦ alphabet_diag i.1)
    (some 0) _ hw n, partialInfo, hi, hl, hr]
  ring

/-! ## D. Simultaneous equality -/

/-- A finite message, a positive-capacity detector and a genuinely unbounded
stopping rule attain the full envelope at any prescribed survival probability.
The live block and the absorbing symbol encode the independent second label. -/
lemma positive_sharp (q : Prob) :
    let P := rotate (Option D)
    let s := some (0 : Fin 3)
    let w := rotating (allocation (D := D) q) 0 1
    let x := fun (_ : Option (Fin 3)) (i : Option D × Fin 3) ↦ alphabet i.1
    Feedback.Calibrated P falling rising ∧ 0 < capacity falling rising ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ IntegrableLength P s w ∧ NoDeadline P s w ∧
      meanLength P s w = 2 ∧ totalInfo P s w = 2 * capacity falling rising ∧
      value P (fun t ↦ liveMass (x t)) s w = (q : ℝ) ∧
      accessible P x s w = joint P x s w ∧
      joint P x s w = meanLength P s w * capacity falling rising +
        binEntropy q + (q : ℝ) * log (Fintype.card D) := by
  let v := allocation (D := D) q
  let y := fun i : Option D × Fin 3 ↦ alphabet i.1
  let x := fun _ : Option (Fin 3) ↦ y
  have hv : ∀ i, 0 ≤ v i := allocation_nonneg q
  have hn : ∑ i, v i = 1 := allocation_sum q
  have hw := rotating_nonneg v hv 0 zero_le_one
  obtain ⟨hf, hu, hl, hi, hc⟩ := rotate_limits v hv hn
  refine ⟨rotate_calibrated, hc, hw, rotating_sum v hn 0 1, hf, hu, hl, hi, ?_,
    accessible_diag _ x (fun _ i ↦ alphabet_diag i.1) _ _ hw, ?_⟩
  · apply rotate_value v (liveMass y) _ hv (live_bound x)
    intro t c _
    unfold y
    rw [marginal_live]
    simp only [rotate_miss]
    exact allocation_live _ _
  · have he := rotate_value v (chi y) _ hv (memory_bound x) (rotating_reward (D := D) q)
    rw [joint, hi, hl, he, add_assoc]

end GuessTrial.OpenSpin.Holevo

end
