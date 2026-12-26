/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SurvivalEquality

/-!
# Optimal affine bounds for stopped information

The classical rate and the terminal quantum allowance are independently necessary.

## i. Overview

Fix the detector endpoints and finite live dimension. Vary the finite
message alphabet, protocol and terminal ensemble. Include immediate
stopping, as well as integrable stopping without a deterministic deadline.

The absorbing mode forces an additive constant even before any observations.
Long optimal codes with a geometric continuation rule out a smaller slope
for any fixed additive allowance. A deterministic counter handles identical
endpoints. The result concerns a class of ensembles, without assuming a
particular physical network can realize every encoding.

## ii. Key results

- `rate_obstruction` defeats any fixed allowance at a subcapacity rate.
- `offset_le` forces the cost of one extra absorbing mode.
- `affine_iff` characterizes all valid coefficient pairs.

## iii. Table of contents

- A. Rate obstruction
- B. Affine bounds

## iv. References

The construction combines `QuantumInfo.Measurements.UnboundedFeedbackCapacity`
and `QuantumInfo.Measurements.SurvivalEquality`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open BinaryChannel BinaryChannel.Feedback Real Filter
open scoped Topology

/-! ## A. Rate obstruction -/

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

/-- Since the quantum charge is nonnegative, a transcript alone can
certify the failure of a proposed bound for every terminal ensemble. -/
lemma transcript_le {M S : Type} [Fintype M] [Nonempty M]
    (P : Protocol M S) (x : S → M → Memory D) (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    totalInfo P s w ≤ joint P x s w := by
  rw [joint, le_add_iff_nonneg_right]
  apply ge_of_tendsto' (value_limit P _ (memory_bound x) s w hw)
  intro n
  have h₀ := fun t v hv ↦ chi_nonneg (x t) v hv
  refine le_trans ?_ (paid_mono P _ h₀ s w hw (Nat.zero_le n))
  simp only [paid]
  split
  · exact h₀ _ _ hw
  · exact le_rfl

variable (a b u : Prob)

/-- No fixed additive budget can compensate for lowering the linear
coefficient, even on protocols that exceed every deterministic deadline. -/
lemma rate_obstruction (h₀ : 0 < (Receptor.mix u a b : ℝ)) (h₁ : (Receptor.mix u a b : ℝ) < 1)
    {c : ℝ} (hc : c < capacity a b) (B : ℝ) :
    ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (P : Protocol M (Option (Feedback.Tree M)))
      (s : Option (Feedback.Tree M)) (w : M → ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      Feedback.Calibrated P a b ∧ IntegrableLength P s w ∧ NoDeadline P s w ∧
      ∀ x : Option (Feedback.Tree M) → M → Memory D,
        meanLength P s w * c + B < joint P x s w := by
  obtain ⟨k, hk⟩ := exists_nat_gt
    ((1 / (1 - (Receptor.mix u a b : ℝ)) * c + B) / (capacity a b - c))
  obtain ⟨M, inst, μ, t, hd, _, ht⟩ := construct a b k
  have : Nonempty M := by
    by_contra! he
    have hn := μ.normalized
    simp at hn
  have hn (v : Feedback.Tree M) (h : List Bool) : prune (fun _ ↦ false) v h = v := by
    induction v generalizing h with
    | stop => rfl
    | ask p y n hy hn => simp [prune, hy, hn]
  have hi := stopped_eq ht (fun _ ↦ false) []
  rw [hn, full_length hd, μ.normalized, one_mul] at hi
  obtain ⟨hf, hnd, hl, he⟩ := extended_limits a b u t hd (fun i ↦ (μ i : ℝ))
    (fun i ↦ (μ i).2.1) μ.normalized h₀ h₁
  refine ⟨M, inst, inferInstance, extended a b u, some t, fun i ↦ (μ i : ℝ),
    fun i ↦ (μ i).2.1, μ.normalized, extended_calibrated a b u, hf, hnd, fun x ↦ ?_⟩
  apply lt_of_lt_of_le _ (transcript_le _ x _ _ (fun i ↦ (μ i).2.1))
  rw [hl, he, hi]
  linarith only [(div_lt_iff₀ (sub_pos.mpr hc)).mp hk]

/-! ## B. Affine bounds -/

/-- Universal affine bound over finite alphabets and calibrated protocols
with arbitrary integrable stopping and a terminal spin memory. -/
def AffineBound (D : Type) [Fintype D] [DecidableEq D] (a b : Prob) (c B : ℝ) : Prop :=
  ∀ (M S : Type) [Fintype M] [Nonempty M] (P : Protocol M S) (x : S → M → Memory D)
    (s : S) (w : M → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    Feedback.Calibrated P a b → IntegrableLength P s w →
    joint P x s w ≤ meanLength P s w * c + B

/-- Immediate release of the memory forces the additive constant. -/
lemma offset_le {c B : ℝ} (h : AffineBound D a b c B) :
    log ((Fintype.card D : ℝ) + 1) ≤ B := by
  let P : Protocol (Option D) Unit := ⟨fun _ ↦ true, fun _ _ ↦ Receptor.mix a a b,
    fun _ _ ↦ ()⟩
  obtain ⟨q, hq⟩ := peak_chi (D := D)
  let w := allocation (D := D) q
  have he (n : ℕ) : cut P n () = .stop := by cases n <;> rfl
  have hf : IntegrableLength P () w := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp only [he, length, le_refl]
  have hb := h _ _ P (fun _ ↦ alphabet) () w (allocation_nonneg q) (allocation_sum q)
    (fun _ ↦ ⟨fun _ ↦ a, rfl⟩) hf
  have hp (n : ℕ) : paid P (fun _ ↦ chi alphabet) n () w = chi alphabet w := by
    cases n <;> rfl
  simp only [joint, totalInfo, value, meanLength, he, hp, length, information,
    Feedback.residual, sub_self, ciSup_const, zero_add, zero_mul] at hb
  exact hq.symm.trans_le hb

/-- A deterministic observation counter, including completely silent channels. -/
def counter : Protocol Unit ℕ where
  done n := n == 0
  channel _ _ := Receptor.mix a a b
  next n _ := n - 1

lemma counter_length (n k : ℕ) (w : Unit → ℝ) :
    length (cut (counter a b) k n) w = (∑ i, w i) * (min k n : ℕ) := by
  induction k generalizing n w with
  | zero => simp [cut, length]
  | succ k ih =>
    cases n with
    | zero => simp [cut, counter, length]
    | succ n =>
      rw [cut, ite_eq_right (by simp [counter]), length, ih, ih]
      change (∑ i, w i) + (∑ i, hit w _ i) * (min k n : ℕ) +
        (∑ i, miss w _ i) * (min k n : ℕ) = _
      rw [add_assoc, ← add_mul, mass_split, Nat.succ_min_succ, Nat.cast_succ]
      ring

lemma slope_nonneg {c B : ℝ} (h : AffineBound D a b c B) : 0 ≤ c := by
  by_contra! hc
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (-c))
  let P := counter a b
  let w := fun _ : Unit ↦ (1 : ℝ)
  let x := fun (_ : ℕ) (_ : Unit) ↦ alphabet (D := D) none
  have hw : ∀ i, 0 ≤ w i := fun _ ↦ zero_le_one
  have he (k : ℕ) : length (cut P k n) w = (min k n : ℕ) := by
    simp [P, w, counter_length]
  have hf : IntegrableLength P n w := by
    refine ⟨n, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [he]
    exact_mod_cast min_le_right k n
  have hl : meanLength P n w = n := by
    apply tendsto_nhds_unique (length_limit P n w hw hf)
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun k hk ↦ by
      simp only [he, min_eq_right hk])
  have hi : 0 ≤ totalInfo P n w := by
    apply ge_of_tendsto' (info_limit P n w hw)
    intro k
    have hm := info_mono P n w hw (Nat.zero_le k)
    simpa only [cut, information, Feedback.residual, sub_self] using hm
  have hb := h Unit ℕ P x n w hw (by simp [w]) (fun _ ↦ ⟨fun _ ↦ a, rfl⟩) hf
  rw [hl] at hb
  linarith only [(div_lt_iff₀ (neg_pos.mpr hc)).mp hn, hi, transcript_le P x n w hw, hb]

/-- An informative channel permits an interior continuation probability.
The deterministic counter covers the remaining equal-endpoint case. -/
lemma slope_le {c B : ℝ} (h : AffineBound D a b c B) : capacity a b ≤ c := by
  by_cases he : a = b
  · rw [(capacity_zero_iff a b).mpr he]
    exact slope_nonneg a b h
  let r : Prob := ⟨1 / 2, by constructor <;> norm_num⟩
  have hd : (a : ℝ) ≠ (b : ℝ) := fun heq ↦ he (Subtype.ext heq)
  have hr : (Receptor.mix r a b : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    simp only [Receptor.mix, r, Set.mem_Ioo]
    rcases hd.lt_or_gt with hlt | hgt <;> constructor <;>
      linarith [a.2.1, a.2.2, b.2.1, b.2.2]
  by_contra! hc
  obtain ⟨M, inst, ne, P, s, w, hw, hn, hp, hf, _, hlt⟩ :=
    rate_obstruction (D := D) a b r hr.1 hr.2 hc B
  let x := fun (_ : Option (Feedback.Tree M)) (_ : M) ↦ alphabet (D := D) none
  exact (hlt x).not_ge (h _ _ P x s w hw hn hp hf)

/-- Exact rate and offset region for all endpoint pairs. Immediate stopping
is among the allowed rules and the finite message alphabet is unrestricted. -/
lemma affine_iff (c B : ℝ) :
    AffineBound D a b c B ↔
      capacity a b ≤ c ∧ log ((Fintype.card D : ℝ) + 1) ≤ B := by
  refine ⟨fun h ↦ ⟨slope_le a b h, offset_le a b h⟩, ?_⟩
  rintro ⟨hc, hB⟩ M S inst ne P x s w hw hn hp hf
  have hl : 0 ≤ meanLength P s w := by
    apply ge_of_tendsto' (length_limit P s w hw hf)
    intro n
    exact length_mono P s w hw (Nat.zero_le n)
  exact (dimension_le P x hp s w hw hn hf).trans
    (add_le_add (mul_le_mul_of_nonneg_left hc hl) hB)

end GuessTrial.OpenSpin.Holevo

end
