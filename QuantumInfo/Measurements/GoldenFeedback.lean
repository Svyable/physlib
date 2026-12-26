/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.AffineHolevo

/-!
# A positive information rate with three rotating labels

An exactly optimal feedback protocol with unbounded stopping time.

## i. Overview

Take the three normalized masses proportional to 1, r and r², where
r is the inverse golden ratio. The heavy label uses the lower of two
complementary probabilities. A positive report rotates the normalized
masses and a negative report stops. Each visited query is optimal.
The independent spectator label remains available for a terminal memory.

## ii. Key results

- `phase_update` proves the rotating posterior identity.
- `rotate_cut` computes the information at every finite cutoff.
- `rotate_limits` gives mean length two and strictly positive capacity.

## iii. Table of contents

- A. The three posterior weights
- B. A calibrated feedback protocol
- C. Exact finite cuts and limits

## iv. References

The calibrated binary capacity and stopping definitions in
`QuantumInfo.Measurements.UnboundedFeedbackCapacity`.
-/

@[expose] public section

noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open BinaryChannel BinaryChannel.Feedback Real Filter
open scoped Topology

/-! ## A. The three posterior weights -/

/-- Inverse golden ratio. The relation r² + r = 1 closes the update cycle. -/
def ratio : ℝ := (√5 - 1) / 2

lemma ratio_law : ratio ^ 2 + ratio = 1 := by
  unfold ratio
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

lemma ratio_range : ratio ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg 5
  unfold ratio
  constructor <;> nlinarith

/-- Higher endpoint of the symmetric channel. -/
def rising : Prob := ⟨(1 + ratio) / 2, by
  constructor <;> linarith [ratio_range.1, ratio_range.2]⟩

/-- Lower endpoint, used for the current heaviest label. -/
def falling : Prob := ⟨1 - (rising : ℝ), sub_nonneg.mpr rising.2.2,
  sub_le_self 1 rising.2.1⟩

lemma endpoints_ne : falling ≠ rising := by
  intro he
  have h := congrArg Subtype.val he
  change 1 - (1 + ratio) / 2 = (1 + ratio) / 2 at h
  linarith [ratio_range.1]

lemma rotating_capacity :
    capacity falling rising = binEntropy (1 / 2) - binEntropy rising := by
  have he : binEntropy falling = binEntropy rising := binEntropy_one_sub _
  norm_num [capacity, endpoints_ne, slope_def_field, he, center]

/-- Prior indexed relative to the current largest cell. -/
def phase (i : Fin 3) : ℝ :=
  if i = 0 then 1 / 2 else if i = 1 then ratio / 2 else ratio ^ 2 / 2

lemma phase_nonneg (i : Fin 3) : 0 ≤ phase i := by
  have := ratio_range.1
  unfold phase
  split_ifs <;> positivity

lemma phase_sum (t : Fin 3) : ∑ i : Fin 3, phase (i - t) = 1 := by
  have he : ∑ i : Fin 3, phase (i - t) = ∑ i, phase i :=
    Fintype.sum_equiv (Equiv.subRight t) _ _ fun _ ↦ rfl
  rw [he]
  norm_num [Fin.sum_univ_succ, phase]
  linarith [ratio_law]

/-- Each positive outcome rotates the three normalized posterior masses. -/
lemma phase_update (j : Fin 3) :
    phase j * ((if j = 0 then falling else rising : Prob) : ℝ) =
      1 / 2 * phase (j - 1) := by
  fin_cases j
  · change 1 / 2 * (1 - (1 + ratio) / 2) = 1 / 2 * (ratio ^ 2 / 2)
    linarith [ratio_law]
  · change ratio / 2 * ((1 + ratio) / 2) = 1 / 2 * (1 / 2)
    nlinarith [ratio_law]
  · change ratio ^ 2 / 2 * ((1 + ratio) / 2) = 1 / 2 * (ratio / 2)
    linear_combination ratio / 4 * ratio_law

/-! ## B. A calibrated feedback protocol -/

variable {T : Type} [Fintype T]

/-- Continue on a positive report and rotate the query. A negative report stops. -/
def rotate (T : Type) : Protocol (T × Fin 3) (Option (Fin 3)) where
  done := Option.isNone
  channel
    | none => fun _ ↦ rising
    | some t => fun i ↦ if i.2 - t = 0 then falling else rising
  next
    | some t, true => some (t + 1)
    | _, _ => none

omit [Fintype T] in
lemma rotate_calibrated : Feedback.Calibrated (rotate T) falling rising := by
  rintro (_ | t)
  · refine ⟨fun _ ↦ 1, ?_⟩
    funext i
    apply Subtype.ext
    simp [rotate, Receptor.mix]
  · refine ⟨fun i ↦ if i.2 - t = 0 then 0 else 1, ?_⟩
    funext i
    apply Subtype.ext
    by_cases h : i.2 - t = 0 <;> simp [rotate, Receptor.mix, h]

/-- A spectator message is independent of the rotating label. -/
def rotating (v : T → ℝ) (t : Fin 3) (c : ℝ) (i : T × Fin 3) : ℝ :=
  c * v i.1 * phase (i.2 - t)

variable (v : T → ℝ)

omit [Fintype T] in
lemma rotating_nonneg (hv : ∀ i, 0 ≤ v i) (t : Fin 3) {c : ℝ} (hc : 0 ≤ c) (i : T × Fin 3) :
    0 ≤ rotating v t c i := mul_nonneg (mul_nonneg hc (hv _)) (phase_nonneg _)

lemma rotating_sum (hn : ∑ i, v i = 1) (t : Fin 3) (c : ℝ) :
    ∑ i, rotating v t c i = c := by
  simp only [Fintype.sum_prod_type, rotating, ← Finset.mul_sum, phase_sum, hn, mul_one]

omit [Fintype T] in
lemma rotate_hit (t : Fin 3) (c : ℝ) :
    hit (rotating v t c) ((rotate T).channel (some t)) = rotating v (t + 1) (c / 2) := by
  funext i
  simp only [hit, rotate, rotating, sub_add_eq_sub_sub, mul_assoc, phase_update]
  ring

omit [Fintype T] in
lemma rotate_miss (t : Fin 3) (c : ℝ) (i : T) :
    ∑ j, miss (rotating v t c) ((rotate T).channel (some t)) (i, j) = c / 2 * v i := by
  have h (j : Fin 3) : miss (rotating v t c) ((rotate T).channel (some t)) (i, j) =
      rotating v t c (i, j) - rotating v (t + 1) (c / 2) (i, j) := by
    rw [← rotate_hit]
    simp only [miss, hit, mul_sub, mul_one]
  simp only [h, Finset.sum_sub_distrib, rotating, ← Finset.mul_sum, phase_sum]
  ring

lemma rotate_step (hn : ∑ i, v i = 1) (t : Fin 3) (c : ℝ) :
    step (rotating v t c) ((rotate T).channel (some t)) = c * capacity falling rising := by
  have he (i : T × Fin 3) :
      binEntropy ((rotate T).channel (some t) i) = binEntropy rising := by
    simp only [rotate]
    split
    · exact binEntropy_one_sub _
    · rfl
  have hm := mass_split (rotating v t c) ((rotate T).channel (some t))
  rw [rotate_hit, rotating_sum v hn, rotating_sum v hn] at hm
  have hf : ∑ i, miss (rotating v t c) ((rotate T).channel (some t)) i = c / 2 := by
    linarith
  simp only [step, hf, rotate_hit, he, ← Finset.sum_mul, rotating_sum v hn, rotating_capacity]
  have hs := split_entropy c (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, show c * (1 / 2) = c / 2 by ring] at hs
  linarith

/-! ## C. Exact finite cuts and limits -/

omit [Fintype T] in
lemma rotate_stop (n : ℕ) : cut (rotate T) n none = .stop := by
  cases n <;> rfl

lemma rotate_cut (hn : ∑ i, v i = 1) (n : ℕ) (t : Fin 3) (c : ℝ) :
    let y := cut (rotate T) n (some t)
    let w := rotating v t c
    length y w = c * (2 * (1 - (1 / 2 : ℝ) ^ n)) ∧
      information y w = length y w * capacity falling rising := by
  induction n generalizing t c with
  | zero => simp [cut, length, information, Feedback.residual]
  | succ n ih =>
    obtain ⟨hl, hi⟩ := ih (t + 1) (c / 2)
    have he : cut (rotate T) (n + 1) (some t) =
        .ask ((rotate T).channel (some t)) (cut (rotate T) n (some (t + 1))) .stop := by
      rw [← rotate_stop (T := T) n]
      rfl
    dsimp only
    rw [he, chain, length, rotate_hit, rotate_step v hn, rotating_sum v hn, hi, hl]
    simp only [length, information, Feedback.residual, sub_self, pow_succ]
    constructor <;> ring

/-- Positive capacity is attained exactly at finite mean without a deadline. -/
lemma rotate_limits [Nonempty T] (hv : ∀ i, 0 ≤ v i) (hn : ∑ i, v i = 1) :
    let P := rotate T
    let s := some (0 : Fin 3)
    let w := rotating v 0 1
    IntegrableLength P s w ∧ NoDeadline P s w ∧ meanLength P s w = 2 ∧
      totalInfo P s w = 2 * capacity falling rising ∧ 0 < capacity falling rising := by
  let P := rotate T
  let s := some (0 : Fin 3)
  let w := rotating v 0 1
  have hw : ∀ i, 0 ≤ w i := rotating_nonneg v hv _ zero_le_one
  have hl (n : ℕ) : length (cut P n s) w = 2 * (1 - (1 / 2 : ℝ) ^ n) := by
    simpa only [one_mul] using (rotate_cut v hn n 0 1).1
  have hb (n : ℕ) : length (cut P n s) w < 2 := by
    rw [hl]
    linarith [show 0 < (1 / 2 : ℝ) ^ n by positivity]
  have hf : IntegrableLength P s w := by
    refine ⟨2, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hb n).le
  have he : meanLength P s w = 2 := by
    apply tendsto_nhds_unique (length_limit P s w hw hf)
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [hl]
    simpa only [sub_zero, mul_one] using ((h.const_sub 1).const_mul 2)
  refine ⟨hf, fun n ↦ (hb n).trans_eq he.symm, he, ?_, capacity_pos endpoints_ne⟩
  apply tendsto_nhds_unique (info_limit P s w hw)
  have ht := (length_limit P s w hw hf).mul_const (capacity falling rising)
  rw [he] at ht
  exact ht.congr fun n ↦ (rotate_cut v hn n 0 1).2.symm

end GuessTrial.OpenSpin.Holevo

end
