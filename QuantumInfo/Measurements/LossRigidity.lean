/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.AccessibleStopped
public import QuantumInfo.Measurements.DetectorRigidity

/-!
# Rigidity of the stopped survival bound

Positive recombination loss forces a strict information gap.

## i. Overview

Abstract equality can encode an extra symbol by starting it in the
absorbing sector. Here every positive-mass label starts with live support.
At equality every finite cut must saturate the transcript budget and
leave zero binary entropy within each completed message. Optimal reports
preserve live support, so every completed message has survival one.
Finite expected length suffices to pass this constraint to the limit.

## ii. Key results

- `hidden_cut` bounds residual flag entropy at any finite deadline.
- `exact_cut_live` propagates support through adaptive optimal reports.
- `strict_recombination` rules out equality with positive cumulative loss.

## iii. Table of contents

- A. Entropy retained inside the loss flag
- B. Support through an optimal transcript
- C. Strictness with actual loss

## iv. References

`QuantumInfo.Measurements.RecombinationHolevo` supplies the cumulative
loss identity. `QuantumInfo.Measurements.SurvivalEnvelope` supplies the
survival bound.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open BinaryChannel BinaryChannel.Feedback Real Filter
open scoped Topology

/-! ## A. Entropy retained inside the loss flag -/

variable {M D S : Type} [Fintype M] [Fintype D]

/-- Conditional binary entropy of survival given the label at a terminal history. -/
def hidden (x : M → Memory D) (w : M → ℝ) : ℝ :=
  ∑ i, w i * binEntropy (alive (x i))

lemma hidden_nonneg (x : M → Memory D) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ hidden x w :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i)
    (binEntropy_nonneg (alive (x i)).2.1 (alive (x i)).2.2)

lemma live_of_hidden_zero (x : M → Memory D) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 < w i → 0 < (alive (x i) : ℝ)) (he : hidden x w ≤ 0) :
    liveMass x w = ∑ i, w i := by
  apply Finset.sum_congr rfl
  intro i hi
  rcases (hw i).eq_or_lt with h | h
  · rw [← h, zero_mul]
  have ha : (alive (x i) : ℝ) = 1 := by
    refine (alive (x i)).2.2.eq_or_lt.resolve_right fun hu ↦ ?_
    have hl := Finset.single_le_sum (f := fun j ↦ w j * binEntropy (alive (x j)))
      (fun j _ ↦ mul_nonneg (hw j)
        (binEntropy_nonneg (alive (x j)).2.1 (alive (x j)).2.2)) hi
    exact (mul_pos h (binEntropy_pos (hx i h) hu)).not_ge (hl.trans he)
  rw [ha, mul_one]

variable (P : Protocol M S) (x : S → M → Memory D)

/-- The flag budget pays for both its information and its remaining entropy. -/
lemma paid_hidden (n : ℕ) (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    paid P (fun t ↦ flag (x t)) n s w + paid P (fun t ↦ hidden (x t)) n s w ≤
      binary (paid P mass n s w) (paid P (fun t ↦ liveMass (x t)) n s w) := by
  have leaf (t : S) (v : M → ℝ) :
      flag (x t) v + hidden (x t) v = binary (mass t v) (liveMass (x t) v) := by
    rw [flag, step, eq_sub_of_add_eq' (mass_split v (fun i ↦ alive (x t i)))]
    exact sub_add_cancel _ _
  induction n generalizing s w with
  | zero =>
    rw [paid, paid, paid, paid]
    split
    · exact (leaf _ _).le
    · simp [binary]
  | succ n ih =>
    rw [paid, paid, paid, paid]
    split
    · exact (leaf _ _).le
    · have hy := paid_live P x n (P.next s true) _ (hit_nonneg hw (P.channel s))
      have hn := paid_live P x n (P.next s false) _ (miss_nonneg hw (P.channel s))
      rw [add_add_add_comm]
      exact (add_le_add (ih _ _ (hit_nonneg hw _)) (ih _ _ (miss_nonneg hw _))).trans
        (binary_pool hy.1 hy.2 hn.1 hn.2)

variable [Nonempty M]

lemma hidden_cut (n : ℕ) (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hf : IntegrableLength P s w) :
    value P (fun t ↦ flag (x t)) s w + paid P (fun t ↦ hidden (x t)) n s w ≤
      binEntropy (value P (fun t ↦ liveMass (x t)) s w) := by
  have hm := mass_limit P s w hw hf
  have hq := value_limit P _ (live_bound x) s w hw
  have hu := ((continuous_negMulLog.continuousAt.tendsto.comp hq).add
    (continuous_negMulLog.continuousAt.tendsto.comp (hm.sub hq))).sub
    (continuous_negMulLog.continuousAt.tendsto.comp hm)
  have hv := (value_limit P _ (flag_bound x) s w hw).add_const
    (paid P (fun t ↦ hidden (x t)) n s w)
  have he := le_of_tendsto_of_tendsto hv hu ((eventually_ge_atTop n).mono fun k hk ↦
    (add_le_add le_rfl (paid_mono P (fun t ↦ hidden (x t))
      (fun t v h ↦ hidden_nonneg _ _ h) s w hw hk)).trans (paid_hidden P x k s w hw))
  simpa only [mass, hn, negMulLog_one, sub_zero,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub] using he

/-! ## B. Support through an optimal transcript -/

variable [DecidableEq D] {J R : Type} [Fintype J] [Fintype R]
    (a b : Prob) (stop : List Bool → Bool) (probe : List Bool → Probe D)
    (model : List Bool → M → IntervalData D J R)

local notation "Q" => retained a b stop probe model

lemma support_next (s : Bank D M) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 < w i → 0 < (alive (s.2 i) : ℝ))
    (he : step w ((Q).channel s) = (∑ i, w i) * capacity a b)
    (y : Bool) (i : M) (hi : 0 < w i * (likelihood ((Q).channel s i) y : ℝ)) :
    0 < (alive (((Q).next s y).2 i) : ℝ) := by
  let A := probe s.1
  let z := priorSpin model s
  have h₁ := pos_of_mul_pos_left hi (likelihood ((Q).channel s i) y).2.1
  have h₂ := pos_of_mul_pos_right hi (hw i)
  have hh := optimal_raw w hw a b (fun j ↦ raw A (z j)) he i h₁
  have hp : 0 < (Receptor.mix (raw A (z i)) (likelihood a y) (likelihood b y) : ℝ) := by
    rw [← report_law]
    exact h₂
  change 0 < (alive (condition A (z i) (likelihood a y) (likelihood b y)) : ℝ)
  rw [condition_alive _ _ _ _ (hh.imp_left (fun h ↦ congrArg (fun r ↦ likelihood r y) h)) hp]
  exact advance_pos (model s.1 i).hermitian _ _ (model s.1 i).nonneg _ (hx i h₁)

lemma report_optimal (s : Bank D M) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : (Q).done s ≠ true) (n : ℕ)
    (he : length (cut Q (n + 1) s) w * capacity a b ≤ information (cut Q (n + 1) s) w) :
    step w ((Q).channel s) = (∑ i, w i) * capacity a b ∧
    ∀ y : Bool,
      let v := fun i ↦ w i * (likelihood ((Q).channel s i) y : ℝ)
      length (cut Q n ((Q).next s y)) v * capacity a b ≤
        information (cut Q n ((Q).next s y)) v := by
  have hc : Feedback.Calibrated Q a b :=
    fun t ↦ ⟨fun i ↦ raw (probe t.1) (priorSpin model t i), rfl⟩
  have hs : step w ((Q).channel s) ≤ (∑ i, w i) * capacity a b :=
    step_le a b w hw (fun i ↦ raw (probe s.1) (priorSpin model s i))
  have hy := adaptive_le _ (cut_within Q hc n ((Q).next s true)) _ (hit_nonneg hw ((Q).channel s))
  have hn := adaptive_le _ (cut_within Q hc n ((Q).next s false)) _ (miss_nonneg hw ((Q).channel s))
  rw [cut, ite_eq_right h, length, chain] at he
  refine ⟨hs.antisymm (by linarith only [he, hy, hn]), ?_⟩
  intro y
  cases y
  · change length _ (miss w ((Q).channel s)) * _ ≤ information _ (miss w ((Q).channel s))
    linarith only [he, hy, hs]
  · change length _ (hit w ((Q).channel s)) * _ ≤ information _ (hit w ((Q).channel s))
    linarith only [he, hn, hs]

omit [Nonempty M] [DecidableEq D] in
lemma paid_hidden_nonneg (n : ℕ) (s : S) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ paid P (fun t ↦ hidden (x t)) n s w := by
  refine le_trans ?_ (paid_mono P _ (fun t v h ↦ hidden_nonneg _ _ h) s w hw (Nat.zero_le n))
  simp only [paid]
  split
  · exact hidden_nonneg _ _ hw
  · exact le_rfl

/-- If both finite-cut deficits vanish, every completed history has full
surviving trace on its posterior support. -/
lemma exact_cut_live (n : ℕ) (s : Bank D M) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 < w i → 0 < (alive (s.2 i) : ℝ))
    (he : length (cut Q n s) w * capacity a b ≤ information (cut Q n s) w)
    (hz : paid Q (fun t ↦ hidden t.2) n s w ≤ 0) :
    paid Q (fun t ↦ liveMass t.2) n s w = paid Q mass n s w := by
  induction n generalizing s w with
  | zero =>
    rw [paid] at hz
    rw [paid, paid]
    by_cases h : (Q).done s = true
    · rw [ite_eq_left h] at hz
      rw [ite_eq_left h, ite_eq_left h]
      exact live_of_hidden_zero _ _ hw hx hz
    · rw [ite_eq_right h, ite_eq_right h]
  | succ n ih =>
    rw [paid] at hz
    rw [paid, paid]
    by_cases h : (Q).done s = true
    · rw [ite_eq_left h] at hz
      rw [ite_eq_left h, ite_eq_left h]
      exact live_of_hidden_zero _ _ hw hx hz
    rw [ite_eq_right h] at hz
    rw [ite_eq_right h, ite_eq_right h]
    obtain ⟨hs, hc⟩ := report_optimal a b stop probe model s w hw h n he
    have hp := support_next a b stop probe model s w hw hx hs
    have hy := hit_nonneg hw ((Q).channel s)
    have hn := miss_nonneg hw ((Q).channel s)
    have hb := paid_hidden_nonneg Q Prod.snd n ((Q).next s true) _ hy
    have hd := paid_hidden_nonneg Q Prod.snd n ((Q).next s false) _ hn
    exact congrArg₂ (· + ·) (ih _ _ hy (hp true) (hc true) (by linarith only [hz, hd]))
      (ih _ _ hn (hp false) (hc false) (by linarith only [hz, hb]))

/-! ## C. Strictness with actual loss -/

variable [Nonempty D]

/-- In a retained network starting with live support, exact equality
in the survival envelope forces total terminal survival. -/
lemma equality_forces_live (s : Bank D M) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hx : ∀ i, 0 < w i → 0 < (alive (s.2 i) : ℝ))
    (hf : IntegrableLength Q s w)
    (he : let q := value Q (fun t ↦ liveMass t.2) s w
          meanLength Q s w * capacity a b + binEntropy q + q * log (Fintype.card D) ≤
            joint Q Prod.snd s w) :
    value Q (fun t ↦ liveMass t.2) s w = 1 := by
  have hc : Feedback.Calibrated Q a b :=
    fun t ↦ ⟨fun i ↦ raw (probe t.1) (priorSpin model t i), rfl⟩
  have ht := unbounded_le Q hc s w hw hf
  have hb := flag_envelope Q Prod.snd s w hw hn hf
  have hs := (sandwich_bound Q Prod.snd s w hw).2
  dsimp only at he
  have hl := mass_limit Q s w hw hf
  rw [mass, hn] at hl
  apply tendsto_nhds_unique (value_limit Q _ (live_bound Prod.snd) s w hw)
  refine hl.congr fun n ↦ (exact_cut_live a b stop probe model n s w hw hx ?_ ?_).symm
  · linarith only [he, hb, hs, tail_bound Q hc s w hw hf n]
  · linarith only [he, ht, hs, hidden_cut Q Prod.snd n s w hw hn hf]

/-- A positive limit of chemical loss excludes the abstract equality
construction for any Hamiltonians, internal jumps and adaptive probes. -/
lemma strict_recombination (s : Bank D M) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hx : ∀ i, 0 < w i → 0 < (alive (s.2 i) : ℝ))
    (hf : IntegrableLength Q s w) {loss : ℝ} (hp : 0 < loss)
    (hl : Tendsto (fun n ↦ absorbed a b stop probe model n s w) atTop (𝓝 loss)) :
    let q := value Q (fun t ↦ liveMass t.2) s w
    joint Q Prod.snd s w < meanLength Q s w * capacity a b +
      binEntropy q + q * log (Fintype.card D) := by
  apply lt_of_not_ge
  intro h
  have hq := equality_forces_live a b stop probe model s w hw hn hx hf h
  have he := tendsto_nhds_unique hl (absorbed_limit a b stop probe model s w hw hf)
  rw [hq] at he
  linarith only [he, hp, live_le s.2 w hw, hn]

/-- Even one lossy initial interval suffices, whatever probes or controls
are chosen later. This test does not require evaluating the infinite tail. -/
lemma strict_first (s : Bank D M) (w : M → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : ∑ i, w i = 1) (hx : ∀ i, 0 < w i → 0 < (alive (s.2 i) : ℝ))
    (hf : IntegrableLength Q s w) (hs : (Q).done s ≠ true)
    (hp : 0 < intervalLoss model s w) :
    let q := value Q (fun t ↦ liveMass t.2) s w
    joint Q Prod.snd s w < meanLength Q s w * capacity a b +
      binEntropy q + q * log (Fintype.card D) := by
  have hl := absorbed_limit a b stop probe model s w hw hf
  refine strict_recombination a b stop probe model s w hw hn hx hf (hp.trans_le ?_) hl
  apply ge_of_tendsto hl
  filter_upwards [eventually_ge_atTop 1] with n hn'
  cases n with
  | zero => omega
  | succ n =>
    simp only [absorbed, hs, ↓reduceIte]
    exact le_add_of_nonneg_right (add_nonneg
      (absorbed_nonneg _ _ _ _ _ n _ _ (hit_nonneg hw _))
      (absorbed_nonneg _ _ _ _ _ n _ _ (miss_nonneg hw _)))

end GuessTrial.OpenSpin.Holevo

end
