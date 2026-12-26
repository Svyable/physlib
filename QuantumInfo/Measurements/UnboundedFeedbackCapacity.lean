/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.RetainedSpinMemory

/-!
# Sharp information bounds without a deterministic deadline

Finite expected length and an unbounded stopping time can coexist at rates
arbitrarily close to the binary sensor capacity.

## i. Overview

Append a geometric continuation to an optimal finite code. Each extra
reading is independent of the message. It adds no information but makes
every deterministic deadline truncate the expectation strictly. If the
continuation probability is r, this costs exactly 1 / (1 - r) extra
readings on average. Taking longer codes dilutes this fixed overhead.

The result is a least universal bound on mutual information per expected
reading over calibrated classical protocols with finite message sets.
The proof uses an admissible interior mixture for the continuation.

## ii. Key results

- `extended_cut` computes information and length at every deadline past the code.
- `extended_limits` computes both limits and proves strict truncation.
- `least_rate` characterizes the optimal coefficient by order.

## iii. Table of contents

- A. Geometric continuation
- B. Strictly unbounded duration
- C. Optimal rate

## iv. References

The finite code comes from `QuantumInfo.Measurements.FeedbackCapacity`.
The converse uses `QuantumInfo.Measurements.UnboundedFeedback`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.BinaryChannel.Feedback

open Filter
open scoped Topology

/-! ## A. Geometric continuation -/

variable {M : Type*} (a b u : Prob)

/-- After the finite code, read the same message-independent channel until
the first negative report. A positive report continues the experiment. -/
def extended : Protocol M (Option (Tree M)) where
  done := Option.isNone
  channel
    | some (.ask p _ _) => fun i ↦ Receptor.mix (p i) a b
    | _ => fun _ ↦ Receptor.mix u a b
  next
    | some (.ask _ y n), z => some (if z then y else n)
    | some .stop, true => some .stop
    | _, _ => none

lemma extended_calibrated : Calibrated (extended (M := M) a b u) a b := by
  rintro (_ | (_ | ⟨p, y, n⟩))
  · exact ⟨fun _ ↦ u, rfl⟩
  · exact ⟨fun _ ↦ u, rfl⟩
  · exact ⟨p, rfl⟩

lemma finished (n : ℕ) : cut (extended (M := M) a b u) n none = .stop := by
  cases n <;> rfl

variable [Fintype M]

lemma constant_step (w : M → ℝ) (p : Prob) : step w (fun _ ↦ p) = 0 := by
  simp only [step, hit, miss, ← Finset.sum_mul, split_entropy]
  ring

/-- Exact deadline identities, for arbitrary incoming message masses. -/
lemma extended_cut (t : Tree M) {k : ℕ} (hd : Depth (detect a b t) k)
    (n : ℕ) (w : M → ℝ) (hr : (Receptor.mix u a b : ℝ) < 1) :
    information (cut (extended a b u) (k + n) (some t)) w = information (detect a b t) w ∧
    length (cut (extended a b u) (k + n) (some t)) w =
      length (detect a b t) w + (∑ i, w i) *
        ((1 - (Receptor.mix u a b : ℝ) ^ n) / (1 - (Receptor.mix u a b : ℝ))) := by
  induction t generalizing k w with
  | stop =>
    change k = 0 at hd
    subst k
    rw [Nat.zero_add, detect]
    induction n generalizing w with
    | zero => simp [cut]
    | succ n ih =>
      let p : M → Prob := fun _ ↦ Receptor.mix u a b
      change information (.ask p (cut (extended a b u) n (some .stop))
        (cut (extended a b u) n none)) w = _ ∧
        length (.ask p (cut (extended a b u) n (some .stop))
          (cut (extended a b u) n none)) w = _
      rw [finished, chain, length, length, (ih (hit w p)).1, (ih (hit w p)).2]
      constructor
      · rw [show step w p = 0 from constant_step _ _]
        simp [information, residual]
      · simp only [length, hit, p, ← Finset.sum_mul, pow_succ]
        have h := sub_ne_zero.mpr hr.ne'
        field_simp
        ring
  | ask p y m hy hm =>
    cases k with
    | zero => exact False.elim hd
    | succ k =>
      rw [Nat.succ_add, cut, detect]
      let q : M → Prob := fun i ↦ Receptor.mix (p i) a b
      have hl := hy hd.1 (hit w q)
      have hr' := hm hd.2 (miss w q)
      change information (.ask q (cut (extended a b u) (k + n) (some y))
        (cut (extended a b u) (k + n) (some m))) w = _ ∧
        length (.ask q (cut (extended a b u) (k + n) (some y))
          (cut (extended a b u) (k + n) (some m))) w = _
      rw [chain, chain, length, length, hl.1, hr'.1, hl.2, hr'.2]
      refine ⟨rfl, ?_⟩
      dsimp only [q]
      linear_combination ((1 - (Receptor.mix u a b : ℝ) ^ n) /
        (1 - (Receptor.mix u a b : ℝ))) * mass_split w (fun i ↦ Receptor.mix (p i) a b)

/-! ## B. Strictly unbounded duration -/

/-- Every finite deadline truncates the expected length strictly. -/
def NoDeadline {S : Type*} (P : Protocol M S) (s : S) (w : M → ℝ) : Prop :=
  ∀ n, length (cut P n s) w < meanLength P s w

lemma extended_limits [Nonempty M] (t : Tree M) {k : ℕ} (hd : Depth (detect a b t) k)
    (w : M → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (h₀ : 0 < (Receptor.mix u a b : ℝ)) (h₁ : (Receptor.mix u a b : ℝ) < 1) :
    IntegrableLength (extended a b u) (some t) w ∧
    NoDeadline (extended a b u) (some t) w ∧
    meanLength (extended a b u) (some t) w = k + 1 / (1 - (Receptor.mix u a b : ℝ)) ∧
    totalInfo (extended a b u) (some t) w = information (detect a b t) w := by
  let r := (Receptor.mix u a b : ℝ)
  let P := extended (M := M) a b u
  have hlen (n : ℕ) : length (cut P (k + n) (some t)) w =
      k + (1 - r ^ n) / (1 - r) := by
    unfold P
    rw [(extended_cut a b u t hd n w h₁).2, full_length hd, hn,
      one_mul, one_mul]
  have hlt (n : ℕ) : length (cut P n (some t)) w < k + 1 / (1 - r) := by
    apply lt_of_le_of_lt (length_mono P (some t) w hw (Nat.le_add_left n k))
    dsimp only
    rw [hlen]
    exact add_lt_add_right (div_lt_div_of_pos_right (sub_lt_self _ (pow_pos h₀ n))
      (sub_pos.mpr h₁)) _
  have hf : IntegrableLength P (some t) w := by
    refine ⟨k + 1 / (1 - r), ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hlt n).le
  have hs : Tendsto (fun n ↦ k + n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_left n k) tendsto_id
  have he : meanLength P (some t) w = k + 1 / (1 - r) := by
    apply tendsto_nhds_unique ((length_limit P (some t) w hw hf).comp hs)
    simp only [Function.comp_def, hlen]
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one h₀.le h₁
    simpa only [sub_zero] using
      (((hp.const_sub 1).div_const (1 - r)).const_add (k : ℝ))
  refine ⟨hf, fun n ↦ (hlt n).trans_eq he.symm, he, ?_⟩
  apply tendsto_nhds_unique ((info_limit P (some t) w hw).comp hs)
  exact tendsto_const_nhds.congr fun n ↦ (extended_cut a b u t hd n w h₁).1.symm

/-! ## C. Optimal rate -/

/-- Every smaller constant fails even when strictly unbounded length is
required. The final geometric phase costs a fixed mean number of readings. -/
lemma no_deadline_sharp (h₀ : 0 < (Receptor.mix u a b : ℝ))
    (h₁ : (Receptor.mix u a b : ℝ) < 1) {c : ℝ} (hc : c < capacity a b) :
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (μ : ProbDistribution D)
      (P : Protocol D (Option (Tree D))) (s : Option (Tree D)),
      Calibrated P a b ∧ IntegrableLength P s (fun i ↦ (μ i : ℝ)) ∧
      NoDeadline P s (fun i ↦ (μ i : ℝ)) ∧
      meanLength P s (fun i ↦ (μ i : ℝ)) * c < totalInfo P s (fun i ↦ (μ i : ℝ)) := by
  obtain ⟨k, hk⟩ := exists_nat_gt
    ((1 / (1 - (Receptor.mix u a b : ℝ)) * c) / (capacity a b - c))
  obtain ⟨D, inst, μ, t, hd, _, ht⟩ := construct a b k
  have : Nonempty D := by
    by_contra! he
    have hn := μ.normalized
    simp at hn
  have hn (s : Tree D) (h : List Bool) : prune (fun _ ↦ false) s h = s := by
    induction s generalizing h with
    | stop => rfl
    | ask p y n hy hn => simp [prune, hy, hn]
  have hi := stopped_eq ht (fun _ ↦ false) []
  rw [hn, full_length hd, μ.normalized, one_mul] at hi
  obtain ⟨hf, hnd, hl, he⟩ := extended_limits a b u t hd (fun i ↦ (μ i : ℝ))
    (fun i ↦ (μ i).2.1) μ.normalized h₀ h₁
  refine ⟨D, inst, inferInstance, μ, extended a b u, some t, extended_calibrated a b u,
    hf, hnd, ?_⟩
  rw [hl, he, hi]
  linarith only [(div_lt_iff₀ (sub_pos.mpr hc)).mp hk]

/-- Capacity is the least uniform coefficient for integrable experiments
that have no deterministic deadline. The continuation channel must admit
a probability strictly between zero and one. -/
lemma least_rate (h₀ : 0 < (Receptor.mix u a b : ℝ))
    (h₁ : (Receptor.mix u a b : ℝ) < 1) :
    IsLeast {c : ℝ | ∀ (D S : Type) [Fintype D] [Nonempty D] (μ : ProbDistribution D)
      (P : Protocol D S) (s : S), Calibrated P a b →
      IntegrableLength P s (fun i ↦ (μ i : ℝ)) → NoDeadline P s (fun i ↦ (μ i : ℝ)) →
      totalInfo P s (fun i ↦ (μ i : ℝ)) ≤ meanLength P s (fun i ↦ (μ i : ℝ)) * c}
      (capacity a b) := by
  constructor
  · intro D S inst ne μ P s hp hf _
    exact unbounded_le P hp s _ (fun i ↦ (μ i).2.1) hf
  · intro c hc
    by_contra! h
    obtain ⟨D, inst, ne, μ, P, s, hp, hf, hnd, hlt⟩ := no_deadline_sharp a b u h₀ h₁ h
    exact hlt.not_ge (hc D _ μ P s hp hf hnd)

end GuessTrial.BinaryChannel.Feedback

end
