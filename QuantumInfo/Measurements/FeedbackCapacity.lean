/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.FeedbackInformation

/-!
# Sharp capacity of a binary feedback experiment

Independent input bits achieve the full information budget even under early stopping.

## i. Overview

The message is a finite string of independent bits with an optimizing prior.
A reading selects one of two endpoint channels according to its own bit.
Output feedback can stop the code on any observed prefix. Remaining bits
still have the optimizing bias, so each reached node earns the same
conditional mutual information. The capacity is in nats per reading.
This is a finite-horizon mutual information result. No assertion about
decoding error, unrestricted stopping times or arbitrary channels with memory is needed.

## ii. Key results

- `stopped_eq` proves that pruning at any observed prefix preserves equality.
- `sharp` gives a single endpoint code for every stopping rule at a fixed horizon.
- `fixed_le` bounds every feedback code of the same depth, allowing mixed inputs.

## iii. Table of contents

- A. Equality under stopping
- B. Independent message coordinates
- C. Sharp feedback theorem

## iv. References

The converse and entropy convention come from `QuantumInfo.Measurements.FeedbackInformation`.
The optimizing one-use prior comes from `QuantumInfo.Measurements.BinarySensorCapacity`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.BinaryChannel.Feedback

open Real

/-! ## A. Equality under stopping -/

variable {M : Type*} [Fintype M]

/-- Every node delivers the full information budget of its reach probability.
This property is preserved when observations stop early. -/
def Saturates (c : ℝ) : Tree M → (M → ℝ) → Prop
  | .stop, _ => True
  | .ask p y n, w => step w p = (∑ i, w i) * c ∧
      Saturates c y (hit w p) ∧ Saturates c n (miss w p)

/-- End the experiment at the first selected transcript. The newest outcome
is at the front of the history. -/
def prune (stop : List Bool → Bool) : Tree M → List Bool → Tree M
  | .stop, _ => .stop
  | .ask p y n, h => if stop h then .stop else
      .ask p (prune stop y (true :: h)) (prune stop n (false :: h))

lemma stopped_eq {c : ℝ} {t : Tree M} {w : M → ℝ} (ht : Saturates c t w)
    (stop : List Bool → Bool) (h : List Bool) :
    information (prune stop t h) w = length (prune stop t h) w * c := by
  induction t generalizing w h with
  | stop => simp [prune, information, residual, length]
  | ask p y n hy hn =>
    obtain ⟨hs, hu, hv⟩ := ht
    rw [prune]
    split
    · simp [information, residual, length]
    · rw [chain, length, hs, hy hu, hn hv, add_mul, add_mul]

/-- Every complete path uses exactly the given number of observations. -/
def Depth : Tree M → ℕ → Prop
  | .stop, n => n = 0
  | .ask _ _ _, 0 => False
  | .ask _ y n, k + 1 => Depth y k ∧ Depth n k

lemma full_length {t : Tree M} {k : ℕ} (h : Depth t k) (w : M → ℝ) :
    length t w = (∑ i, w i) * k := by
  induction t generalizing w k with
  | stop =>
    change k = 0 at h
    simp [length, h]
  | ask p y n hy hn =>
    cases k with
    | zero => exact False.elim h
    | succ k =>
      rw [length, hy h.1, hn h.2, add_assoc, ← add_mul, mass_split, Nat.cast_succ]
      ring

/-! ## B. Independent message coordinates -/

/-- Product of two mass functions, allowing arbitrary branch weights. -/
def joint {B : Type*} (c : B → ℝ) (w : M → ℝ) (x : B × M) : ℝ := c x.1 * w x.2

lemma joint_sum {B : Type*} [Fintype B] (c : B → ℝ) (w : M → ℝ) :
    ∑ x, joint c w x = (∑ i, c i) * ∑ j, w j := by
  rw [Fintype.sum_prod_type]
  simp only [joint, ← Finset.mul_sum, ← Finset.sum_mul]

/-- A continuation reading only later message coordinates. -/
def tailTree : Tree M → Tree (Bool × M)
  | .stop => .stop
  | .ask p y n => .ask (fun x ↦ p x.2) (tailTree y) (tailTree n)

lemma tail_step (c : Bool → ℝ) (w : M → ℝ) (p : M → Prob) :
    step (joint c w) (fun x ↦ p x.2) = (∑ i, c i) * step w p := by
  rw [← step_scale, step, step, joint_sum, ← Finset.mul_sum]
  have hm (f : M → ℝ) :
      (∑ x : Bool × M, joint c w x * f x.2) = ∑ i, ((∑ j, c j) * w i) * f i := by
    simp only [Fintype.sum_prod_type, joint, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [show hit (joint c w) (fun x ↦ p x.2) = fun x ↦ joint c w x * (p x.2 : ℝ) from rfl,
    hm (fun i ↦ (p i : ℝ))]
  unfold miss
  rw [hm (fun i ↦ 1 - (p i : ℝ)), hm (fun i ↦ binEntropy (p i : ℝ))]
  rfl

lemma tail_saturates {t : Tree M} {w : M → ℝ} {C : ℝ} (h : Saturates C t w)
    (c : Bool → ℝ) : Saturates C (tailTree t) (joint c w) := by
  induction t generalizing w with
  | stop => exact True.intro
  | ask p y n hy hn =>
    obtain ⟨he, hl, hr⟩ := h
    rw [tailTree, Saturates, tail_step, he, joint_sum, mul_assoc]
    refine ⟨rfl, ?_, ?_⟩
    · have hx : hit (joint c w) (fun x ↦ p x.2) = joint c (hit w p) := by
        funext i
        exact mul_assoc _ _ _
      rw [hx]
      exact hy hl
    · have hx : miss (joint c w) (fun x ↦ p x.2) = joint c (miss w p) := by
        funext i
        exact mul_assoc _ _ _
      rw [hx]
      exact hn hr

/-- Reading the first bit leaves the distribution of later bits unchanged. -/
lemma head_step (c : Bool → ℝ) (w : M → ℝ) (hw : ∑ i, w i = 1) (p : Bool → Prob) :
    step (joint c w) (fun x ↦ p x.1) = step c p := by
  have hm (f : Bool → ℝ) :
      (∑ x : Bool × M, joint c w x * f x.1) = ∑ i, c i * f i := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [joint, ← Finset.sum_mul, ← Finset.mul_sum, hw, mul_one]
  rw [step, step, joint_sum, hw, mul_one]
  unfold hit miss
  rw [hm (fun i ↦ (p i : ℝ)), hm (fun i ↦ 1 - (p i : ℝ)), hm (fun i ↦ binEntropy (p i : ℝ))]

omit [Fintype M] in
lemma tail_depth {t : Tree M} {k : ℕ} (h : Depth t k) : Depth (tailTree t) k := by
  induction t generalizing k with
  | stop => exact h
  | ask p y n hy hn =>
    cases k with
    | zero => exact False.elim h
    | succ k => exact ⟨hy h.1, hn h.2⟩

omit [Fintype M] in
lemma tail_detect (a b : Prob) (t : Tree M) :
    detect a b (tailTree t) = tailTree (detect a b t) := by
  induction t with
  | stop => rfl
  | ask p y n hy hn => rw [tailTree, detect, detect, tailTree, hy, hn]

/-! ## C. Sharp feedback theorem -/

/-- Deterministically select the first or second channel input with one bit. -/
def bit (i : Bool) : Prob := if i then 1 else 0

lemma optimal_bit (a b : Prob) :
    ∃ μ : ProbDistribution Bool,
      step (fun i ↦ (μ i : ℝ)) (fun i ↦ Receptor.mix (bit i) a b) = capacity a b := by
  obtain ⟨u, hu⟩ := attained a b
  refine ⟨twoPoint false true u, ?_⟩
  rw [step_prior, finiteInfo, twoPoint_mean, twoPoint_mean]
  simpa [bit, Receptor.mix, info] using hu

lemma prepend (a b : Prob) (t : Tree M) (c : Bool → ℝ) (w : M → ℝ)
    (hw : ∑ i, w i = 1) (hc : ∑ i, c i = 1)
    (he : step c (fun i ↦ Receptor.mix (bit i) a b) = capacity a b)
    (ht : Saturates (capacity a b) (detect a b t) w) :
    Saturates (capacity a b) (detect a b (.ask (fun i ↦ bit i.1) (tailTree t) (tailTree t)))
      (joint c w) := by
  let p := fun i ↦ Receptor.mix (bit i) a b
  rw [detect, tail_detect, Saturates]
  change step (joint c w) (fun x ↦ p x.1) = _ ∧ _
  rw [head_step c w hw p, joint_sum, hw, hc, one_mul, one_mul]
  refine ⟨he, ?_, ?_⟩
  · have hx : hit (joint c w) (fun x ↦ p x.1) = joint (hit c p) w := by
      funext x
      exact mul_right_comm _ _ _
    change Saturates _ _ (hit (joint c w) (fun x ↦ p x.1))
    rw [hx]
    exact tail_saturates ht _
  · have hx : miss (joint c w) (fun x ↦ p x.1) = joint (miss c p) w := by
      funext x
      exact mul_right_comm _ _ _
    change Saturates _ _ (miss (joint c w) (fun x ↦ p x.1))
    rw [hx]
    exact tail_saturates ht _

/-- Each query deterministically chooses one of the two specified channel laws. -/
def Endpoints (a b : Prob) : Tree M → Prop
  | .stop => True
  | .ask p y n => (∀ i, p i = a ∨ p i = b) ∧ Endpoints a b y ∧ Endpoints a b n

omit [Fintype M] in
lemma tail_endpoints {a b : Prob} {t : Tree M} (h : Endpoints a b t) :
    Endpoints a b (tailTree t) := by
  induction t with
  | stop => exact True.intro
  | ask p y n hy hn =>
    obtain ⟨he, hl, hr⟩ := h
    exact ⟨fun i ↦ he i.2, hy hl, hn hr⟩

lemma bit_endpoints (a b : Prob) (i : Bool) :
    Receptor.mix (bit i) a b = a ∨ Receptor.mix (bit i) a b = b := by
  cases i
  · left
    apply Subtype.ext
    simp [bit, Receptor.mix]
  · right
    apply Subtype.ext
    simp [bit, Receptor.mix]

/-- Construct a finite message and a depth-`k` experiment by adjoining
independent input bits with the optimizing bias. -/
lemma construct (a b : Prob) (k : ℕ) :
    ∃ (D : Type) (_ : Fintype D) (μ : ProbDistribution D) (t : Tree D),
      Depth (detect a b t) k ∧ Endpoints a b (detect a b t) ∧
        Saturates (capacity a b) (detect a b t) (fun i ↦ (μ i : ℝ)) := by
  induction k with
  | zero =>
    exact ⟨Unit, inferInstance, twoPoint () () 0, .stop, rfl, True.intro, True.intro⟩
  | succ k ih =>
    obtain ⟨D, inst, μ, t, hd, hept, ht⟩ := ih
    obtain ⟨ν, he⟩ := optimal_bit a b
    let ρ : ProbDistribution (Bool × D) := ⟨fun x ↦
      ⟨(ν x.1 : ℝ) * (μ x.2 : ℝ), mul_nonneg (ν x.1).2.1 (μ x.2).2.1,
        (mul_le_of_le_one_right (ν x.1).2.1 (μ x.2).2.2).trans (ν x.1).2.2⟩, by
          change ∑ x, joint (fun i ↦ (ν i : ℝ)) (fun i ↦ (μ i : ℝ)) x = 1
          rw [joint_sum, ν.normalized, μ.normalized, one_mul]⟩
    refine ⟨Bool × D, inferInstance, ρ, .ask (fun i ↦ bit i.1) (tailTree t) (tailTree t),
      ?_, ?_, ?_⟩
    · rw [detect, tail_detect]
      exact ⟨tail_depth hd, tail_depth hd⟩
    · rw [detect, tail_detect]
      exact ⟨fun i ↦ bit_endpoints a b i.1, tail_endpoints hept, tail_endpoints hept⟩
    · have hw : (fun x ↦ (ρ x : ℝ)) = joint (fun i ↦ (ν i : ℝ)) (fun i ↦ (μ i : ℝ)) := rfl
      rw [hw]
      exact prepend a b t (fun i ↦ (ν i : ℝ)) (fun i ↦ (μ i : ℝ))
        μ.normalized ν.normalized he ht

/-- Exact information at any fixed horizon, attained by one code that also
retains equality after every output-dependent early stopping rule. -/
lemma sharp (a b : Prob) (k : ℕ) :
    ∃ (D : Type) (_ : Fintype D) (μ : ProbDistribution D) (t : Tree D),
      Depth t k ∧ Endpoints a b t ∧ Within a b t ∧
      information t (fun i ↦ (μ i : ℝ)) = k * capacity a b ∧
      ∀ stop, information (prune stop t []) (fun i ↦ (μ i : ℝ)) =
        length (prune stop t []) (fun i ↦ (μ i : ℝ)) * capacity a b := by
  obtain ⟨D, inst, μ, t, hd, hept, ht⟩ := construct a b k
  refine ⟨D, inst, μ, detect a b t, hd, hept, detect_within _ _ _, ?_,
    fun stop ↦ stopped_eq ht stop []⟩
  have hn (s : Tree D) (h : List Bool) : prune (fun _ ↦ false) s h = s := by
    induction s generalizing h with
    | stop => rfl
    | ask p y n hy hn => simp [prune, hy, hn]
  have h := stopped_eq ht (fun _ ↦ false) []
  rwa [hn, full_length hd, μ.normalized, one_mul] at h

/-- Fixed-horizon feedback cannot exceed the information attained by `sharp`. -/
lemma fixed_le [Nonempty M] {a b : Prob} (t : Tree M) {k : ℕ} (hd : Depth t k)
    (ht : Within a b t) (μ : ProbDistribution M) :
    information t (fun i ↦ (μ i : ℝ)) ≤ k * capacity a b := by
  have h := adaptive_le t ht (fun i ↦ (μ i : ℝ)) (fun i ↦ (μ i).2.1)
  rwa [full_length hd, μ.normalized, one_mul] at h

end GuessTrial.BinaryChannel.Feedback

end
