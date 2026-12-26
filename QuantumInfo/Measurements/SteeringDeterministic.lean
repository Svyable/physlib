/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringRational
import Mathlib.Tactic.Module

/-!
# The cost of deterministic postprocessing

The six-label threshold changes when every label has to specify all three bits.

## i. Overview

At high visibility six labels must realize six distinct mixed sign patterns.
At each such deterministic label exactly one pair of settings agrees.
Each agreement probability pays for half the length of the corresponding
sum of observables. Three antipodal pairs attain the resulting bound.

## ii. Key results

- `Steering.agreement_cost` lower bounds the probability of equal reports.
- `Steering.deterministic_iff` computes the six-label visibility in radicals.
- `Steering.randomization_advantage` separates the two notions of label cost.

## iii. Table of contents

- A. Agreement probabilities
- B. Mandatory patterns
- C. A deterministic construction
- D. Sharp separation

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {I : Type} [Fintype I] {A B C : HermitianMat Qubit ℂ} {v : ℝ}

/-! ## A. Agreement probabilities -/

/-- A common parent with three fixed bit functions on at most six labels. -/
def BitSix (A B C : HermitianMat Qubit ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ 6 ∧
    ∃ (e : MEnsemble Qubit I) (r s t : I → Bool),
      response e (bitLaw r) = noisy A 1 ∧ response e (bitLaw s) = noisy B 1 ∧
        response e (bitLaw t) = noisy C 1

/-- Sum of the blocks routed to one bit. -/
def routed (G : I → HermitianMat Qubit ℂ) (r : I → Bool) (b : Bool) :=
  ∑ i, if r i = b then G i else 0

lemma bit_response (e : MEnsemble Qubit I) (r : I → Bool) (b : Bool) :
    response e (bitLaw r) b = routed (generatorBlock e) r b := by
  rw [response_as_sum, routed]
  exact Finset.sum_congr rfl fun i _ => by
    rw [bitLaw, ProbDistribution.constant_def']
    split <;> simp

/-- Joint probability of equal deterministic reports. -/
def agreement (e : MEnsemble Qubit I) (r s : I → Bool) : ℝ :=
  ∑ i, if r i = s i then (generatorBlock e i).trace else 0

lemma agreement_cost (e : MEnsemble Qubit I) (r s : I → Bool)
    (hr : response e (bitLaw r) = noisy A 1) (hs : response e (bitLaw s) = noisy B 1)
    (ht : (A+B).trace = 0) : radial (A+B) ≤ 2 * agreement e r s := by
  let J (b : Bool) (i : I) := if r i = b ∧ s i = b then generatorBlock e i else 0
  have hp (b : Bool) : 0 ≤ ∑ i, J b i := by
    apply Finset.sum_nonneg
    intro i _
    unfold J
    split
    · exact smul_nonneg (e.distr i).2.1 (e.states i).nonneg
    · exact le_rfl
  have hd : (∑ i, J true i) - ∑ i, J false i = (1/4 : ℝ) • (A+B) := by
    calc
      _ = response e (bitLaw r) true - response e (bitLaw s) false := by
        rw [bit_response, bit_response, routed, routed, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases h : r i <;> cases g : s i <;> simp [J, h, g]
      _ = _ := by rw [hr, hs]; simp [noisy, signedCoord]; module
  have he : (∑ i, J true i).trace + (∑ i, J false i).trace = agreement e r s := by
    rw [HermitianMat.trace_sum, HermitianMat.trace_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : r i <;> cases g : s i <;> simp [J, h, g]
  rw [← he]
  exact difference_cost (radial_length ht) (hp true) (hp false) hd

/-! ## B. Mandatory patterns -/

lemma bit_pattern (r : I → Bool) (i : I) : bias (bitLaw r i) = spin (r i) := by
  unfold bias bitLaw
  cases r i <;> norm_num [ProbDistribution.constant_def', spin]

lemma mixed_agreement (P : Triad) (hv : 984/1000 ≤ v) (hi : Fintype.card I ≤ 6)
    (e : MEnsemble Qubit I) (r s t : I → Bool)
    (hr : response e (bitLaw r) = noisy (v • testA P) 1)
    (hs : response e (bitLaw s) = noisy (v • testB P) 1)
    (ht : response e (bitLaw t) = noisy (v • testC P) 1) :
    agreement e r s + agreement e r t + agreement e s t = 1 := by
  let tag := fun i => patternId (spin (r i)) (spin (s i)) (spin (t i))
  have hw := pattern_hits P e _ _ _ hr hs ht
  simp only [bit_pattern] at hw
  have he : ({1, 2, 3, 4, 5, 6} : Finset ℕ) = Finset.univ.image tag :=
    Finset.eq_of_subset_of_card_le (mixed_required hw hv)
      (Finset.card_image_le.trans (Finset.card_univ.trans_le (hi.trans (by decide))))
  have hu : ∑ i, (generatorBlock e i).trace = 1 := by
    rw [← HermitianMat.trace_sum, ← response_total e (bitLaw r), hr,
      ← Fintype.sum_bool (noisy _ 1), noisy_total, MState.tr]
  rw [← hu, agreement, agreement, agreement, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm := Finset.mem_image_of_mem tag (Finset.mem_univ i)
  rw [← he] at hm
  unfold tag at hm
  cases h : r i <;> cases g : s i <;> cases j : t i <;>
    norm_num [h, g, j, patternId, spin] at hm ⊢

lemma bit_sum_bound (P : Triad) (hv : 984/1000 ≤ v)
    (h : BitSix (v • testA P) (v • testB P) (v • testC P)) :
    radial (v • testA P + v • testB P) + radial (v • testA P + v • testC P) +
      radial (v • testB P + v • testC P) ≤ 2 := by
  obtain ⟨I, inst, hi, e, r, s, t, hr, hs, ht⟩ := h
  have ha : (v • testA P).trace = 0 := by simp [testA, HermitianMat.trace_smul, axis_trace]
  have hb : (v • testB P).trace = 0 := by simp [testB, HermitianMat.trace_smul, axis_trace]
  have hc : (v • testC P).trace = 0 := by simp [testC, HermitianMat.trace_smul, axis_trace]
  have hab := agreement_cost e r s hr hs (by simp [HermitianMat.trace_add, ha, hb])
  have hac := agreement_cost e r t hr ht (by simp [HermitianMat.trace_add, ha, hc])
  have hbc := agreement_cost e s t hs ht (by simp [HermitianMat.trace_add, hb, hc])
  linarith only [hab, hac, hbc, mixed_agreement P hv hi e r s t hr hs ht]

/-! ## C. A deterministic construction -/

lemma routed_six (G H : Fin 3 → HermitianMat Qubit ℂ) (b : Fin 3 → Bool) :
    routed (sixBlocks G H) (fun i => decide (i.1 = b i.2)) true =
      ∑ i, if b i then G i else H i := by
  rw [routed, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : b i <;> simp [sixBlocks, h]

lemma bit_of_blocks (hi : Fintype.card I ≤ 6) (G : I → HermitianMat Qubit ℂ)
    (hg : ∀ i, 0 ≤ G i) (hu : ∑ i, G i = (MState.uniform : MState Qubit).M)
    (ha : ∃ r, routed G r true = noisy A 1 true) (hb : ∃ s, routed G s true = noisy B 1 true)
    (hc : ∃ t, routed G t true = noisy C 1 true) : BitSix A B C := by
  have hw : ∑ i, (G i).trace = 1 := by rw [← HermitianMat.trace_sum, hu, MState.tr]
  let e : MEnsemble Qubit I := ⟨fun i => blockState (G i) (hg i),
    ProbDistribution.mk' (fun i => (G i).trace) (fun i => HermitianMat.trace_nonneg (hg i)) hw⟩
  have he : generatorBlock e = G := funext fun i => blockState_spec (G i) (hg i)
  have aux (T : HermitianMat Qubit ℂ) (r : I → Bool) (h : routed G r true = noisy T 1 true) :
      response e (bitLaw r) = noisy T 1 := by
    have ht : response e (bitLaw r) true = noisy T 1 true := by rw [bit_response, he, h]
    funext b
    cases b
    · have hs := response_total e (bitLaw r)
      rw [ht, he, hu, ← noisy_total T 1, Fintype.sum_bool] at hs
      exact add_left_cancel hs
    · exact ht
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hb
  obtain ⟨t, ht⟩ := hc
  exact ⟨I, inferInstance, hi, e, r, s, t, aux _ _ hr, aux _ _ hs, aux _ _ ht⟩

lemma bit_from_pairs {r s t : ℝ} (hu : r + s + t = 2)
    (ha : InRadius (B + C) r) (hb : InRadius (A + C) s) (hc : InRadius (A + B) t) :
    BitSix A B C := by
  let U := (1 : HermitianMat Qubit ℂ)
  let G := ![(1/8 : ℝ) • (r • U + (B + C)), (1/8 : ℝ) • (s • U + (A + C)),
    (1/8 : ℝ) • (t • U + (A + B))]
  let H := ![(1/8 : ℝ) • (r • U - (B + C)), (1/8 : ℝ) • (s • U - (A + C)),
    (1/8 : ℝ) • (t • U - (A + B))]
  have h8 : (0 : ℝ) ≤ 1/8 := by norm_num
  have ht : t = 2 - r - s := by linarith
  refine bit_of_blocks (by simp : Fintype.card (Bool × Fin 3) ≤ 6) (sixBlocks G H) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, i⟩
    cases d <;> fin_cases i
    · exact smul_nonneg h8 ha.2
    · exact smul_nonneg h8 hb.2
    · exact smul_nonneg h8 hc.2
    · exact smul_nonneg h8 ha.1
    · exact smul_nonneg h8 hb.1
    · exact smul_nonneg h8 hc.1
  · rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [sixBlocks, Fin.sum_univ_three, G, H, U, ht, CPTPMap.uniform_matrix, Qubit]
    module
  · refine ⟨_, (routed_six G H ![false, true, true]).trans ?_⟩
    simp [Fin.sum_univ_three, G, H, U, ht, noisy, signedCoord]
    module
  · refine ⟨_, (routed_six G H ![true, false, true]).trans ?_⟩
    simp [Fin.sum_univ_three, G, H, U, ht, noisy, signedCoord]
    module
  · refine ⟨_, (routed_six G H ![true, true, false]).trans ?_⟩
    simp [Fin.sum_univ_three, G, H, U, ht, noisy, signedCoord]
    module

/-! ## D. Sharp separation -/

/-- Retained visibility when six deterministic labels first suffice. -/
def bitVisibility : ℝ := 24 / (2 * Real.sqrt 61 + Real.sqrt 76)

lemma bit_window : bitVisibility ∈ Set.Ioo (986/1000 : ℝ) (987/1000) := by
  have h61 : Real.sqrt 61 ∈ Set.Ioo (78102/10000 : ℝ) (78103/10000) := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 61)
    constructor <;> nlinarith [Real.sqrt_nonneg 61]
  have h76 : Real.sqrt 76 ∈ Set.Ioo (87177/10000 : ℝ) (87178/10000) := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 76)
    constructor <;> nlinarith [Real.sqrt_nonneg 76]
  constructor
  · rw [bitVisibility, lt_div_iff₀ (by positivity)]
    linarith [h61.2, h76.2]
  · rw [bitVisibility, div_lt_iff₀ (by positivity)]
    linarith [h61.1, h76.1]

lemma pair_lengths (P : Triad) (hv : 0 ≤ v) :
    radial (v • testA P + v • testB P) = v * Real.sqrt 76 / 12 ∧
    radial (v • testA P + v • testC P) = v * Real.sqrt 61 / 12 ∧
    radial (v • testB P + v • testC P) = v * Real.sqrt 61 / 12 := by
  have hab := test_length P v v 0
  have hac := test_length P v 0 v
  have hbc := test_length P 0 v v
  rw [zero_smul, add_zero] at hab
  rw [zero_smul, add_zero] at hac
  rw [zero_smul, zero_add] at hbc
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply (sq_eq_sq₀ (by unfold radial; positivity) (by positivity)).mp
    first | rw [hab] | rw [hac] | rw [hbc]
    rw [div_pow (v * _) 12, mul_pow v (Real.sqrt _), Real.sq_sqrt (by norm_num)]
    ring

lemma deterministic_iff (P : Triad) (hv : 0 ≤ v) :
    BitSix (v • testA P) (v • testB P) (v • testC P) ↔ v ≤ bitVisibility := by
  obtain ⟨hab, hac, hbc⟩ := pair_lengths P hv
  constructor
  · intro h
    rcases le_total v (984/1000) with hu | hu
    · exact hu.trans (by linarith [bit_window.1])
    have hs := bit_sum_bound P hu h
    rw [hab, hac, hbc] at hs
    rw [bitVisibility, le_div_iff₀ (by positivity)]
    linarith
  · intro h
    rw [bitVisibility, le_div_iff₀ (by positivity)] at h
    let a := v * Real.sqrt 61 / 12
    have he : v * Real.sqrt 76 / 12 ≤ 2 - a - a := by unfold a; linarith
    refine bit_from_pairs (by ring : a + a + (2 - a - a) = 2) ?_ ?_ ?_
    all_goals
      apply radius_sq
      · simp [HermitianMat.trace_add, HermitianMat.trace_smul, testA, testB, testC, axis_trace]
    · unfold a; positivity
    · rw [hbc]
    · unfold a; positivity
    · rw [hac]
    · exact le_trans (by positivity) he
    · rw [hab]
      exact pow_le_pow_left₀ (by positivity) he 2

/-- An interval where six labels are optimal and every realization needs randomization. -/
lemma randomization_advantage (P : Triad) (hv : v ∈ Set.Ioc bitVisibility (989642/1000000)) :
    AtCount P (1-v) 6 ∧ ¬ BitSix (v • testA P) (v • testB P) (v • testC P) := by
  have hp : 0 < v := by linarith [hv.1, bit_window.1]
  have hn : 1-v ∈ Set.Ico (0 : ℝ) 1 := by constructor <;> linarith [hv.2]
  refine ⟨(label_staircase P hn).2.1.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith [(rational_windows P).1.2, hv.2]
  · linarith [(rational_windows P).2.1.1, hv.1, bit_window.1]
  · rw [deterministic_iff P hp.le]
    exact hv.1.not_ge

end Steering
