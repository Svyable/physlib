/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringResidual

/-!
# High-visibility stochastic models

Three rational certificates improve the passing endpoints of the oblique example.

## i. Overview

The entries are subnormalized Bloch coordinates. Direct rational arithmetic verifies
positivity, balance and all twelve response coordinates. At six labels only one
bias is strictly inside the signed interval. Each endpoint also beats the known
exclusion bound for the next smaller budget.

## ii. Key results

- `Steering.rational_windows` bounds all three critical fractions.
- `Steering.rational_minima` establishes minimality at each certificate.

## iii. Table of contents

- A. Six labels
- B. Five labels
- C. Four labels
- D. Transition bounds

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

/-! ## A. Six labels -/

/-- Weighted coordinates at visibility `989642/1000000`. -/
def trialSix : BlochList 6 where
  p := ![1804827/10000000, 17983030505113/100000000000000,
      13968699494887/100000000000000, 1798303/10000000,
      139687/1000000, 1804827/10000000]
  x := fun i => (989642/1000000) * ![-7339099/60000000, -75149008438681/600000000000000,
      -17153333853773/200000000000000, 8539/78125,
      1927049/20000000, 7660901/60000000] i
  y := fun i => (989642/1000000) * ![-7339109/60000000, 21859789773043/200000000000000,
      57811720680871/600000000000000, -3757439/30000000,
      -5146013/60000000, 7660891/60000000] i
  z := fun i => (989642/1000000) * ![3465373/60000000, -44033436531313/600000000000000,
      34379706531313/600000000000000, -366947/5000000,
      1145997/20000000, -1534627/60000000] i

lemma trialSix_fit :
    TrialFit trialSix ![-1, -1, -1, 1, 1, 1] ![-1, 1, 1, -1, -1, 1]
      ![1, -1, 1, -1, 1, -2775781/5000000] (989642/1000000) 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals first
    | intro i; fin_cases i <;> norm_num [trialSix]
    | norm_num [momentSum, Fin.sum_univ_succ, trialSix]

/-! ## B. Five labels -/

/-- Weighted coordinates at visibility `938936/1000000`. -/
def trialFive : BlochList 5 where
  p := ![1097611/5126646, 667558759817/6408307500000,
      732856/2563323, 732856/2563323, 274821/2500000]
  x := fun i => (938936/1000000) * ![-12808447/92279628, 14817045654797/230699070000000,
      -17951429/92279628, 5124604/23069907, 469729/10000000] i
  y := fun i => (938936/1000000) * ![-457444/3295701, 4233457822777/65914020000000,
      2928343/13182804, -641123/3295701, 2818369/60000000] i
  z := fun i => (938936/1000000) * ![21414773/184559256, -58789530677231/922796280000000,
      -3431201/46139814, -3431201/46139814,
      11568799/120000000] i

lemma trialFive_fit :
    TrialFit trialFive ![-1, 1, -1, 1, 1] ![-1, 1, 1, -1, 1]
      ![1, -1, -480623/1250000, -768997/2000000, 1] (938936/1000000) 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals first
    | intro i; fin_cases i <;> norm_num [trialFive]
    | norm_num [momentSum, Fin.sum_univ_succ, trialFive]

/-! ## C. Four labels -/

/-- Weighted coordinates at visibility `8901648/10000000`. -/
def trialFour : BlochList 4 where
  p := ![3517426158246/19376310543361,
      12341458226869/38752621086722,
      8829088143361/38752621086722,
      5273611200000/19376310543361]
  x := fun i => (8901648/10000000) * ![1898375772164/19376310543361,
      13681183226869/58128931630083,
      -6127003543361/58128931630083,
      -13249307000000/58128931630083] i
  y := fun i => (8901648/10000000) * ![3413762306959/19376310543361,
      -60341458226869/232515726520332,
      45109650543361/232515726520332,
      -2144445000000/19376310543361] i
  z := fun i => (8901648/10000000) * ![3581011920877/116257863260166,
      -33700358226869/465031453040664,
      -60200545456639/465031453040664,
      9947107000000/58128931630083] i

lemma trialFour_fit :
    TrialFit trialFour ![1, 1, -1, -1] ![1, -1, 1, -133589/400000]
      ![3143521/10000000, -796007/2500000, -1, 1] (8901648/10000000) 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals first
    | intro i; fin_cases i <;> norm_num [trialFour]
    | norm_num [momentSum, Fin.sum_univ_succ, trialFour]

/-! ## D. Transition bounds -/

lemma rational_windows (P : Triad) :
    noiseCut P 6 ∈ Set.Ioc (6/1000 : ℝ) (10358/1000000) ∧
    noiseCut P 5 ∈ Set.Ioc (16/1000 : ℝ) (61064/1000000) ∧
    noiseCut P 4 ∈ Set.Ioc (70/1000 : ℝ) (1098352/10000000) := by
  obtain ⟨h6, h5, h4⟩ := transition_boxes P
  refine ⟨⟨h6.1, ?_⟩, ⟨h5.1, ?_⟩, ⟨h4.1, ?_⟩⟩ <;> unfold noiseCut
  · linarith only [repair_bound P (by decide) trialSix_fit le_rfl (by norm_num)]
  · linarith only [repair_bound P (by decide) trialFive_fit le_rfl (by norm_num)]
  · linarith only [repair_bound P (by decide) trialFour_fit le_rfl (by norm_num)]

lemma rational_minima (P : Triad) :
    AtCount P (10358/1000000) 6 ∧ AtCount P (61064/1000000) 5 ∧
      AtCount P (1098352/10000000) 4 := by
  obtain ⟨h6, h5, h4⟩ := rational_windows P
  refine ⟨(label_staircase P (by constructor <;> norm_num)).2.1.mpr ⟨h6.2, ?_⟩,
    (label_staircase P (by constructor <;> norm_num)).2.2.1.mpr ⟨h5.2, ?_⟩,
    (label_staircase P (by constructor <;> norm_num)).2.2.2.mpr h4.2⟩
  · linarith [h5.1]
  · linarith [h4.1]

end Steering
