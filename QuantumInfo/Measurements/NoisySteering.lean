/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringDisk
import Mathlib.Tactic.Module

/-!
# Sharp visibility threshold for two orthogonal qubit settings

A common finite hidden state model exists exactly on the closed visibility disk.

## i. Overview

The binary assemblages have blocks `(1 ± a Z) / 4` and `(1 ± b X) / 4`.
Here the identity term represents a maximally mixed receiver with fair flags.
The two visibilities scale the ideal Pauli correlations independently.

Inside the disk use two fair hidden bits. Their signs select the Bloch coordinates
of one of four density matrices. The sender reports the first bit on the first
setting and the second bit on the other. Above the boundary the observed
correlations violate the inequality for every common finite hidden ensemble.

## ii. Key results

- `Steering.four_model` explicitly realizes both sets of blocks, including equality.
- `Steering.visibility_disk_iff` gives the exact condition for independent visibilities.
- `Steering.visibility_iff` gives the equal visibility threshold.
- `Steering.noisy_experiment` realizes the test on a maximally entangled pair.

## iii. Table of contents

- A. Noisy binary settings
- B. Four hidden states
- C. Sharp visibility thresholds
- D. A quantum realization

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

/-! ## A. Noisy binary settings -/

/-- Attach the sign of a binary outcome to a real coefficient. -/
def signedCoord (a : ℝ) (s : Bool) : ℝ := if s then a else -a

lemma signed_sq (a : ℝ) (s : Bool) : signedCoord a s ^ 2 = a ^ 2 := by
  cases s <;> simp [signedCoord]

/-- Subnormalized remote state for an unbiased binary axis with visibility `a`. -/
def noisy (T : HermitianMat Qubit ℂ) (a : ℝ) (s : Bool) : HermitianMat Qubit ℂ :=
  (1 / 4 : ℝ) • (1 + signedCoord a s • T)

/-- Visibility is the coefficient of the ideal assemblage in a mixture with white noise. -/
lemma noisy_mix (T : HermitianMat Qubit ℂ) (a : ℝ) (s : Bool) :
    noisy T a s = a • noisy T 1 s + (1 - a) • noisy T 0 s := by
  cases s <;> simp [noisy, signedCoord] <;> module

lemma noisy_total (T : HermitianMat Qubit ℂ) (a : ℝ) :
    ∑ s, noisy T a s = (MState.uniform : MState Qubit).M := by
  rw [Fintype.sum_bool, CPTPMap.uniform_matrix]
  simp [noisy, signedCoord, Qubit]
  module

/-- The same-axis signed correlation reads out the visibility exactly. -/
lemma noisy_corr (T : HermitianMat Qubit ℂ) (ht : T.mat * T.mat = 1) (a : ℝ) :
    corr T (noisy T a) = a := by
  have h : probe T T = 2 := by
    change Inner.inner ℝ T T = 2
    rw [HermitianMat.inner_eq_re_trace, ht]
    simp [Qubit]
  simp only [corr, noisy, signedCoord, Bool.false_eq_true, ↓reduceIte, map_smul,
    map_add, smul_eq_mul, h]
  ring

/-- Any finite common ensemble, even with stochastic responses, forces the disk bound. -/
lemma necessary_disk (P : Axes) {a b : ℝ} {I : Type*} [Fintype I]
    (h : HiddenPair I (noisy P.z a) (noisy P.x b)) : a ^ 2 + b ^ 2 ≤ 1 := by
  have ht := hidden_disk P h
  rwa [noisy_corr P.z P.zz, noisy_corr P.x P.xx] at ht

/-! ## B. Four hidden states -/

/-- The uniform hidden label consists of two signs. The corresponding qubit has the
signed visibilities as its Bloch coordinates. -/
def corners (P : Axes) {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) : MEnsemble Qubit (Bool × Bool) where
  distr := ProbDistribution.uniform
  var i := {
    M := (1 / 2 : ℝ) • plane P (signedCoord a i.1) (signedCoord b i.2)
    nonneg := smul_nonneg (by norm_num) (disk_nonneg P (by rwa [signed_sq, signed_sq]))
    tr := by rw [HermitianMat.trace_smul, plane_trace]; norm_num }

/-- A deterministic report of one of the two hidden bits. -/
def report (f : Bool × Bool → Bool) (i : Bool × Bool) : ProbDistribution Bool :=
  ProbDistribution.constant (f i)

lemma corner_mass (P : Axes) {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1)
    (f : Bool × Bool → Bool) (i : Bool × Bool) (s : Bool) :
    mass (corners P h) (report f) i s = if f i = s then 1 / 4 else 0 := by
  change (ProbDistribution.uniform i : ℝ) * (ProbDistribution.constant (f i) s : ℝ) = _
  rw [ProbDistribution.uniform_def, ProbDistribution.constant_def']
  split <;> norm_num

/-- Sorting by the first bit cancels the second component of the hidden state. -/
lemma report_first (P : Axes) {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) :
    response (corners P h) (report Prod.fst) = noisy P.z a := by
  funext s
  unfold response
  simp only [corner_mass, Fintype.sum_prod_type, Fintype.sum_bool]
  cases s <;> simp [corners, MEnsemble.states, plane, signedCoord, noisy] <;> module

/-- Sorting by the second bit cancels the first component of the hidden state. -/
lemma report_second (P : Axes) {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) :
    response (corners P h) (report Prod.snd) = noisy P.x b := by
  funext s
  unfold response
  simp only [corner_mass, Fintype.sum_prod_type, Fintype.sum_bool]
  cases s <;> simp [corners, MEnsemble.states, plane, signedCoord, noisy] <;> module

/-- Four equally weighted labels with deterministic reporting suffice throughout the disk. -/
lemma four_model (P : Axes) {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) :
    HiddenPair (Bool × Bool) (noisy P.z a) (noisy P.x b) :=
  ⟨corners P h, report Prod.fst, report Prod.snd, report_first P h, report_second P h⟩

/-! ## C. Sharp visibility thresholds -/

/-- The existence of a finite model is equivalent to the closed disk condition. -/
lemma visibility_disk_iff (P : Axes) (a b : ℝ) :
    (∃ (I : Type) (_ : Fintype I), HiddenPair I (noisy P.z a) (noisy P.x b)) ↔
      a ^ 2 + b ^ 2 ≤ 1 := by
  constructor
  · rintro ⟨I, inst, h⟩
    exact necessary_disk P h
  · exact fun h => ⟨Bool × Bool, inferInstance, four_model P h⟩

lemma equal_disk {t : ℝ} (ht : 0 ≤ t) : t ^ 2 + t ^ 2 ≤ 1 ↔ t ≤ 1 / Real.sqrt 2 := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 2)]
  have h : (t * Real.sqrt 2) ^ 2 = t ^ 2 + t ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  constructor
  · intro hl
    nlinarith [sq_nonneg (t * Real.sqrt 2 - 1)]
  · intro hl
    nlinarith [show 0 ≤ t * Real.sqrt 2 by positivity]

/-- Equality belongs to the hidden state region. -/
lemma visibility_iff (P : Axes) {t : ℝ} (ht : 0 ≤ t) :
    (∃ (I : Type) (_ : Fintype I), HiddenPair I (noisy P.z t) (noisy P.x t)) ↔
      t ≤ 1 / Real.sqrt 2 :=
  (visibility_disk_iff P t t).trans (equal_disk ht)

/-- Explicit hidden ensemble at the sharp equal visibility boundary. -/
lemma boundary_model (P : Axes) :
    HiddenPair (Bool × Bool) (noisy P.z (1 / Real.sqrt 2)) (noisy P.x (1 / Real.sqrt 2)) :=
  four_model P ((equal_disk (by positivity)).mpr le_rfl)

/-! ## D. A quantum realization -/

/-- Both noisy settings are physical for the entire unit interval of visibility. -/
lemma noisy_positive (P : Axes) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    (∀ s, 0 ≤ noisy P.z t s) ∧ (∀ s, 0 ≤ noisy P.x t s) := by
  have h : t ^ 2 ≤ 1 := by nlinarith
  constructor
  · intro s
    have hz := disk_nonneg P (a := signedCoord t s) (b := 0) (by simpa [signed_sq] using h)
    rw [plane, zero_smul, add_zero] at hz
    exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hz
  · intro s
    have hx := disk_nonneg P (a := 0) (b := signedCoord t s) (by simpa [signed_sq] using h)
    rw [plane, zero_smul, add_zero] at hx
    exact smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hx

/-- Actual sender channels on a maximally entangled pair realize both noisy assemblages.
With the flags discarded the optimal decoder of a fair setting is at chance. -/
lemma noisy_experiment (P : Axes) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∃ L N : CPTPMap Qubit Bool,
      L.fromMES.rightBlock = noisy P.z a ∧ N.fromMES.rightBlock = noisy P.x b ∧
      ((∃ (I : Type) (_ : Fintype I), HiddenPair I L.fromMES.rightBlock N.fromMES.rightBlock) ↔
        a ^ 2 + b ^ 2 ≤ 1) ∧
      ∀ (O : Type*) [Fintype O] (E : POVM O Qubit),
        (E.remoteChannel (MState.pure (Ket.MES Qubit)) (fun s : Bool => if s then L else N)
          (CPTPMap.id (dIn := Qubit))).optimalGuessProb = 1 / 2 := by
  obtain ⟨L, hl⟩ := (CPTPMap.exists_fromMES_iff (noisy P.z a)).mpr
    ⟨(noisy_positive P ha.1 ha.2).1, noisy_total P.z a⟩
  obtain ⟨N, hn⟩ := (CPTPMap.exists_fromMES_iff (noisy P.x b)).mpr
    ⟨(noisy_positive P hb.1 hb.2).2, noisy_total P.x b⟩
  refine ⟨L, N, funext hl, funext hn, ?_, ?_⟩
  · rw [funext hl, funext hn, visibility_disk_iff]
  · intro O _ E
    rw [POVM.optimalGuessProb_remoteChannel]
    simp

end Steering
