/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.PurificationSteering

/-!
# Two-setting obstruction to a local hidden state model

Two binary settings with distinct nonorthogonal pure success states exclude every finite
local hidden state model when their blocks are scaled complementary projectors.

## i. Overview

A common hidden ensemble assigns a density matrix to each hidden label. The sender may
randomize its binary response separately for each setting and label. Every positive
contribution to a pure success block must have that same pure state. For the other
setting, such a label can contribute neither to the different pure success state nor
to its orthogonal complement.

## ii. Key results

- `Steering.single_setting` constructs a hidden model for any one binary setting.
- `Steering.no_hidden_pair` excludes arbitrary finite hidden ensembles.
- `Steering.two_settings` realizes the obstruction on any purification of the uniform state.
- `Steering.qubit_witness` specializes the test to two qubit settings.

## iii. Table of contents

- A. Hidden ensembles and randomized responses
- B. Constraints imposed by a pure block
- C. Two incompatible settings

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {D H A : Type*} [Fintype D] [DecidableEq D] [Fintype H]

/-! ## A. Hidden ensembles and randomized responses -/

/-- Weight of a hidden label among trials giving a particular response, before normalization. -/
def mass (e : MEnsemble D H) (r : H → ProbDistribution Bool) (i : H) (b : Bool) : ℝ :=
  (e.distr i : ℝ) * (r i b : ℝ)

lemma mass_nonneg (e : MEnsemble D H) (r : H → ProbDistribution Bool) (i : H) (b : Bool) :
    0 ≤ mass e r i b :=
  mul_nonneg (e.distr i).2.1 (r i b).2.1

/-- Subnormalized state obtained by sorting the fixed ensemble by a randomized response. -/
def response (e : MEnsemble D H) (r : H → ProbDistribution Bool) (b : Bool) :
    HermitianMat D ℂ :=
  ∑ i, mass e r i b • (e.states i).M

lemma contribution_le (e : MEnsemble D H) (r : H → ProbDistribution Bool) (i : H) (b : Bool) :
    mass e r i b • (e.states i).M ≤ response e r b :=
  Finset.single_le_sum (fun j _ => smul_nonneg (mass_nonneg e r j b) (e.states j).nonneg)
    (Finset.mem_univ i)

/-- Both settings use the same hidden ensemble, with independent choices of response law. -/
def HiddenPair (I : Type*) [Fintype I] (B C : Bool → HermitianMat D ℂ) : Prop :=
  ∃ (e : MEnsemble D I) (r s : I → ProbDistribution Bool), response e r = B ∧ response e s = C

/-- A single setting always has a hidden model. Use its normalized positive branches as
the hidden states and return each branch label deterministically. -/
lemma single_setting (ρ : MState (Bool × D)) :
    HiddenPair Bool ρ.rightBlock ρ.rightBlock := by
  have hn (b : Bool) : 0 ≤ ρ.outcomeWeight b :=
    HermitianMat.trace_nonneg (ρ.rightBlock_nonneg b)
  have ht : ∑ b, ρ.outcomeWeight b = 1 := by
    unfold MState.outcomeWeight
    rw [← HermitianMat.trace_sum, MState.sum_rightBlock, MState.tr]
  let e : MEnsemble D Bool := ⟨fun b =>
    if h : 0 < ρ.outcomeWeight b then ρ.conditionalRight b h else ρ.traceLeft,
    ProbDistribution.mk' ρ.outcomeWeight hn ht⟩
  have he : response e ProbDistribution.constant = ρ.rightBlock := by
    funext b
    unfold response
    rw [Finset.sum_eq_single b]
    · rw [mass, ProbDistribution.constant_def', if_pos rfl, Prob.coe_one, mul_one]
      change ρ.outcomeWeight b •
        (if h : 0 < ρ.outcomeWeight b then ρ.conditionalRight b h else ρ.traceLeft).M = _
      split
      · rename_i h
        exact ρ.outcomeWeight_smul_conditionalRight b h
      · rename_i h
        have hz := le_antisymm (le_of_not_gt h) (hn b)
        rw [hz, zero_smul, (ρ.outcomeWeight_eq_zero_iff b).mp hz]
    · intro c _ hc
      simp [mass, hc]
    · simp
  exact ⟨e, ProbDistribution.constant, ProbDistribution.constant, he, he⟩

/-! ## B. Constraints imposed by a pure block -/

/-- A state occurring with positive weight under a pure projector equals that projector. -/
lemma forced_state (σ : MState D) (u : Ket D) {t q : ℝ} (ht : 0 < t)
    (h : t • σ.M ≤ q • (MState.pure u).M) : σ = MState.pure u := by
  have hp : (MState.pure u).exp_val (MState.pure u).M = 1 :=
    (Ensemble.MState.exp_val_pure_eq_one_iff _ u).mpr rfl
  have hm := HermitianMat.inner_mono' (sub_nonneg.mpr (MState.pure u).le_one) h
  rw [HermitianMat.inner_smul_left, HermitianMat.inner_smul_left,
    HermitianMat.inner_sub_left, HermitianMat.inner_sub_left, HermitianMat.inner_one,
    HermitianMat.inner_one, MState.tr, MState.tr, ← MState.exp_val, ← MState.exp_val, hp,
    sub_self, mul_zero] at hm
  apply (Ensemble.MState.exp_val_pure_eq_one_iff σ u).mp
  exact le_antisymm (σ.exp_val_le_one (MState.pure u).le_one)
    (sub_nonpos.mp (nonpos_of_mul_nonpos_right hm ht))

/-- A label under the complementary block has zero overlap with the pure state. -/
lemma orthogonal_response (σ : MState D) (u : Ket D) {t q : ℝ}
    (h : t • σ.M ≤ q • (1 - (MState.pure u).M)) :
    t * σ.exp_val (MState.pure u).M ≤ 0 := by
  have hp : (MState.pure u).exp_val (MState.pure u).M = 1 :=
    (Ensemble.MState.exp_val_pure_eq_one_iff _ u).mpr rfl
  have hm := HermitianMat.inner_mono' (MState.pure u).nonneg h
  rw [HermitianMat.inner_smul_left, HermitianMat.inner_smul_left,
    HermitianMat.inner_sub_right, HermitianMat.one_inner, MState.tr, ← MState.exp_val,
    ← MState.exp_val, hp, sub_self, mul_zero] at hm
  exact hm

/-! ## C. Two incompatible settings -/

/-- The success and failure blocks for a binary preparation on a maximally entangled pair. -/
def testBlocks (u : Ket D) (b : Bool) : HermitianMat D ℂ :=
  (Fintype.card D : ℝ)⁻¹ • (MState.pure u).preparationPOVM.mats b

variable [Nonempty D]

/-- Two distinct nonorthogonal success rays obstruct every common finite hidden ensemble. -/
lemma no_hidden_pair (I : Type*) [Fintype I] (u v : Ket D)
    (hpos : 0 < (MState.pure u).exp_val (MState.pure v).M)
    (hlt : (MState.pure u).exp_val (MState.pure v).M < 1) :
    ¬ HiddenPair I (testBlocks u) (testBlocks v) := by
  rintro ⟨e, r, s, hr, hs⟩
  have hn : response e r true ≠ 0 := by
    rw [hr]
    change (Fintype.card D : ℝ)⁻¹ • (MState.pure u).M ≠ 0
    exact smul_ne_zero (by positivity) (MState.pure u).pos.ne'
  unfold response at hn
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have ht : 0 < mass e r i true := (mass_nonneg e r i true).lt_of_ne' fun h =>
    hi (by rw [h, zero_smul])
  have hu := contribution_le e r i true
  rw [hr] at hu
  have he := forced_state (e.states i) u (q := (Fintype.card D : ℝ)⁻¹) ht hu
  have h₁ := contribution_le e s i true
  have h₀ := contribution_le e s i false
  rw [hs, he] at h₁ h₀
  have hz : mass e s i true = 0 := by
    by_contra hne
    have eq := forced_state (MState.pure u) v (q := (Fintype.card D : ℝ)⁻¹)
      ((mass_nonneg e s i true).lt_of_ne' hne) h₁
    exact hlt.ne ((Ensemble.MState.exp_val_pure_eq_one_iff _ v).mpr eq)
  have hx := orthogonal_response (MState.pure u) v (t := mass e s i false)
    (q := (Fintype.card D : ℝ)⁻¹) h₀
  have hw : 0 < (e.distr i : ℝ) := pos_of_mul_pos_left ht (r i true).2.1
  have hsum : mass e s i true + mass e s i false = (e.distr i : ℝ) := by
    simp only [mass, ← mul_add]
    rw [show (s i true : ℝ) + (s i false : ℝ) = 1 from by
      simpa using (s i).normalized, mul_one]
  rw [hz, zero_add] at hsum
  rw [hsum] at hx
  exact (mul_pos hw hpos).not_ge hx

variable [Fintype A] [DecidableEq A]

/-- Realize either binary measurement on any purification of the uniform state. -/
lemma realize_test (ψ : Ket (A × D)) (hψ : (MState.pure ψ).traceLeft = MState.uniform)
    (u : Ket D) : ∃ L : CPTPMap A Bool, (joint ψ L).rightBlock = testBlocks u := by
  have ht : ∑ b, testBlocks u b = (MState.pure ψ).traceLeft.M := by
    rw [hψ, CPTPMap.uniform_matrix]
    unfold testBlocks
    rw [← Finset.smul_sum, POVM.normalized]
  have hn : ∀ b, 0 ≤ testBlocks u b := fun b =>
    smul_nonneg (by positivity) ((MState.pure u).preparationPOVM.nonneg b)
  obtain ⟨L, h⟩ := (blocks_iff ψ (testBlocks u)).mpr ⟨hn, ht⟩
  exact ⟨L, _root_.funext h⟩

/-- The same two channels defeat every finite hidden model, preserve the marginal
and leave the receiver at chance when guessing a uniform setting without the flag. -/
def Witness (ψ : Ket (A × D)) (L N : CPTPMap A Bool) : Prop :=
  (∑ b, (joint ψ L).rightBlock b) = ∑ b, (joint ψ N).rightBlock b ∧
  (∀ (I : Type*) [Fintype I], ¬ HiddenPair I (joint ψ L).rightBlock (joint ψ N).rightBlock) ∧
  ∀ (O : Type*) [Fintype O] (E : POVM O D),
    (E.remoteChannel (MState.pure ψ) (fun b : Bool => if b then L else N)
      (CPTPMap.id (dIn := D))).optimalGuessProb = 1 / 2

/-- Two settings suffice on any purification of the uniform state given suitable rays. -/
lemma two_settings (ψ : Ket (A × D))
    (hψ : (MState.pure ψ).traceLeft = MState.uniform) (u v : Ket D)
    (hpos : 0 < (MState.pure u).exp_val (MState.pure v).M)
    (hlt : (MState.pure u).exp_val (MState.pure v).M < 1) :
    ∃ L N : CPTPMap A Bool, Witness ψ L N := by
  obtain ⟨L, hl⟩ := realize_test ψ hψ u
  obtain ⟨N, hn⟩ := realize_test ψ hψ v
  refine ⟨L, N, (total ψ L).trans (total ψ N).symm, ?_, ?_⟩
  · intro I _
    rw [hl, hn]
    exact no_hidden_pair I u v hpos hlt
  · intro O _ E
    rw [POVM.optimalGuessProb_remoteChannel]
    simp

/-- The computational basis and equal superposition have squared overlap one half. -/
lemma qubit_overlap :
    (MState.pure (Ket.basis true)).exp_val (MState.pure (uniform_superposition : Ket Bool)).M =
      1 / 2 := by
  let v : Ket Bool := uniform_superposition
  have hn := v.normalized
  rw [Fintype.sum_bool, show v false = v true from rfl, Complex.normSq_eq_norm_sq] at hn
  have hd : Braket.dot (Ket.basis true) v = v true := by
    rw [Braket.dot, Fintype.sum_bool, Bra.eq_conj, Bra.eq_conj]
    change starRingEnd ℂ 1 * v true + starRingEnd ℂ 0 * v false = v true
    simp
  rw [MState.exp_val, ← MState.val_inner, MState.pure_inner, hd]
  linarith

/-- A pair of actual local channels witnessing qubit steering with no signalling.
The hidden label type may be any finite type. -/
lemma qubit_witness :
    ∃ L N : CPTPMap Bool Bool, Witness (canonical MState.uniform) L N := by
  exact two_settings (canonical (MState.uniform : MState Bool)) (canonical_marginal _)
    (Ket.basis true) uniform_superposition (by rw [qubit_overlap]; norm_num)
    (by rw [qubit_overlap]; norm_num)

end Steering
