/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.LindbladSpectrum
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.QuantumEntropy

/-!
# Relative entropy along Lindblad evolution

## i. Overview

States are given by their finite spectral resolutions. Testing the evolution
against energy projections and frozen spectral projections recovers both
marginals of the reversible overlap flow.

## ii. Key results

- `trace_log` identifies the entropy as the expectation of the logarithm difference.
- `lindblad_contraction` gives exponential contraction from time zero.

## iii. Table of contents

- A. Spectral expectation
- B. Generator tests
- C. Evolution

## iv. References

The evolution convention follows the imported Lindblad generator.
-/

@[expose] public section
noncomputable section

open Finset InnerProductSpace PhyslibAlpha.ProbabilisticTheory
open PhyslibAlpha.ProbabilisticTheory.LindbladTransport
open scoped ComplexOrder
open UnitaryOneParameterGroup

namespace QuantumRelaxation

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H) (ρ : Density ι H)

/-! ## A. Spectral expectation -/

/-- Trace pairing with the density given by its spectral resolution. -/
def expect : (H →L[ℂ] H) →L[ℂ] ℂ :=
  ∑ a, (ρ.p a : ℂ) • ((innerSL ℂ (ρ.basis a)).comp (ContinuousLinearMap.apply ℂ H (ρ.basis a)))

lemma expect_apply (A : H →L[ℂ] H) :
    expect ρ A = ∑ a, (ρ.p a : ℂ) * inner ℂ (ρ.basis a) (A (ρ.basis a)) := by
  simp [expect]

/-- Projection for unit vectors. -/
def proj (x : H) := rankOne ℂ x x

private lemma quadratic (x y : H) :
    inner ℂ y (proj x y) = ((‖inner ℂ x y‖ ^ 2 : ℝ) : ℂ) := by
  rw [proj, rankOne_apply, inner_smul_right, ← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj, inner_conj_symm]

lemma expect_proj (i : ι) : expect ρ (proj (e i)) = (read e ρ i : ℂ) := by
  simp only [expect_apply, quadratic, read, weights, Complex.ofReal_sum, Complex.ofReal_mul,
    mul_comm]

/-- Spectral logarithm with the zero eigenvalue assigned zero. -/
def spectralLog (p : ι → ℝ) := ∑ i, (Real.log (p i) : ℂ) • proj (e i)

/-- Umegaki entropy for the positive reference with eigenvalues q in basis e. -/
lemma trace_log (q : ι → ℝ) :
    expect ρ (spectralLog ρ.basis ρ.p - spectralLog e q) = (relative e ρ q : ℂ) := by
  simp only [spectralLog, map_sub, map_sum, map_smul, expect_proj, read_self, relative,
    Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, smul_eq_mul, mul_comm]

private lemma cyclic_test (a : ι) (A : H →L[ℂ] H) :
    expect ρ (A * proj (ρ.basis a)) =
      (ρ.p a : ℂ) * inner ℂ (ρ.basis a) (A (ρ.basis a)) ∧
    expect ρ (proj (ρ.basis a) * A) =
      (ρ.p a : ℂ) * inner ℂ (ρ.basis a) (A (ρ.basis a)) := by
  classical
  constructor <;> rw [expect_apply, sum_eq_single a]
  all_goals
    first
    | intro b _ hb
      simp [mul_apply_eq_comp, proj, inner_smul_right, orthonormal_iff_ite.mp ρ.basis.orthonormal, hb, Ne.symm hb]
    | simp [mul_apply_eq_comp, proj, inner_smul_right, ρ.basis.orthonormal.1]

/-! ## B. Generator tests -/

variable [CompleteSpace H]

private lemma sandwich (x u v : H) :
    star (rankOne ℂ u v) * proj x * rankOne ℂ u v =
      ((‖inner ℂ u x‖ ^ 2 : ℝ) : ℂ) • proj v := by
  ext y
  simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne, mul_apply_eq_comp, proj,
    rankOne_apply, inner_smul_right, smul_apply, smul_smul,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, inner_conj_symm]
  congr 1
  ring

variable {q : ι → ℝ} {r : ι → ι → ℝ} {m g : ℝ}

private lemma jump_gain (h : Network q r m g) (i j a : ι) :
    star (transition e r (i,j)) * proj (ρ.basis a) * transition e r (i,j) =
      ((r i j : ℂ) * (weights e ρ j a : ℂ)) • proj (e i) := by
  simp only [transition, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm,
    smul_smul, ← pow_two, Real.sq_sqrt (h.rates i j), sandwich]
  rw [← Complex.coe_smul (r i j), smul_smul]
  rfl

variable [DecidableEq ι]

private lemma sectors (h : Network q r m g) :
    SectorJumps (fun i => proj (e i)) (transition e r) r := by
  have hs := rankOne_sectors e.orthonormal (fun i j => Real.sqrt (r i j))
  simp only [Real.sq_sqrt (h.rates _ _)] at hs
  exact hs

private lemma total_loss (h : Network q r m g) (a : ι) :
    inner ℂ (ρ.basis a) ((∑ k, star (transition e r k) * transition e r k) (ρ.basis a)) =
      ∑ i, ∑ j, (r i j : ℂ) * (weights e ρ i a : ℂ) := by
  simp only [Fintype.sum_prod_type, (sectors e h).source, _root_.sum_apply, inner_sum,
    ← Complex.coe_smul, smul_apply, inner_smul_right, quadratic, weights]

variable (ℏ : ℝ) (Hm : Observable (H →L[ℂ] H))

/-- Test on the instantaneous eigenvectors. The commutator cancels. -/
lemma spectral_test (h : Network q r m g) (a : ι) :
    expect ρ (lindbladGenerator ℏ Hm (transition e r) (proj (ρ.basis a))) =
      ((∑ i, flux e ρ q r (i,a) : ℝ) : ℂ) := by
  rw [lindbladGenerator_apply, Ring.lie_def, lindbladDissipator_apply]
  simp only [map_add, map_sub, map_smul, (cyclic_test ρ a _).1, (cyclic_test ρ a _).2,
    sub_self, zero_add, total_loss e ρ h]
  simp only [Fintype.sum_prod_type, map_sum, map_smul, jump_gain e ρ h,
    expect_proj, smul_eq_mul, flux_formula e ρ h, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_sub]
  conv_lhs => lhs; rw [sum_comm]
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  · simp only [mul_sum, sum_mul]
    ring_nf
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Test on the energy projections. -/
lemma energy_test (h : Network q r m g) (hc : ∀ i, Commute (proj (e i)) (G ℏ Hm)) (i : ι) :
    expect ρ (lindbladGenerator ℏ Hm (transition e r) (proj (e i))) =
      ((∑ a, flux e ρ q r (i,a) : ℝ) : ℂ) := by
  rw [generator_sector ℏ Hm (sectors e h) hc, flux_row e ρ h]
  simp only [map_sum, map_sub, ← Complex.coe_smul, map_smul, expect_proj, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_mul]

/-! ## C. Evolution -/

variable {ρt : ℝ → Density ι H}

omit [DecidableEq ι] in
private lemma test_derivative (L : ι × ι → (H →L[ℂ] H))
    (path : ∀ t, 0 ≤ t → ∀ A, expect (ρt t) A = expect (ρt 0) (lindbladEvolution ℏ Hm L t A))
    (i : ι) {s d : ℝ} (hs : 0 < s)
    (hd : expect (ρt s) (lindbladGenerator ℏ Hm L (proj (e i))) = (d : ℂ)) :
    HasDerivAt (fun t => read e (ρt t) i) d s := by
  have hz := hasDerivAt_lindbladEvolution_apply ℏ Hm L (proj (e i)) 0
  rw [lindbladEvolution_zero, one_apply_eq_self] at hz
  have ht := transport (lindbladEvolution ℏ Hm L) (proj (e i)) _ s
    (lindbladEvolution_add ℏ Hm L s) hz
    (hasDerivAt_lindbladEvolution_apply ℏ Hm L (proj (e i)) s).differentiableAt
  have hw := ((expect (ρt 0)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s ht
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hw
  change HasDerivAt (fun t => (expect (ρt 0) (lindbladEvolution ℏ Hm L t (proj (e i)))).re)
    (expect (ρt 0) (lindbladEvolution ℏ Hm L s (lindbladGenerator ℏ Hm L (proj (e i))))).re s at hr
  rw [← path s hs.le, hd, Complex.ofReal_re] at hr
  refine hr.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with t ht'
  rw [← path t (le_of_lt ht'), expect_proj, Complex.ofReal_re]

/-- The dual Lindblad orbit satisfies both projector equations. -/
lemma lindblad_flow (h : Network q r m g) (hc : ∀ i, Commute (proj (e i)) (G ℏ Hm))
    (spectral : ∀ a, ContinuousOn (fun s => (ρt s).p a) (Set.Ici 0))
    (path : ∀ t, 0 ≤ t → ∀ A, expect (ρt t) A =
      expect (ρt 0) (lindbladEvolution ℏ Hm (transition e r) t A)) :
    Flow e q r ρt := by
  refine ⟨spectral, ?_, fun s hs i => test_derivative e ℏ Hm _ path i hs
    (energy_test e _ ℏ Hm h hc i), fun s hs a => test_derivative (ρt s).basis ℏ Hm _ path a hs
    (spectral_test e _ ℏ Hm h a)⟩
  intro i
  have ht : Continuous (fun s => lindbladEvolution ℏ Hm (transition e r) s (proj (e i))) :=
    continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_lindbladEvolution_apply ℏ Hm (transition e r) (proj (e i)) s).continuousAt
  refine (Complex.continuous_re.comp ((expect (ρt 0)).continuous.comp ht)).continuousOn.congr ?_
  intro t ht'
  simp only [Function.comp_apply, ← path t ht', expect_proj, Complex.ofReal_re]

/-- Full relative entropy contracts for a spectrally resolved dual Lindblad orbit,
including singular initial states. No regularity of the eigenvectors is required. -/
lemma lindblad_contraction (h : Network q r m g) (hc : ∀ i, Commute (proj (e i)) (G ℏ Hm))
    (spectral : ∀ a, ContinuousOn (fun s => (ρt s).p a) (Set.Ici 0))
    (path : ∀ t, 0 ≤ t → ∀ A, expect (ρt t) A =
      expect (ρt 0) (lindbladEvolution ℏ Hm (transition e r) t A))
    {t : ℝ} (ht : 0 ≤ t) :
    relative e (ρt t) q ≤ Real.exp (-(m * g * t)) * relative e (ρt 0) q :=
  contraction e h (lindblad_flow e ℏ Hm h hc spectral path) ht

end QuantumRelaxation
