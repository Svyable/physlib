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
- `lindblad_mlsi` controls entropy by the expected log generator.
- `entropy_continuous` removes all regularity assumptions on spectral labels.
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

/-- The overlap Dirichlet expression is exactly minus the expected generator
on the log difference, including all off-diagonal contributions. -/
lemma generator_entropy (h : Network q r m g) (hc : ∀ i, Commute (proj (e i)) (G ℏ Hm))
    (hp : ∀ a, 0 < ρ.p a) :
    expect ρ (lindbladGenerator ℏ Hm (transition e r)
      (spectralLog ρ.basis ρ.p - spectralLog e q)) = ((-dissipation e ρ q r : ℝ) : ℂ) := by
  have hd : -dissipation e ρ q r =
      (∑ a, (∑ i, flux e ρ q r (i,a)) * Real.log (ρ.p a)) -
      ∑ i, (∑ a, flux e ρ q r (i,a)) * Real.log (q i) := by
    unfold dissipation conductance
    rw [← ReversibleFlow.pairing _ (ReversibleFlow.Overlap.symmetry h.balance (weights e ρ)),
      Fintype.sum_prod_type]
    simp only [ratio, Real.log_div (hp _).ne' (h.positive _).ne', mul_sub,
      sum_sub_distrib, sum_mul, flux, conductance]
    rw [sum_comm]
  simp only [hd, spectralLog, map_sub, map_sum, map_smul, spectral_test e ρ ℏ Hm h,
    energy_test e ρ ℏ Hm h hc, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul,
    smul_eq_mul, mul_comm]

/-- Modified logarithmic Sobolev inequality directly for the Heisenberg generator. -/
lemma lindblad_mlsi (h : Network q r m g) (hc : ∀ i, Commute (proj (e i)) (G ℏ Hm))
    (hp : ∀ a, 0 < ρ.p a) :
    m * g * relative e ρ q ≤ -(expect ρ (lindbladGenerator ℏ Hm (transition e r)
      (spectralLog ρ.basis ρ.p - spectralLog e q))).re := by
  rw [generator_entropy e ρ ℏ Hm h hc hp, Complex.ofReal_re, neg_neg]
  exact quantum_mlsi e ρ h hp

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

omit [CompleteSpace H] [DecidableEq ι] in
/-- Projective measurement can only increase von Neumann entropy. -/
lemma measurement_bound :
    ∑ i, read e ρ i * Real.log (read e ρ i) ≤ ∑ a, ρ.p a * Real.log (ρ.p a) := by
  calc
    _ ≤ ∑ i, ∑ a, weights e ρ i a * (ρ.p a * Real.log (ρ.p a)) := by
      refine sum_le_sum fun i _ => ?_
      exact Real.convexOn_mul_log.map_sum_le (p := ρ.p)
        (fun a _ => weights_nonneg e ρ i a) (rows e ρ i) (fun a _ => ρ.pos a)
    _ = _ := by rw [sum_comm]; simp only [← sum_mul, cols, one_mul]

omit [DecidableEq ι] in
/-- Entropy is continuous even with arbitrary time-dependent relabeling and
degeneracies. Maximize negative measurement entropy over all bases. -/
lemma entropy_continuous (L : ι × ι → (H →L[ℂ] H))
    (path : ∀ t, 0 ≤ t → ∀ A, expect (ρt t) A = expect (ρt 0) (lindbladEvolution ℏ Hm L t A)) :
    ContinuousOn (fun t => ∑ a, (ρt t).p a * Real.log ((ρt t).p a)) (Set.Ici 0) := by
  have : FiniteDimensional ℂ H := Module.Finite.of_basis (ρt 0).basis.toBasis
  have := FiniteDimensional.proper ℂ H
  let S := Set.range (fun b : OrthonormalBasis ι ℂ H => (b : ι → H))
  have hk : IsCompact (closure S) := by
    apply (isCompact_univ_pi (fun _ : ι => isCompact_sphere (0 : H) 1)).closure_of_subset
    rintro _ ⟨b,rfl⟩ i _
    simp
  let p := fun (t : ℝ) (v : ι → H) i =>
    (expect (ρt 0) (lindbladEvolution ℏ Hm L t (proj (v i)))).re
  let F := fun t v => ∑ i, p t v i * Real.log (p t v i)
  have hT : Continuous (lindbladEvolution ℏ Hm L) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_lindbladEvolution ℏ Hm L t).continuousAt
  have hf : Continuous (fun x : ℝ × (ι → H) => F x.1 x.2) := by
    refine continuous_finsetSum _ fun i _ => Real.continuous_mul_log.comp ?_
    have hv : Continuous (fun x : ℝ × (ι → H) => x.2 i) := (continuous_apply i).comp continuous_snd
    have hr : Continuous (fun x : ℝ × (ι → H) => proj (x.2 i)) :=
      (((rankOne ℂ (E := H) (F := H)).flip.cont.comp hv).clm_apply hv)
    exact Complex.continuous_re.comp ((expect (ρt 0)).continuous.comp
      ((hT.comp continuous_fst).clm_apply hr))
  refine (hk.continuous_sSup (f := F) hf).continuousOn.congr ?_
  intro t ht
  have he (b : OrthonormalBasis ι ℂ H) :
      F t b = ∑ i, read b (ρt t) i * Real.log (read b (ρt t) i) := by
    simp only [F, p, ← path t ht, expect_proj, Complex.ofReal_re]
  symm
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨(ρt t).basis, subset_closure (Set.mem_range_self (ρt t).basis), ?_⟩
    simp only [he, read_self]
  rintro _ ⟨v,hv,rfl⟩
  have hc : Continuous (F t) := hf.comp (continuous_const.prodMk continuous_id)
  refine le_on_closure (f := F t) (g := fun _ => ∑ a, (ρt t).p a * Real.log ((ρt t).p a))
    ?_ hc.continuousOn continuousOn_const hv
  rintro _ ⟨b,rfl⟩
  rw [he]
  exact measurement_bound b _

/-- The dual Lindblad orbit satisfies both projector equations. -/
lemma lindblad_flow (h : Network q r m g) (hc : ∀ i, Commute (proj (e i)) (G ℏ Hm))
    (path : ∀ t, 0 ≤ t → ∀ A, expect (ρt t) A =
      expect (ρt 0) (lindbladEvolution ℏ Hm (transition e r) t A)) :
    Flow e q r ρt := by
  refine ⟨entropy_continuous ℏ Hm _ path, ?_, fun s hs i => test_derivative e ℏ Hm _ path i hs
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
    (path : ∀ t, 0 ≤ t → ∀ A, expect (ρt t) A =
      expect (ρt 0) (lindbladEvolution ℏ Hm (transition e r) t A))
    {t : ℝ} (ht : 0 ≤ t) :
    relative e (ρt t) q ≤ Real.exp (-(m * g * t)) * relative e (ρt 0) q :=
  contraction e h (lindblad_flow e ℏ Hm h hc path) ht

/-- A positive classical Poincaré bound alone gives a rate of m²g.
There is no separate hypothesis on escape rates or on spectral regularity. -/
lemma lindblad_contraction_of_gap [Nontrivial ι] (hq : ∀ i, m ≤ q i) (hm : 0 < m)
    (hn : ∑ i, q i = 1) (hr : ∀ i j, 0 ≤ r i j)
    (hb : ∀ i j, q i * r i j = q j * r j i)
    (hg : ReversibleFlow.Gap (fun i j => q i * r i j) q g) (hg0 : 0 < g)
    (hc : ∀ i, Commute (proj (e i)) (G ℏ Hm))
    (path : ∀ t, 0 ≤ t → ∀ A, expect (ρt t) A =
      expect (ρt 0) (lindbladEvolution ℏ Hm (transition e r) t A))
    {t : ℝ} (ht : 0 ≤ t) :
    relative e (ρt t) q ≤ Real.exp (-(m ^ 2 * g * t)) * relative e (ρt 0) q := by
  rw [pow_two, mul_assoc m m g]
  exact lindblad_contraction e ℏ Hm (network_of_gap hq hm hn hr hb hg hg0) hc path ht

end QuantumRelaxation
