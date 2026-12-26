/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.StatisticalMechanics.OverlapGap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Quantum entropy in two spectral bases

A reversible lift controls full Umegaki relative entropy for rank-one jumps.

## i. Overview

A density is represented by its spectral resolution. In the reference basis
the state need not be diagonal. The first term of the entropy uses the actual
eigenvalues and the second term uses the measurement probabilities. The lifted
space pairs the two bases and assigns each pair its squared overlap.

## ii. Key results

- `relative_lift` identifies the quantum entropy with the lifted functional.
- `quantum_mlsi` gives the modified logarithmic Sobolev inequality.
- `contraction` uses only fixed-projector derivatives and spectral continuity.

## iii. Table of contents

- A. Spectral resolutions
- B. Reversible lift
- C. Entropy contraction

## iv. References

The reference state has full support. Logarithms are natural.

-/

@[expose] public section
noncomputable section
open Finset Real ReversibleFlow ReversibleFlow.Overlap
namespace QuantumRelaxation

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## A. Spectral resolutions -/

/-- Spectral data of a positive trace-one operator. -/
structure Density (ι H : Type*) [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- Eigenbasis, with arbitrary choices inside repeated eigenspaces. -/
  basis : OrthonormalBasis ι ℂ H
  /-- Eigenvalues, including zeros. -/
  p : ι → ℝ
  /-- Positivity. -/
  pos : ∀ a, 0 ≤ p a
  /-- Trace one. -/
  norm : ∑ a, p a = 1

variable (e : OrthonormalBasis ι ℂ H) (ρ : Density ι H)

/-- Matrix of squared overlaps with the energy basis. -/
def weights (i a : ι) : ℝ := ‖inner ℂ (e i) (ρ.basis a)‖ ^ 2

/-- Probability in a fixed measurement basis. -/
def read (i : ι) : ℝ := ∑ a, weights e ρ i a * ρ.p a

/-- Umegaki entropy Tr ρ log ρ minus Tr ρ log σ, for σ diagonal in e with spectrum q. -/
def relative (q : ι → ℝ) : ℝ :=
  (∑ a, ρ.p a * log (ρ.p a)) - ∑ i, read e ρ i * log (q i)

lemma weights_nonneg (i a : ι) : 0 ≤ weights e ρ i a := sq_nonneg _

private lemma parseval (u : H) (hu : ‖u‖ = 1) :
    ∑ i, ‖inner ℂ u (e i)‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, inner_conj_symm]
  rw [e.sum_inner_mul_inner, inner_self_eq_norm_sq_to_K]
  simp [hu]

lemma rows (i : ι) : ∑ a, weights e ρ i a = 1 :=
  parseval ρ.basis _ (e.orthonormal.1 i)

lemma cols (a : ι) : ∑ i, weights e ρ i a = 1 := by
  simp_rw [weights, norm_inner_symm (e _) (ρ.basis a)]
  exact parseval e _ (ρ.basis.orthonormal.1 a)

lemma read_self (a : ι) : read ρ.basis ρ a = ρ.p a := by
  classical
  simp [read, weights, orthonormal_iff_ite.mp ρ.basis.orthonormal, apply_ite]

lemma read_pos (i : ι) : 0 ≤ read e ρ i :=
  sum_nonneg fun a _ => mul_nonneg (weights_nonneg e ρ i a) (ρ.pos a)

lemma eigen_le (i : ι) : ρ.p i ≤ 1 :=
  (single_le_sum (f := ρ.p) (fun j _ => ρ.pos j) (mem_univ i)).trans_eq ρ.norm

private lemma tangent_scalar {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * log y ≤ x * log x + (y - x) := by
  rcases hx.eq_or_lt with h | h
  · simpa [← h] using hy.le
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy h)) h.le
  rw [log_div hy.ne' h.ne', mul_sub x (y / x), mul_div_cancel₀ _ h.ne', mul_one] at hl
  linarith

/-- Supporting functional at any faithful comparison state, by scalar Klein inequality. -/
lemma tangent (τ : Density ι H) (hp : ∀ a, 0 < τ.p a) :
    ∑ a, read τ.basis ρ a * log (τ.p a) ≤ ∑ b, ρ.p b * log (ρ.p b) := by
  let w := weights τ.basis ρ
  have he (a b : ι) : w a b * ρ.p b * log (τ.p a) ≤
      w a b * (ρ.p b * log (ρ.p b)) + w a b * τ.p a - w a b * ρ.p b := by
    have h := mul_le_mul_of_nonneg_left (tangent_scalar (ρ.pos b) (hp a))
      (show 0 ≤ w a b from weights_nonneg _ _ _ _)
    linarith
  have hs (f : ι → ℝ) : ∑ a, ∑ b, w a b * f b = ∑ b, f b := by
    rw [sum_comm]
    simp only [← sum_mul, w, cols, one_mul]
  have ht : ∑ a, ∑ b, w a b * τ.p a = 1 := by simp only [← sum_mul, w, rows, one_mul, τ.norm]
  unfold read
  simp_rw [sum_mul]
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => he a b).trans ?_
  simp only [sum_sub_distrib, sum_add_distrib, ht, hs, ρ.norm, add_sub_cancel_right, le_refl]

/-! ## B. Reversible lift -/

/-- A reversible network with common lower bound g on the classical gap and
the outgoing intensities. The stationary weights are bounded below by m. -/
structure Network (q : ι → ℝ) (r : ι → ι → ℝ) (m g : ℝ) : Prop where
  /-- Positive lower mass. -/
  mpos : 0 < m
  /-- Positive rate. -/
  gpos : 0 < g
  /-- Lower bound for the probability of any reference state. -/
  floor : ∀ i, m ≤ q i
  /-- Normalization. -/
  norm : ∑ i, q i = 1
  /-- Nonnegative jump rates. -/
  rates : ∀ i j, 0 ≤ r i j
  /-- Classical detailed balance. -/
  balance : ∀ i j, q i * r i j = q j * r j i
  /-- Classical spectral bound. -/
  gap : Gap (fun i j => q i * r i j) q g
  /-- Lower bound on total outgoing intensity. -/
  intensity : ∀ i, g ≤ ∑ j, r i j

variable {q : ι → ℝ} {r : ι → ι → ℝ} {m g : ℝ}

lemma Network.positive (h : Network q r m g) (i : ι) : 0 < q i := h.mpos.trans_le (h.floor i)

/-- Ratio on the product of the energy and spectral index sets. -/
def ratio (q : ι → ℝ) (b : ι × ι) : ℝ := ρ.p b.2 / q b.1

/-- The lifted conductance at a given state. -/
def conductance (q : ι → ℝ) (r : ι → ι → ℝ) :=
  edge (fun i j => q i * r i j) (weights e ρ)

/-- Inflow in each pair of coordinates. -/
def flux (q : ι → ℝ) (r : ι → ι → ℝ) :=
  inflow (conductance e ρ q r) (ratio ρ q)

/-- Entropy production in the two bases. -/
def dissipation (q : ι → ℝ) (r : ι → ι → ℝ) :=
  production (conductance e ρ q r) (ratio ρ q) (fun b => log (ratio ρ q b))

lemma flux_formula (h : Network q r m g) (i a : ι) :
    flux e ρ q r (i,a) = weights e ρ i a *
      ((∑ j, r j i * read e ρ j) - (∑ j, r i j) * ρ.p a) := by
  rw [flux, conductance, split_inflow (rows e ρ), sum_mul, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have ha : avg (weights e ρ) (ratio ρ q) j = read e ρ j / q j := by
    simp only [avg, read, ratio, mul_div_assoc, sum_div]
  rw [mul_sub, ha, ratio]
  congr 1
  · rw [h.balance, mul_comm (q j), mul_assoc, mul_div_cancel₀ _ (h.positive j).ne']
  · rw [mul_comm (q i), mul_assoc, mul_div_cancel₀ _ (h.positive i).ne']

lemma flux_row (h : Network q r m g) (i : ι) :
    ∑ a, flux e ρ q r (i,a) = ∑ j, (r j i * read e ρ j - r i j * read e ρ i) := by
  simp only [flux_formula e ρ h, mul_sub, sum_sub_distrib, ← sum_mul, rows, one_mul]
  congr 1
  unfold read
  rw [mul_sum]
  exact sum_congr rfl fun a _ => mul_left_comm _ _ _

lemma lifted_mass (h : Network q r m g) :
    ∑ b, mass q (weights e ρ) b = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [mass, ← mul_sum, rows, mul_one, h.norm]

lemma weighted_ratio (hq : ∀ i, 0 < q i) (i a : ι) :
    mass q (weights e ρ) (i,a) * ratio ρ q (i,a) = weights e ρ i a * ρ.p a := by
  rw [mass, ratio, mul_comm (q i), mul_assoc, mul_div_cancel₀ _ (hq i).ne']

lemma ratio_mass (h : Network q r m g) :
    ∑ b, mass q (weights e ρ) b * ratio ρ q b = 1 := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [weighted_ratio e ρ h.positive, ← sum_mul, cols, one_mul, ρ.norm]

/-- The entropy of the lifted distribution is the full quantum entropy. -/
lemma relative_lift (hq : ∀ i, 0 < q i) (hp : ∀ a, 0 < ρ.p a) :
    relative e ρ q = ∑ b, mass q (weights e ρ) b * ratio ρ q b * log (ratio ρ q b) := by
  rw [Fintype.sum_prod_type]
  simp only [weighted_ratio e ρ hq]
  simp only [ratio, log_div (hp _).ne' (hq _).ne', mul_sub, sum_sub_distrib]
  unfold relative
  congr 1
  · rw [sum_comm (f := fun i a => weights e ρ i a * ρ.p a * log (ρ.p a))]
    simp only [← sum_mul, cols, one_mul]
  · simp only [read, sum_mul]

lemma lifted_gap (h : Network q r m g) :
    Gap (conductance e ρ q r) (mass q (weights e ρ)) g := by
  refine lift_gap h.balance (rows e ρ) (weights_nonneg e ρ) h.gap fun i => ?_
  rw [← mul_sum, mul_comm g]
  exact mul_le_mul_of_nonneg_left (h.intensity i) (h.positive i).le

lemma edge_nonnegative (h : Network q r m g) (a b : ι × ι) :
    0 ≤ conductance e ρ q r a b :=
  mul_nonneg (mul_nonneg (mul_nonneg (h.positive _).le (h.rates _ _))
    (weights_nonneg _ _ _ _)) (weights_nonneg _ _ _ _)

/-- Modified quantum logarithmic Sobolev inequality for a faithful state. -/
lemma quantum_mlsi (h : Network q r m g) (hp : ∀ a, 0 < ρ.p a) :
    m * g * relative e ρ q ≤ dissipation e ρ q r := by
  rw [relative_lift e ρ h.positive hp]
  refine modified_log_sobolev (edge_nonnegative e ρ h)
    (fun b => mul_nonneg (h.positive _).le (weights_nonneg _ _ _ _)) (lifted_mass e ρ h)
    (lifted_gap e ρ h) h.gpos.le (fun b => div_pos (hp _) (h.positive _))
    (ratio_mass e ρ h) h.mpos.le ?_
  intro b
  rw [← mul_div_assoc, div_le_one (h.positive _)]
  exact (mul_le_of_le_one_right h.mpos.le (eigen_le ρ _)).trans (h.floor _)

/-- A classical gap G suffices. Testing on singletons gives a common
intensity lower bound mG and hence an explicit entropy rate m²G. -/
lemma network_of_gap [Nontrivial ι] (hq : ∀ i, m ≤ q i) (hm : 0 < m)
    (hn : ∑ i, q i = 1) (hr : ∀ i j, 0 ≤ r i j)
    (hb : ∀ i j, q i * r i j = q j * r j i)
    (hg : Gap (fun i j => q i * r i j) q g) (hg0 : 0 < g) :
    Network q r m (m * g) := by
  classical
  have hp (i : ι) := hm.trans_le (hq i)
  have h1 : m ≤ 1 := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact (hq i).trans ((single_le_sum (f := q) (fun j _ => (hp j).le) (mem_univ i)).trans_eq hn)
  refine ⟨hm, mul_pos hm hg0, hq, hn, hr, hb, ?_, ?_⟩
  · intro x hx
    have hnn : 0 ≤ quadratic q x := sum_nonneg fun i _ => mul_nonneg (hp i).le (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hg0.le h1) hnn).trans (hg x hx)
  intro i
  obtain ⟨j,hj⟩ := exists_ne i
  have h2 : q j + q i ≤ 1 := by
    rw [← hn, ← sum_pair hj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => (hp k).le
  have he := gap_escape hp hn hb hg i
  nlinarith only [he, hr i i, mul_le_mul_of_nonneg_left (show m ≤ 1 - q i by
    linarith only [hq j,h2]) hg0.le]

/-! ## C. Entropy contraction -/

/-- A trajectory specified by the two families of frozen projector equations.
Only the eigenvalues, and not the choice of eigenvectors, need be continuous. -/
structure Flow (q : ι → ℝ) (r : ι → ι → ℝ) (ρ : ℝ → Density ι H) : Prop where
  /-- Continuous spectral labels on the physical half-line. -/
  spectral : ∀ a, ContinuousOn (fun s => (ρ s).p a) (Set.Ici 0)
  /-- Continuous energy populations. -/
  populations : ∀ i, ContinuousOn (fun s => read e (ρ s) i) (Set.Ici 0)
  /-- Energy projector test. -/
  row : ∀ s, 0 < s → ∀ i, HasDerivAt (fun u => read e (ρ u) i)
    (∑ a, flux e (ρ s) q r (i,a)) s
  /-- The eigenbasis at s is held fixed while u varies. -/
  col : ∀ s, 0 < s → ∀ a, HasDerivAt (fun u => read (ρ s).basis (ρ u) a)
    (∑ i, flux e (ρ s) q r (i,a)) s

variable {ρt : ℝ → Density ι H}

lemma faithful (h : Network q r m g) (hf : Flow e q r ρt) {s : ℝ} (hs : 0 < s)
    (a : ι) : 0 < (ρt s).p a := by
  let τ := ρt s
  have hz (b : ι × ι) (hb : ratio τ q b = 0) : flux e τ q r b = 0 := by
    obtain ⟨i,k⟩ := b
    have hk : τ.p k = 0 :=
      (div_eq_zero_iff.mp hb).resolve_right (h.positive i).ne'
    have hmin : IsLocalMin (fun u => read τ.basis (ρt u) k) s := by
      apply Filter.Eventually.of_forall
      intro u
      change read τ.basis τ k ≤ _
      rw [read_self, hk]
      exact read_pos _ _ _
    have ht := hmin.hasDerivAt_eq_zero (hf.col s hs k)
    have hn (j : ι) : 0 ≤ flux e τ q r (j,k) := by
      rw [flux_formula e τ h, hk, mul_zero, sub_zero]
      exact mul_nonneg (weights_nonneg _ _ _ _) (sum_nonneg fun l _ =>
        mul_nonneg (h.rates _ _) (read_pos _ _ _))
    exact (sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp ht i (mem_univ _)
  obtain ⟨i,hi⟩ : ∃ i, 0 < weights e τ i a := by
    by_contra! hh
    have he := sum_nonpos (s := univ) fun j _ => hh j
    rw [cols] at he
    norm_num at he
  have hpos := support (edge_nonnegative e τ h) (symmetry h.balance (weights e τ))
    (fun b => mul_nonneg (h.positive _).le (weights_nonneg _ _ _ _)) (lifted_mass e τ h)
    (lifted_gap e τ h) h.gpos (fun b => div_nonneg (τ.pos b.2) (h.positive b.1).le)
    (ratio_mass e τ h) hz (i,a) (mul_pos (h.positive i) hi)
  change 0 < τ.p a / q i at hpos
  exact (div_pos_iff_of_pos_right (h.positive i)).mp hpos

/-- Difference of expected log observables with the first basis fixed. -/
def frozen (q : ι → ℝ) (τ : Density ι H) :=
  (∑ a, read ρ.basis τ a * log (ρ.p a)) - ∑ i, read e τ i * log (q i)

lemma frozen_derivative (h : Network q r m g) (hf : Flow e q r ρt) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u => frozen e (ρt s) q (ρt u)) (-dissipation e (ρt s) q r) s := by
  have hp := faithful e h hf hs
  have hc := HasDerivAt.fun_sum (u := univ) fun a _ =>
    (hf.col s hs a).mul_const (log ((ρt s).p a))
  have hr := HasDerivAt.fun_sum (u := univ) fun i _ => (hf.row s hs i).mul_const (log (q i))
  unfold dissipation conductance
  rw [← pairing _ (symmetry h.balance (weights e (ρt s))), Fintype.sum_prod_type]
  convert hc.sub hr using 1 <;> try rfl
  simp only [ratio, log_div (hp _).ne' (h.positive _).ne', mul_sub, sum_sub_distrib, sum_mul, flux, conductance]
  rw [sum_comm]

/-- Full relative entropy contraction, allowing a singular initial density. -/
lemma contraction (h : Network q r m g) (hf : Flow e q r ρt) {t : ℝ} (ht : 0 ≤ t) :
    relative e (ρt t) q ≤ exp (-(m * g * t)) * relative e (ρt 0) q := by
  refine comparison (D := fun s => relative e (ρt s) q) ht ?_ ?_
  · have he (a : ι) := continuous_mul_log.comp_continuousOn (hf.spectral a)
    apply ContinuousOn.mono _ (Set.Icc_subset_Ici_self : Set.Icc 0 t ⊆ Set.Ici 0)
    exact (continuousOn_finsetSum _ fun a _ => he a).sub
      (continuousOn_finsetSum _ fun i _ => (hf.populations i).mul_const _)
  intro s hs
  refine ⟨fun u => frozen e (ρt s) q (ρt u), _, ?_, ?_,
    frozen_derivative e h hf hs.1, neg_le_neg (quantum_mlsi e _ h (faithful e h hf hs.1))⟩
  · simp only [frozen, relative, read_self]
  · intro u _
    exact sub_le_sub (tangent (ρt u) (ρt s) (faithful e h hf hs.1)) le_rfl

end QuantumRelaxation
