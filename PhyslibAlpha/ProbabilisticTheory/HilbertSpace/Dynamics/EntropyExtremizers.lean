/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.OptimalEntropy

/-!
# Compactness of entropy extremizers

A minimizing sequence cannot escape to a singular density at positive gap.

## i. Overview

Take a subsequence of spectral resolutions. A positive edge crossing from a
positive limiting ratio to zero would force unbounded entropy production.
The lifted gap excludes a nontrivial cut without such edges.

## ii. Key results

- `faithful_limit` rules out singular limits.
- `extremizer_dichotomy` describes the only possible obstruction to attainment.

## iii. Table of contents

- A. Spectral compactness
- B. Boundary exclusion
- C. Attainment

## iv. References

Uses the support criterion for reversible overlap networks.
-/

@[expose] public section
noncomputable section

open Finset Real Filter Topology ReversibleFlow ReversibleFlow.Overlap
namespace QuantumRelaxation

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {e : OrthonormalBasis ι ℂ H} {q : ι → ℝ} {r : ι → ι → ℝ} {m g : ℝ}

/-! ## A. Spectral compactness -/

/-- Coordinatewise convergence of spectral resolutions. -/
structure Resolves (x : ℕ → Density ι H) (ρ : Density ι H) : Prop where
  /-- Eigenvectors. -/
  vectors : ∀ i, Tendsto (fun n => (x n).basis i) atTop (𝓝 (ρ.basis i))
  /-- Eigenvalues. -/
  values : ∀ i, Tendsto (fun n => (x n).p i) atTop (𝓝 (ρ.p i))

lemma spectral_subsequence (x : ℕ → Density ι H) :
    ∃ ρ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Resolves (x ∘ φ) ρ := by
  classical
  have : FiniteDimensional ℂ H := Module.Finite.of_basis (x 0).basis.toBasis
  have := FiniteDimensional.proper ℂ H
  have hk := (isCompact_univ_pi (fun _ : ι => isCompact_sphere (0 : H) 1)).prod
    (isCompact_univ_pi (fun _ : ι => isCompact_Icc (a := (0 : ℝ)) (b := 1)))
  let y := fun n => ((fun i => (x n).basis i), (x n).p)
  obtain ⟨⟨v,p⟩,hm,φ,hφ,hl⟩ := hk.tendsto_subseq (x := y) fun n =>
    ⟨fun i _ => by simp [y],fun i _ => ⟨(x n).pos i,eigen_le _ i⟩⟩
  have hv (i) : Tendsto (fun n => (x (φ n)).basis i) atTop (𝓝 (v i)) :=
    tendsto_pi_nhds.mp (show Tendsto (fun n => (y (φ n)).1) atTop (𝓝 v) from hl.fst_nhds) i
  have hp (i) : Tendsto (fun n => (x (φ n)).p i) atTop (𝓝 (p i)) :=
    tendsto_pi_nhds.mp (show Tendsto (fun n => (y (φ n)).2) atTop (𝓝 p) from hl.snd_nhds) i
  have ho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    apply tendsto_nhds_unique ((hv i).inner (𝕜 := ℂ) (hv j))
    simp only [orthonormal_iff_ite.mp (x _).basis.orthonormal]
    exact tendsto_const_nhds
  have hs := ho.linearIndependent.span_eq_top_of_card_eq_finrank'
    (Module.finrank_eq_card_basis (x 0).basis.toBasis).symm
  have hn : ∑ i, p i = 1 := by
    apply tendsto_nhds_unique (tendsto_finsetSum univ (fun i _ => hp i))
    simp only [Density.norm]
    exact tendsto_const_nhds
  refine ⟨⟨OrthonormalBasis.mk ho hs.ge,p,fun i => (hm.2 i (Set.mem_univ _)).1,hn⟩,
    φ,hφ,?_,hp⟩
  simpa only [OrthonormalBasis.coe_mk, Function.comp_apply] using hv

variable {x : ℕ → Density ι H} {ρ : Density ι H}

private lemma weight_limit (hx : Resolves x ρ) (i a : ι) :
    Tendsto (fun n => weights e (x n) i a) atTop (𝓝 (weights e ρ i a)) :=
  ((tendsto_const_nhds.inner (𝕜 := ℂ) (hx.vectors a)).norm.pow 2)

lemma entropy_limit (hx : Resolves x ρ) :
    Tendsto (fun n => relative e (x n) q) atTop (𝓝 (relative e ρ q)) := by
  unfold relative read
  refine Tendsto.sub (tendsto_finsetSum _ fun i _ => ?_)
    (tendsto_finsetSum _ fun i _ => Tendsto.mul_const _ (tendsto_finsetSum _ fun a _ =>
      (weight_limit hx i a).mul (hx.values a)))
  exact (continuous_mul_log.tendsto _).comp (hx.values i)

/-! ## B. Boundary exclusion -/

private lemma edge_bound (h : Network q r m g) (hp : ∀ i, 0 < ρ.p i) (i j : ι × ι) :
    conductance e ρ q r i j * ((ratio ρ q i - ratio ρ q j) *
      (log (ratio ρ q i) - log (ratio ρ q j))) ≤ 2 * dissipation e ρ q r := by
  let u := ratio ρ q
  let f := fun a b => conductance e ρ q r a b * ((u a - u b) * (log (u a) - log (u b)))
  have hu (a) : 0 < u a := div_pos (hp _) (h.positive _)
  have hf (a b) : 0 ≤ f a b := by
    apply mul_nonneg (edge_nonnegative e ρ h a b)
    rcases le_total (u a) (u b) with hl | hl
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hl)
        (sub_nonpos.mpr (log_le_log (hu a) hl))
    exact mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (log_le_log (hu b) hl))
  change f i j ≤ 2 * ((∑ a, ∑ b, f a b) / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact (single_le_sum (f := f i) (fun k _ => hf i k) (mem_univ j)).trans
    (single_le_sum (f := fun a => ∑ b, f a b) (fun a _ => sum_nonneg fun b _ => hf a b)
      (mem_univ i))

private lemma c_limit (hx : Resolves x ρ) (i j : ι × ι) :
    Tendsto (fun n => conductance e (x n) q r i j) atTop (𝓝 (conductance e ρ q r i j)) :=
  ((weight_limit hx i.1 i.2).const_mul _).mul (weight_limit hx j.1 j.2)

private lemma ratio_limit (hx : Resolves x ρ) (i : ι × ι) :
    Tendsto (fun n => ratio (x n) q i) atTop (𝓝 (ratio ρ q i)) :=
  (hx.values i.2).div_const _

private lemma no_crossing (h : Network q r m g) (hx : Resolves x ρ)
    (hp : ∀ n i, 0 < (x n).p i) {d : ℝ}
    (hd : Tendsto (fun n => dissipation e (x n) q r) atTop (𝓝 d))
    (i j : ι × ι) (hi : ratio ρ q i = 0) (hj : 0 < ratio ρ q j) :
    conductance e ρ q r j i = 0 := by
  by_contra he
  have hc := (edge_nonnegative e ρ h j i).lt_of_ne (Ne.symm he)
  have hu (n k) : 0 < ratio (x n) q k := div_pos (hp _ _) (h.positive _)
  have hl : Tendsto (fun n => ratio (x n) q i / ratio (x n) q j) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => div_pos (hu n i) (hu n j)⟩
    simpa only [hi,zero_div] using! (ratio_limit (q := q) hx i).div (ratio_limit hx j) hj.ne'
  have ht : Tendsto (fun n => log (ratio (x n) q j) - log (ratio (x n) q i)) atTop atTop := by
    refine (tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp hl)).congr'
      (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, log_div (hu n i).ne' (hu n j).ne', neg_sub]
  have hdif := (ratio_limit (q := q) hx j).sub (ratio_limit (q := q) hx i)
  have ht' := (c_limit (e := e) (q := q) (r := r) hx j i).pos_mul_atTop hc
    (hdif.pos_mul_atTop (sub_pos.mpr (by rw [hi]; exact hj)) ht)
  have hf := tendsto_atTop_mono (fun n => edge_bound (e := e) h (hp n) j i) ht'
  obtain ⟨n,hn,hn'⟩ := ((hf.eventually (eventually_gt_atTop (2 * d + 1))).and
    ((hd.const_mul 2).eventually (gt_mem_nhds (by linarith : 2 * d < 2 * d + 1)))).exists
  exact (not_lt_of_ge hn.le) hn'

/-- Bounded limiting dissipation forces every limiting eigenvalue to be positive. -/
lemma faithful_limit (h : Network q r m g) (hx : Resolves x ρ)
    (hp : ∀ n i, 0 < (x n).p i) {d : ℝ}
    (hd : Tendsto (fun n => dissipation e (x n) q r) atTop (𝓝 d)) (a : ι) :
    0 < ρ.p a := by
  have hz (i : ι × ι) (hi : ratio ρ q i = 0) :
      inflow (conductance e ρ q r) (ratio ρ q) i = 0 := by
    apply sum_eq_zero
    intro j _
    rcases (show 0 ≤ ratio ρ q j from div_nonneg (ρ.pos _) (h.positive _).le).eq_or_lt with hj | hj
    · rw [hi, ← hj, sub_self, mul_zero]
    rw [show conductance e ρ q r i j = conductance e ρ q r j i from
      symmetry h.balance (weights e ρ) i j, no_crossing h hx hp hd i j hi hj, zero_mul]
  obtain ⟨i,hi⟩ : ∃ i, 0 < weights e ρ i a := by
    by_contra! hh
    have hl := sum_nonpos (s := univ) fun i _ => hh i
    rw [cols] at hl
    norm_num at hl
  have hr := support (edge_nonnegative e ρ h) (symmetry h.balance (weights e ρ))
    (fun b => mul_nonneg (h.positive _).le (weights_nonneg _ _ _ _)) (lifted_mass e ρ h)
    (lifted_gap e ρ h) h.gpos (fun b => div_nonneg (ρ.pos b.2) (h.positive b.1).le)
    (ratio_mass e ρ h) hz (i,a) (mul_pos (h.positive i) hi)
  exact (div_pos_iff_of_pos_right (h.positive i)).mp hr

/-! ## C. Attainment -/

/-- Entropy production is continuous at faithful spectral resolutions. -/
lemma dissipation_limit (hx : Resolves x ρ) (hq : ∀ i, 0 < q i)
    (hp : ∀ i, 0 < ρ.p i) :
    Tendsto (fun n => dissipation e (x n) q r) atTop (𝓝 (dissipation e ρ q r)) := by
  have ht (i) := ratio_limit (q := q) hx i
  have hl (i) := (ht i).log (div_pos (hp i.2) (hq i.1)).ne'
  unfold dissipation production
  exact (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (c_limit hx i j).mul (((ht i).sub (ht j)).mul ((hl i).sub (hl j)))).div_const _

/-- A convergent minimizing sequence has a faithful limit saturating the inequality. -/
lemma extremal_limit (h : Network q r m g) (z : ℕ → Trial e q)
    (hz : Tendsto (fun n => score r (z n)) atTop (𝓝 (optimum e q r)))
    (hx : Resolves (fun n => (z n).val) ρ) :
    (∀ i, 0 < ρ.p i) ∧ dissipation e ρ q r = optimum e q r * relative e ρ q := by
  have hd : Tendsto (fun n => dissipation e (z n).val q r) atTop
      (𝓝 (optimum e q r * relative e ρ q)) := by
    refine (hz.mul (entropy_limit hx)).congr' (Eventually.of_forall fun n => ?_)
    exact div_mul_cancel₀ _ (z n).property.2.ne'
  have hp := faithful_limit h hx (fun n => (z n).property.1) hd
  exact ⟨hp,tendsto_nhds_unique (dissipation_limit hx h.positive hp) hd⟩

/-- Either a nonstationary faithful extremizer exists or every minimizing sequence
has relative entropy tending to zero. -/
lemma extremizer_dichotomy (e : OrthonormalBasis ι ℂ H) (h : Network q r m g) :
    (∃ z : Trial e q, score r z = optimum e q r) ∨
    ∀ z : ℕ → Trial e q, Tendsto (fun n => score r (z n)) atTop (𝓝 (optimum e q r)) →
      Tendsto (fun n => relative e (z n).val q) atTop (𝓝 0) := by
  classical
  by_cases ha : ∃ z : Trial e q, score r z = optimum e q r
  · exact Or.inl ha
  right
  intro z hz
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hf
  obtain ⟨φ,hφ,hh⟩ := extraction_of_frequently_atTop (not_eventually.mp hf)
  obtain ⟨τ,ψ,hψ,ht⟩ := spectral_subsequence (fun n => (z (φ n)).val)
  have hl : ε ≤ relative e τ q := by
    apply ge_of_tendsto (entropy_limit ht)
    refine Eventually.of_forall fun n => ?_
    simpa only [Function.comp_apply, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (z (φ (ψ n))).property.2] using le_of_not_gt (hh (ψ n))
  obtain ⟨hp,he⟩ := extremal_limit h (fun n => z (φ (ψ n)))
    ((hz.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop) ht
  exact ha ⟨⟨τ,hp,hε.trans_le hl⟩,(div_eq_iff (hε.trans_le hl).ne').mpr he⟩

end QuantumRelaxation
