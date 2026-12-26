/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetShape

/-!
# A single rational parameter suffices for uniform reset

## i. Overview

Choose one fixed distinguished eigenvector. Give it a rational weight above
one and all other vectors weight one, then normalize. Testing this family
alone is equivalent to the full quantum inequality in dimension at least three.

## ii. Key results

- `ray_complete` removes basis choices and all but one spectral parameter.
- `ray_levels` equates the restricted search with the original grid.

## iii. Table of contents

- A. Approximation
- B. Completeness

## iv. References

Uses the two multiplicities from ResetShape.
-/

@[expose] public section
open Finset Filter Topology
namespace QuantumRelaxation.UniformReset
open Grid
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H)

/-! ## A. Approximation -/

/-- Only a ratio is required. The distinguished index stays fixed. -/
def ray (i : ι) (a : ℚ) : Code ι := ([],fun j => if j = i then a else 1)

variable [Nontrivial ι]

private lemma ray_limit {p : ι → ℝ} (hp : ∀ i, 0 < p i) (hn : ∑ i, p i = 1)
    {i : ι} {y : ℝ} (hy : 0 < y) (hi : y < p i) (hs : ∀ j, j ≠ i → p j = y) :
    ∃ a : ℕ → ℚ, (∀ᶠ n in atTop, 1 < a n) ∧
      Resolves (fun n => state e (ray i (a n))) ⟨e,p,fun j => (hp j).le,hn⟩ := by
  obtain ⟨a,ha⟩ := rationals (p i/y)
  have hx : ∀ᶠ n in atTop, 1 < a n := by
    filter_upwards [ha.eventually (lt_mem_nhds ((one_lt_div hy).mpr hi))] with n h
    exact_mod_cast h
  have ht (j) : Tendsto (fun n => (positive ((ray i (a n)).2 j) : ℝ)) atTop
      (𝓝 (p j / y)) := by
    by_cases hj : j = i
    · subst j
      refine ha.congr' ?_
      filter_upwards [hx] with n h
      simp [ray,positive,zero_lt_one.trans h]
    simp [ray,hj,positive,hs j hj,hy.ne']
  have hu := tendsto_finsetSum univ fun j _ => ht j
  rw [← sum_div,hn] at hu
  refine ⟨a,hx,fun _ => tendsto_const_nhds,fun j => ?_⟩
  have hv := (ht j).div hu (by positivity)
  rw [show p j / y / (1/y) = p j by field_simp] at hv
  exact hv

/-! ## B. Completeness -/

lemma ray_complete (hc : 2 < Fintype.card ι) (i : ι) {u : ℝ}
    (hu : 0 < u) (hn : ∑ _i : ι, u = 1) (t : ℝ) :
    Admissible e (fun _ => u) (refresh fun _ => u) t ↔
    ∀ a : ℚ, 1 < a → t * relative e (state e (ray i a)) (fun _ => u) ≤
      dissipation e (state e (ray i a)) (fun _ => u) (refresh fun _ => u) := by
  refine ⟨fun h a _ => h _ (state_pos e _),fun h => ?_⟩
  obtain ⟨p,hp,h1,he,hd,j,y,hy,hlo,hhi,hs⟩ := attained_shape e hu hn hc
  let σ := Equiv.swap i j
  let q := p ∘ σ
  have hq (k) : 0 < q k := hp _
  have h2 : ∑ k, q k = 1 := (Equiv.sum_comp σ p).trans h1
  have h3 : y < q i := by simpa [q,σ] using hlo.trans hhi
  have h4 (k) (hk : k ≠ i) : q k = y := by
    apply hs
    have hji : σ i = j := Equiv.swap_apply_left _ _
    exact fun hkj => hk (σ.injective (hkj.trans hji.symm))
  obtain ⟨a,ha,hx⟩ := ray_limit e hq h2 hy h3 h4
  let ρ : Density ι H := ⟨e,q,fun k => (hq k).le,h2⟩
  have ht : t * relative e ρ (fun _ => u) ≤ dissipation e ρ (fun _ => u) (refresh fun _ => u) :=
    le_of_tendsto_of_tendsto ((entropy_limit hx).const_mul t)
      (dissipation_limit hx (fun _ => hu) hq) (ha.mono fun n h' => h _ h')
  obtain ⟨hf,hg⟩ := spectral e hu hn ρ hq
  rw [hf,hg] at ht
  have hf' : entropy u ρ.p = entropy u p := Equiv.sum_comp σ (fun k => p k * Real.log (p k/u))
  have hg' : loss u ρ.p = loss u p := Equiv.sum_comp σ (fun k => (p k-u) * Real.log (p k/u))
  rw [hf',hg',he] at ht
  have hl := le_of_mul_le_mul_right ht hd
  have hr := reset_network hu (fun _ : ι => le_rfl) hn
  intro τ hτ
  have hD : 0 ≤ relative e τ (fun _ => u) :=
    sub_nonneg.mpr (tangent τ ⟨e,fun _ => u,fun _ => hu.le,hn⟩ (fun _ => hu))
  exact (mul_le_mul_of_nonneg_right hl hD).trans
    ((sharp_constant e hr.positive hn hr.rates).1 τ hτ)

/-- A finite level of the scalar search. -/
def rayLevel (i : ι) (t : ℚ) (n : ℕ) :=
  decide (∀ a ∈ alphabet n, 1 < a →
    passes (base ι) (fun _ => base ι) t (ray i a) = true)

include e in
lemma ray_levels (hc : 2 < Fintype.card ι) (i : ι) (t : ℚ) :
    (∀ n, rayLevel i t n = true) ↔ (∀ n, level (base ι) (fun _ => base ι) t n = true) := by
  have hb (j k : ι) : base ι j * base ι k = base ι k * base ι j := mul_comm _ _
  have hh : (fun j => (base ι j : ℝ)) = (fun _ : ι => (1:ℝ)/Fintype.card ι) := by
    funext j
    simp [base]
  rw [all_levels_iff e _ _ _ base_pos hb,hh]
  change _ ↔ Admissible e _ (refresh fun _ => 1/Fintype.card ι) _
  rw [ray_complete e hc i (by positivity) base_norm]
  simp only [rayLevel,decide_eq_true_eq]
  constructor
  · intro h a ha
    obtain ⟨n,hn⟩ := (alphabet_exhausts a).exists
    have hl := (passes_iff e _ _ _ _ base_pos hb).mp (h n a hn ha)
    rw [hh] at hl
    exact hl
  intro h n a _ ha
  rw [passes_iff e _ _ _ _ base_pos hb,hh]
  exact h a ha

include e in
/-- One rational rate separates every proper probe from a single full-width
probe at the prescribed index. -/
lemma sharp_ray (hc : 2 < Fintype.card ι) (i : ι) :
    ∃ t : ℚ, (∀ c : Code ι, width c < Fintype.card ι →
      passes (base ι) (fun _ => base ι) t c = true) ∧
      ∃ a : ℚ, 1 < a ∧ width (ray i a) = Fintype.card ι ∧
        passes (base ι) (fun _ => base ι) t (ray i a) = false := by
  have hh : ¬ Complete ι (Fintype.card ι - 1) :=
    mt (sharp_width e _).mp (by omega)
  unfold Complete at hh
  obtain ⟨t,ht⟩ := not_forall.mp hh
  obtain ⟨hp,hf⟩ := not_imp.mp ht
  have hn := mt (ray_levels e hc i t).mp hf
  obtain ⟨n,hn⟩ := not_forall.mp hn
  rw [rayLevel,decide_eq_true_eq] at hn
  obtain ⟨a,ha'⟩ := not_forall.mp hn
  obtain ⟨_,hh'⟩ := not_imp.mp ha'
  obtain ⟨ha,hr⟩ := not_imp.mp hh'
  refine ⟨t,fun c h => hp c (by omega),a,ha,?_,?_⟩
  · have hw := width_le (ray i a)
    by_contra hne
    have hpass := hp (ray i a) (by omega)
    exact hr hpass
  rw [← Bool.not_eq_true]
  exact hr

end QuantumRelaxation.UniformReset
