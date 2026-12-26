/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Order.WellFoundedSet
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.QuantumEntropy

/-!
# Sharp entropy constants from finite families of states

Finite sets of faithful states approximate the optimum simultaneously for all rates.

## i. Overview

Normalize the contributions of individual jumps by the relative entropy. Rounding these
nonnegative coordinates down gives vectors of naturals. Dickson's lemma gives finitely
many minimal vectors even though the unrounded coordinates can be unbounded.

## ii. Key results

- `finite_tests` produces a single family for every rate matrix at fixed reference.
- `sharp_constant` characterizes the greatest admissible coefficient.
- `matching_sequence` constructs asymptotic extremizers with quantitative errors.

## iii. Table of contents

- A. Finite lower covers
- B. Jump contributions
- C. Optimal coefficients

## iv. References

The normalization follows the imported quantum entropy inequality.
-/

@[expose] public section
noncomputable section

open Finset Real Filter Topology
namespace QuantumRelaxation

/-! ## A. Finite lower covers -/

private lemma lower_cover {X J : Type*} [Finite J] (f : X → J → ℝ)
    (hf : ∀ x i, 0 ≤ f x i) {δ : ℝ} (hd : 0 < δ) :
    ∃ s : Finset X, ∀ x, ∃ y ∈ s, ∀ i, f y i ≤ f x i + δ := by
  classical
  let v := fun x i => ⌊f x i / δ⌋₊
  let S := {z | Minimal (· ∈ Set.range v) z}
  have ha : IsAntichain (· ≤ ·) S := by
    intro x hx y hy hne hxy
    exact hne (le_antisymm hxy (hy.2 hx.1 hxy))
  have hs : S.Finite := ha.finite_of_partiallyWellOrderedOn
    (Set.isPWO_of_wellQuasiOrderedLE S)
  have hr (z : S) : ∃ x, v x = z.val := z.property.1
  choose w hw using hr
  let := hs.fintype
  refine ⟨univ.image w, fun x => ?_⟩
  obtain ⟨z,hz,hm⟩ := (Set.isPWO_of_wellQuasiOrderedLE (Set.range v)).exists_le_minimal
    (Set.mem_range_self x)
  let b : S := ⟨z,hm⟩
  refine ⟨w b, mem_image_of_mem _ (mem_univ _), fun i => ?_⟩
  have hle : v (w b) i ≤ v x i := by rw [hw]; exact hz i
  have hl : (v (w b) i : ℝ) ≤ f x i / δ :=
    (Nat.cast_le.mpr hle).trans (Nat.floor_le (div_nonneg (hf x i) hd.le))
  have hu : f (w b) i / δ < (v (w b) i : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hd] at hl
  rw [div_lt_iff₀ hd] at hu
  linarith

/-! ## B. Jump contributions -/

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H) (q : ι → ℝ)

/-- Faithful states with strictly positive relative entropy. -/
def Trial := {ρ : Density ι H // (∀ a, 0 < ρ.p a) ∧ 0 < relative e ρ q}

variable {e q}
open scoped Classical

/-- Contribution per unit rate, in units of relative entropy. -/
def cost (x : Trial e q) (k : ι × ι) :=
  dissipation e x.val q (fun i j => if (i,j) = k then 1 else 0) / relative e x.val q

private lemma dissip_nonneg (hq : ∀ i, 0 < q i) (ρ : Density ι H) (hp : ∀ i, 0 < ρ.p i)
    (r : ι → ι → ℝ) (hr : ∀ i j, 0 ≤ r i j) : 0 ≤ dissipation e ρ q r :=
  ReversibleFlow.production_nonneg (fun _ _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hq _).le (hr _ _)) (weights_nonneg e ρ _ _))
      (weights_nonneg e ρ _ _))
    (fun a _ h => log_lt_log (show 0 < ratio ρ q a from div_pos (hp _) (hq _)) h)

lemma cost_nonneg (hq : ∀ i, 0 < q i) (x : Trial e q) (k : ι × ι) : 0 ≤ cost x k :=
  div_nonneg (dissip_nonneg hq _ x.property.1 _ (by intros; split <;> norm_num))
    x.property.2.le

/-- Entropy production divided by relative entropy. -/
def score (r : ι → ι → ℝ) (x : Trial e q) :=
  dissipation e x.val q r / relative e x.val q

lemma score_sum (r : ι → ι → ℝ) (x : Trial e q) :
    score r x = ∑ k : ι × ι, r k.1 k.2 * cost x k := by
  unfold score cost dissipation ReversibleFlow.production
  simp only [← mul_div_assoc, ← sum_div]
  congr 2
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (a.1,b.1)]
  · simp [conductance, ReversibleFlow.Overlap.edge]
    ring
  · intro k _ hk
    simp [conductance, ReversibleFlow.Overlap.edge, Ne.symm hk]
  · simp

/-- Total intensity, including diagonal jumps. -/
def budget (r : ι → ι → ℝ) := ∑ k : ι × ι, r k.1 k.2

/-- A finite, rate-independent list approximates every score from below up to
an additive error proportional to the total intensity. -/
lemma finite_tests (e : OrthonormalBasis ι ℂ H) (hq : ∀ i, 0 < q i)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ s : Finset (Trial e q), ∀ x : Trial e q, ∃ y ∈ s, ∀ r : ι → ι → ℝ,
      (∀ i j, 0 ≤ r i j) → score r y ≤ score r x + δ * budget r := by
  obtain ⟨s,hs⟩ := lower_cover (cost (e := e)) (cost_nonneg hq) hd
  refine ⟨s, fun x => ?_⟩
  obtain ⟨y,hy,hl⟩ := hs x
  refine ⟨y,hy,fun r hr => ?_⟩
  rw [score_sum, score_sum, budget, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  simpa only [mul_add, mul_comm δ] using mul_le_mul_of_nonneg_left (hl k) (hr k.1 k.2)

/-! ## C. Optimal coefficients -/

/-- Entropy production bound for every faithful density, in the normalization
of the Heisenberg generator. -/
def Admissible (e : OrthonormalBasis ι ℂ H) (q : ι → ℝ) (r : ι → ι → ℝ) (c : ℝ) :=
  ∀ ρ : Density ι H, (∀ i, 0 < ρ.p i) → c * relative e ρ q ≤ dissipation e ρ q r

/-- The infimum excludes the equilibrium zero over zero. -/
def optimum (e : OrthonormalBasis ι ℂ H) (q : ι → ℝ) (r : ι → ι → ℝ) :=
  ⨅ x : Trial e q, score r x

variable {r : ι → ι → ℝ}

private lemma bounded (e : OrthonormalBasis ι ℂ H) (hq : ∀ i, 0 < q i)
    (hr : ∀ i j, 0 ≤ r i j) : BddBelow (Set.range (score (e := e) (q := q) r)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x,rfl⟩
  exact div_nonneg (dissip_nonneg hq _ x.property.1 r hr) x.property.2.le

lemma score_bound (hq : ∀ i, 0 < q i) (hr : ∀ i j, 0 ≤ r i j) (x : Trial e q) :
    optimum e q r ≤ score r x := ciInf_le (bounded e hq hr) x

lemma admissible_le [Nonempty (Trial e q)] {c : ℝ} (h : Admissible e q r c) :
    c ≤ optimum e q r := by
  refine le_ciInf fun x => (le_div_iff₀ x.property.2).mpr (h x.val x.property.1)

lemma trial_exists [Nontrivial ι] (e : OrthonormalBasis ι ℂ H)
    (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1) : Nonempty (Trial e q) := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  let p := fun k => (q k + if k = j then 1 else 0) / 2
  have hp (k) : 0 < p k := by unfold p; split <;> have := hq k <;> positivity
  have hsum : ∑ k, p k = 1 := by
    simp [p, ← sum_div, sum_add_distrib, hn]
  let ρ : Density ι H := ⟨e,p,fun k => (hp k).le,hsum⟩
  refine ⟨⟨ρ,hp,?_⟩⟩
  have he (k) : read e ρ k = p k := read_self ρ k
  simp only [relative, he, show ρ.p = p from rfl, sub_pos]
  have h : ∑ k, p k * log (q k) < ∑ k, (p k * log (p k) + q k - p k) := by
    apply sum_lt_sum
    · intro k _
      have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hq k) (hp k))) (hp k).le
      rw [log_div (hq k).ne' (hp k).ne', mul_sub (p k) (_ / _), mul_div_cancel₀ _ (hp k).ne'] at hl
      linarith
    refine ⟨i,mem_univ _,?_⟩
    have hne : q i / p i ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq (hp i).ne']
      simp only [p,hij, ite_false]
      linarith [hq i]
    have hl := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos (hq i) (hp i)) hne) (hp i)
    rw [log_div (hq i).ne' (hp i).ne', mul_sub (p i) (_ / _), mul_div_cancel₀ _ (hp i).ne'] at hl
    linarith
  simpa only [sum_sub_distrib, sum_add_distrib, hn, hsum, add_sub_cancel_right] using h

/-- The variational coefficient is admissible and dominates every other one. -/
lemma sharp_constant [Nontrivial ι] (e : OrthonormalBasis ι ℂ H) (hq : ∀ i, 0 < q i)
    (hn : ∑ i, q i = 1) (hr : ∀ i j, 0 ≤ r i j) :
    IsGreatest {c | Admissible e q r c} (optimum e q r) := by
  have := trial_exists e hq hn
  refine ⟨?_, fun _ h => admissible_le h⟩
  intro ρ hp
  have hD : 0 ≤ relative e ρ q :=
    sub_nonneg.mpr (tangent ρ ⟨e,q,fun i => (hq i).le,hn⟩ hq)
  rcases hD.eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact dissip_nonneg hq ρ hp r hr
  exact (le_div_iff₀ h).mp (score_bound hq hr (⟨ρ,hp,h⟩ : Trial e q))

/-- Finite minima enclose the exact optimum in an interval of known width. -/
lemma finite_enclosure [Nontrivial ι] (e : OrthonormalBasis ι ℂ H)
    (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ s : Finset (Trial e q), ∀ r : ι → ι → ℝ, (∀ i j, 0 ≤ r i j) →
      ∃ x ∈ s, (∀ y ∈ s, score r x ≤ score r y) ∧
        optimum e q r ≤ score r x ∧ score r x ≤ optimum e q r + δ * budget r := by
  have hne := trial_exists e hq hn
  obtain ⟨s,hs⟩ := finite_tests e hq hd
  obtain ⟨z,hz,_⟩ := hs (Classical.choice hne)
  refine ⟨s, fun r hr => ?_⟩
  obtain ⟨x,hx,hm⟩ := exists_min_image s (score r) ⟨z,hz⟩
  refine ⟨x,hx,hm,score_bound hq hr x,?_⟩
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun t => ?_
  obtain ⟨y,hy,hl⟩ := hs t
  exact sub_le_iff_le_add.mpr ((hm y hy).trans (hl r hr))

/-- Matching faithful states, with a common sequence of finite sets for all rates. -/
lemma matching_sequence [Nontrivial ι] (e : OrthonormalBasis ι ℂ H)
    (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1) :
    ∃ s : ℕ → Finset (Trial e q), ∀ r : ι → ι → ℝ, (∀ i j, 0 ≤ r i j) →
      ∃ x : ℕ → Trial e q, (∀ n, x n ∈ s n ∧ (∀ y ∈ s n, score r (x n) ≤ score r y) ∧
        score r (x n) ≤ optimum e q r + 1 / ((n : ℝ) + 1) * budget r) ∧
        Tendsto (fun n => score r (x n)) atTop (𝓝 (optimum e q r)) := by
  choose s hs using fun n : ℕ => finite_enclosure e hq hn
    (δ := 1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨s, fun r hr => ?_⟩
  choose x hx hm hl hu using fun n => hs n r hr
  refine ⟨x, fun n => ⟨hx n, hm n, hu n⟩, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ?_ hl hu⟩
  simpa using (tendsto_const_nhds (x := optimum e q r)).add
    (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (budget r))

end QuantumRelaxation
