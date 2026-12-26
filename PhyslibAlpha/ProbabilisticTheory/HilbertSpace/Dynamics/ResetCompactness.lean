/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropyExtremizers
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetVariation

/-!
# Separation of near-optimal reset spectra from unchanged coordinates

## i. Overview

The relative entropy quotient is singular at equilibrium. A local lower
bound excludes this point from every minimizing sequence below rate two.
Compactness then promotes the stationary equation to uniform separation.

## ii. Key results

- `limit_moves` applies to any convergent minimizing sequence.
- `separation` gives a common margin for the rate and every eigenvalue.

## iii. Table of contents

- A. Local lower bound
- B. Compactness and separation

## iv. References

Uses the spectral compactness theorem of EntropyExtremizers.
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology
namespace QuantumRelaxation.UniformReset

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {u : ℝ} {e : OrthonormalBasis ι ℂ H}

/-! ## A. Local lower bound -/

lemma local_bound (hu : 0 < u) (hn : ∑ _i : ι, u = 1) (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (ht : ∑ i, p i = 1) {b : ℝ} (hb : 0 < b)
    (hc : ∀ i, log (p i/u) ≤ b) :
    (1 + 1 / (b + 1)) * entropy u p ≤ loss u p := by
  have h (i : ι) :
      (b+2) * (p i * log (p i/u)) ≤
        (b+1) * ((p i-u)*log (p i/u)) + (b+2) * (p i-u) := by
    have hh := mul_le_mul_of_nonneg_left (bounded_ratio (div_pos (hp i) hu)
      hb.le (hc i)) hu.le
    simp only [mul_sub,← mul_assoc,mul_div_cancel₀ _ hu.ne',mul_one] at hh
    have he : u * (1+b) * (p i/u) = (1+b)*p i := by field_simp
    linarith [he]
  have hs := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_sub_distrib,ht,hn] at hs
  unfold entropy loss
  field_simp
  linarith

/-! ## B. Compactness and separation -/

variable [Nontrivial ι]

local notation "Q" => (fun _ : ι => u)
local notation "R" => (refresh Q)

lemma limit_moves (hu : 0 < u) (hn : ∑ _i : ι, u = 1)
    (ht : optimum e Q R < 2) (z : ℕ → Trial e Q)
    (hz : Tendsto (fun n => score R (z n)) atTop (𝓝 (optimum e Q R)))
    {ρ : Density ι H} (hx : Resolves (fun n => (z n).val) ρ) :
    ∀ i, ρ.p i ≠ u := by
  have h := reset_network hu (fun _ : ι => le_rfl) hn
  obtain ⟨hp,he⟩ := extremal_limit h z hz hx
  obtain ⟨hd,hi⟩ := spectral e hu hn ρ hp
  rw [hd,hi] at he
  have ha := (diagonal_iff e hu hn _).mp (sharp_constant e h.positive hn h.rates).1
  intro i hfix
  have hf := no_unchanged hu hn ht hp ρ.norm ha he ⟨i,hfix⟩
  let b := 2 - optimum e Q R
  have hb : 0 < b := sub_pos.mpr ht
  have hl : optimum e Q R < 1 + 1 / (b + 1) := by
    have hden : 0 < b+1 := by positivity
    rw [add_comm (1 : ℝ),← sub_lt_iff_lt_add]
    rw [lt_div_iff₀ hden]
    have heq : optimum e Q R = 2-b := by unfold b; ring
    rw [heq]
    nlinarith [sq_pos_of_pos hb]
  have hc : ∀ᶠ n in atTop, ∀ j, log ((z n).val.p j/u) ≤ b := by
    apply eventually_all.mpr
    intro j
    have hv := ((hx.values j).div_const u).log (div_pos (hp j) hu).ne'
    rw [hf j,div_self hu.ne',log_one] at hv
    exact hv.eventually (ge_mem_nhds hb)
  obtain ⟨n,hc',hl'⟩ := (hc.and (hz.eventually (gt_mem_nhds hl))).exists
  apply (not_le.mpr hl')
  rw [score,le_div_iff₀ (z n).property.2]
  obtain ⟨hD,hI⟩ := spectral e hu hn (z n).val (z n).property.1
  rw [hD,hI]
  exact local_bound hu hn _ (z n).property.1 (z n).val.norm hb hc'

lemma separation (hu : 0 < u) (hn : ∑ _i : ι, u = 1)
    (ht : optimum e Q R < 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Trial e Q, score R x < optimum e Q R + δ →
      ∀ i, δ ≤ |x.val.p i - u| := by
  by_contra! hf
  let d (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)
  choose z hz using fun n => hf (d n) (by unfold d; positivity)
  choose i hi using fun n => (hz n).2
  have h := reset_network hu (fun _ : ι => le_rfl) hn
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun n => score R (z n)) atTop (𝓝 (optimum e Q R)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n => score_bound h.positive h.rates (z n)) (fun n => (hz n).1.le)
    simpa using hd.const_add (optimum e Q R)
  obtain ⟨ρ,φ,hφ,hx⟩ := spectral_subsequence (fun n => (z n).val)
  have hm := limit_moves hu hn ht (fun n => z (φ n)) (hl.comp hφ.tendsto_atTop) hx
  have he : ∀ᶠ n in atTop, ∀ j, d (φ n) < |(z (φ n)).val.p j - u| := by
    apply eventually_all.mpr
    intro j
    exact (hd.comp hφ.tendsto_atTop).eventually_lt ((hx.values j).sub_const u).abs
      (abs_pos.mpr (sub_ne_zero.mpr (hm j)))
  obtain ⟨n,hn'⟩ := he.exists
  exact (hi (φ n)).not_ge (hn' (i (φ n))).le

end QuantumRelaxation.UniformReset
