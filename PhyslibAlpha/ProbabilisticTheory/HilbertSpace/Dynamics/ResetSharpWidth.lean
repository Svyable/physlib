/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetCompactness

/-!
# Sharp adaptive width of the uniform reset tests

## i. Overview

Width counts eigenvalue entries differing from uniform equilibrium, irrespective
of the basis and allowing repeated values. Every proper width misses some
rational rate even if the probes depend arbitrarily on the query. Using all
entries recovers the entire grid.

## ii. Key results

- `proper_margin` is a strict gap for all proper spectra at once.
- `sharp_width` characterizes completeness for the executable state tests.

## iii. Table of contents

- A. Proper spectra
- B. Rational width
- C. Completeness

## iv. References

Uses the compactness margin and the grid refutation theorem.
-/

@[expose] public section
open Finset
namespace QuantumRelaxation.UniformReset
open Grid

variable {ι H : Type*} [Fintype ι] [Nontrivial ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H) {u : ℝ}

/-! ## A. Proper spectra -/

local notation "Q" => (fun _ : ι => u)
local notation "R" => (refresh Q)

lemma proper_margin (hu : 0 < u) (hn : ∑ _i : ι, u = 1) :
    ∃ t : ℚ, optimum e Q R < t ∧
      ∀ x : Trial e Q, (∃ i, x.val.p i = u) → (t : ℝ) ≤ score R x := by
  classical
  by_cases hc : 2 < Fintype.card ι
  · obtain ⟨i,j,k,hij,hik,hjk⟩ := Fintype.two_lt_card_iff.mp hc
    obtain ⟨δ,hd,hs⟩ := separation hu hn (below_two e hu hn hij hik hjk)
    obtain ⟨t,ht,ht'⟩ := exists_rat_btwn (lt_add_of_pos_right (optimum e Q R) hd)
    refine ⟨t,ht,?_⟩
    rintro x ⟨a,ha⟩
    by_contra! hh
    have hl := hs x (hh.trans ht') a
    rw [ha,sub_self,abs_zero] at hl
    exact hd.not_ge hl
  obtain ⟨t,ht⟩ := exists_rat_gt (optimum e Q R)
  refine ⟨t,ht,?_⟩
  rintro x ⟨i,hi⟩
  have hf (j) : x.val.p j = u := by
    by_cases hj : i = j
    · exact hj ▸ hi
    have hfull : ({i,j} : Finset ι) = univ := by
      apply eq_univ_of_card
      have hh := card_le_univ ({i,j} : Finset ι)
      rw [card_pair_eq_two_iff.mpr hj] at hh ⊢
      omega
    have hx := x.val.norm
    rw [← hfull,sum_pair hj,hi] at hx
    rw [← hfull,sum_pair hj] at hn
    linarith
  have hh := x.property.2
  rw [(spectral e hu hn x.val x.property.1).1] at hh
  simp [entropy,hf,hu.ne'] at hh

/-! ## B. Rational width -/

variable [DecidableEq ι]

/-- The number of changed eigenvalue entries after normalization. -/
def width (c : Code ι) :=
  (univ.filter fun i => probability c i ≠ base ι i).card

lemma width_le (c : Code ι) : width c ≤ Fintype.card ι := card_le_univ _

lemma unchanged_of_lt (c : Code ι) (hc : width c < Fintype.card ι) :
    ∃ i, (state e c).p i = 1 / (Fintype.card ι : ℝ) := by
  obtain ⟨i,hi⟩ : ∃ i, probability c i = base ι i := by
    by_contra! hh
    simp [width,hh] at hc
  exact ⟨i,by rw [← probability_correct,hi]; simp [base]⟩

/-! ## C. Completeness -/

/-- All allowed probes may be chosen after seeing the proposed rational rate. -/
def Complete (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :=
  ∀ t : ℚ, (∀ c : Code ι, width c ≤ k →
    passes (base ι) (fun _ => base ι) t c = true) →
    ∀ n, level (base ι) (fun _ => base ι) t n = true

include e in
lemma sharp_width (k : ℕ) : Complete ι k ↔ Fintype.card ι ≤ k := by
  constructor
  · intro h
    by_contra! hk
    let v : ℝ := 1 / (Fintype.card ι : ℝ)
    have hv : 0 < v := by unfold v; positivity
    have hn : ∑ _i : ι, v = 1 := base_norm
    let q := fun _ : ι => v
    have hq : (fun i => (base ι i : ℝ)) = q := by
      funext i
      simp [q,v,base]
    obtain ⟨t,ht,hs⟩ := proper_margin e hv hn
    have ha : Admissible e q (refresh q) t := by
      have he := all_levels_iff e (base ι) (fun _ => base ι) t base_pos (fun i j => mul_comm _ _)
      rw [hq] at he
      apply he.mp
      apply h
      intro c hc
      rw [passes_iff e _ _ _ _ base_pos (fun i j => mul_comm _ _),hq]
      let ρ := state e c
      have hp : ∀ i, 0 < ρ.p i := state_pos e c
      have hd : 0 ≤ relative e ρ q :=
        sub_nonneg.mpr (tangent ρ ⟨e,q,fun _ => hv.le,hn⟩ (fun _ => hv))
      rcases hd.eq_or_lt with hz | hz
      · have hh := quantum_mlsi e ρ (reset_network hv (fun _ : ι => le_rfl) hn) hp
        change (t:ℝ) * relative e ρ q ≤ dissipation e ρ q (refresh q)
        change v * 1 * relative e ρ q ≤ dissipation e ρ q (refresh q) at hh
        rwa [← hz,mul_zero] at hh ⊢
      exact (le_div_iff₀ hz).mp (hs ⟨ρ,hp,hz⟩ (unchanged_of_lt e c (hc.trans_lt hk)))
    exact ht.not_ge ((sharp_constant e (fun _ : ι => hv) hn
      (fun _ _ => hv.le : ∀ i j, 0 ≤ refresh q i j)).2 ha)
  intro hk t h n
  rw [level,decide_eq_true_eq]
  exact fun c _ => h c ((width_le c).trans hk)

end QuantumRelaxation.UniformReset
