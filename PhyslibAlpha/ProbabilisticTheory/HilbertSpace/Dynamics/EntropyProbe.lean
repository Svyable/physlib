/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropyFinite

/-!
# A complete adaptive rational probe for the uniform qubit

## i. Overview

Choose a basis by comparing the sum of dephasing rates with twice the
exchange rate. The coherent branch needs only one rational unitary gate.
When the proposed rate is too large its excess determines a nonzero bias.

## ii. Key results

- `probe_iff` reduces all levels of rational state tests to a single test
  chosen as a function of the network and proposed rate.

## iii. Table of contents

- A. Executable probe
- B. Analytic verification
- C. Completeness

## iv. References

Uses the strict binary entropy estimate and the Gaussian rational grid.
-/

@[expose] public section
open Finset
namespace QuantumRelaxation.Blindness
open Grid Qubit

/-! ## A. Executable probe -/

/-- Rational exchange and site dephasing intensities. -/
def matrix (a b c : ℚ) (i j : Fin 2) := if i = j then (if i = 0 then b else c) else a

/-- The rational threshold to use in the bias. -/
def limitRate (a b c : ℚ) := min (4*a) (2*a+b+c)

/-- A single gate gives the required equal overlap. -/
def basisWord (a b c : ℚ) : List (Gate (Fin 2)) :=
  if 4*a ≤ 2*a+b+c then [] else [(fun _ => (1,0),1)]

/-- Below threshold the state has equal eigenvalues. -/
def offset (a b c t : ℚ) :=
  if limitRate a b c < t then (t - limitRate a b c) / (2*t) else 0

/-- The probe depends on t, in contrast to a fixed list of states. -/
def probe (a b c t : ℚ) : Code (Fin 2) :=
  (basisWord a b c,fun i => if i = 0 then 1 + offset a b c t else 1 - offset a b c t)

/-! ## B. Analytic verification -/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis (Fin 2) ℂ H)

lemma rate_cast (a b c : ℚ) : (limitRate a b c : ℝ) = sharp a b c := by
  simp [limitRate,sharp]

lemma probe_factor (a b c t : ℚ) :
    4 * factor a b c (weights e (state e (probe a b c t)) 0 0) = sharp a b c := by
  rw [← overlap_correct]
  by_cases h : 4*a ≤ 2*a+b+c
  · have h' : 4*(a:ℝ) ≤ 2*a+b+c := by exact_mod_cast h
    have ho : overlap (probe a b c t) 0 0 = 1 := by
      simp [overlap,probe,basisWord,h,column,squared]
    rw [ho,sharp,min_eq_left h']
    simp [factor]
  have h' : 2*(a:ℝ)+b+c ≤ 4*a := by exact_mod_cast (le_of_not_ge h)
  have ho : overlap (probe a b c t) 0 0 = 1/2 := by
    simp only [overlap,probe,basisWord,h,↓reduceIte]
    norm_num [squared,column,applyGate,times,divide,dot,Fin.sum_univ_two]
  rw [ho,sharp,min_eq_right h']
  push_cast
  unfold factor
  ring

lemma detects {a b c t : ℚ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : limitRate a b c < t) :
    let ρ := state e (probe a b c t)
    dissipation e ρ half (rates a b c) < (t : ℝ) * relative e ρ half := by
  have hs : 0 < limitRate a b c := lt_min (by linarith) (by linarith)
  have ht' := hs.trans ht
  let u := offset a b c t
  have hu : 0 < u := by
    unfold u offset
    simp only [ht,↓reduceIte]
    exact div_pos (sub_pos.mpr ht) (by positivity)
  have hv : u < 1 := by
    unfold u offset
    simp only [ht,↓reduceIte]
    rw [div_lt_iff₀ (by positivity : 0 < 2*t)]
    linarith
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
  have hv' : (u : ℝ) < 1 := by exact_mod_cast hv
  have hn : ∑ i, positive ((probe a b c t).2 i) = 2 := by
    change (∑ i : Fin 2, positive (if i = 0 then 1 + u else 1 - u)) = 2
    norm_num [Fin.sum_univ_two,positive,show 0 < 1 + u by linarith,sub_pos.mpr hv]
  let ρ := state e (probe a b c t)
  have h0 : ρ.p 0 = (1 + (u : ℝ))/2 := by
    change (state e (probe a b c t)).p 0 = _
    rw [← probability_correct,probability,hn]
    change (↑(positive (1 + u) / 2 : ℚ) : ℝ) = _
    simp [positive,show 0 < 1 + u by linarith]
  have h1 : ρ.p 1 = (1 - (u : ℝ))/2 := by
    change (state e (probe a b c t)).p 1 = _
    rw [← probability_correct,probability,hn]
    change (↑(positive (1 - u) / 2 : ℚ) : ℝ) = _
    simp [positive,sub_pos.mpr hv]
  have he : (t : ℝ) * (1-u) > sharp a b c := by
    rw [← rate_cast]
    have hh : t * (1-u) > limitRate a b c := by
      unfold u offset
      simp only [ht,↓reduceIte]
      field_simp
      linarith
    exact_mod_cast hh
  have hpos := (tilted (by linarith : -1 < (u : ℝ)) hv' hu'.ne').1
  have hz := binary_upper hu' hv'
  have hp : 0 < (t : ℝ) := by exact_mod_cast ht'
  have hx : 0 < (u : ℝ) * odds u := (lt_trans (by positivity : 0 < 4 * binary u)
    (tilted (by linarith) hv' hu'.ne').2)
  change dissipation e ρ half (rates a b c) < (t : ℝ) * relative e ρ half
  rw [factorization e ρ a b c u h0 h1,binary_relative e ρ u h0 h1 (state_pos e _)]
  have hf : 4 * factor a b c (weights e ρ 0 0) = sharp a b c := probe_factor e a b c t
  rw [← hf] at he
  linarith only [mul_lt_mul_of_pos_right he hx,mul_le_mul_of_nonneg_left hz hp.le]

/-! ## C. Completeness -/

include e in
lemma probe_iff {a b c : ℚ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (t : ℚ) :
    passes mass (matrix a b c) t (probe a b c t) = true ↔
      ∀ n, level mass (matrix a b c) t n = true := by
  have hq (i) : 0 < mass i := by norm_num [mass]
  have hbal (i j) : mass i * matrix a b c i j = mass j * matrix a b c j i := by
    by_cases hij : i = j
    · subst j
      rfl
    simp [matrix,mass,hij,Ne.symm hij]
  have hm : (fun i j => (matrix a b c i j : ℝ)) = rates a b c := by
    funext i j
    simp [matrix,rates,apply_ite Rat.cast]
  rw [passes_iff e _ _ _ _ hq hbal,all_levels_iff e _ _ _ hq hbal,cast_mass,hm]
  refine ⟨fun h => ?_,fun h => h _ (state_pos e _)⟩
  have hl : t ≤ limitRate a b c := le_of_not_gt fun hx => (detects e ha hb hc hx).not_ge h
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 ≤ (b : ℝ) := by exact_mod_cast hb
  have hc' : 0 ≤ (c : ℝ) := by exact_mod_cast hc
  have hr (i j) : 0 ≤ rates a b c i j := by unfold rates; split_ifs <;> linarith
  have hn : ∑ i, half i = 1 := by norm_num [half,Fin.sum_univ_two]
  have hh := (sharp_constant e (fun i => by norm_num [half] : ∀ i, 0 < half i) hn hr).1
  rw [exact_qubit e ha' hb' hc',← rate_cast] at hh
  intro ρ hp
  have hd : 0 ≤ relative e ρ half := by
    have hnorm := ρ.norm
    rw [Fin.sum_univ_two] at hnorm
    let u := ρ.p 0 - ρ.p 1
    rw [binary_relative e ρ u (by unfold u; linarith) (by unfold u; linarith) hp]
    by_cases hz : u = 0
    · simp [hz,binary]
    exact (tilted (by unfold u; linarith [hp 0] : -1 < u)
      (by unfold u; linarith [hp 1]) hz).1.le
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hl : (t:ℝ) ≤ limitRate a b c)
    hd).trans (hh ρ hp)

end QuantumRelaxation.Blindness
