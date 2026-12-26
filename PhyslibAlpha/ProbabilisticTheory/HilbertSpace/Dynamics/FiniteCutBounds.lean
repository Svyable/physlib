/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.AllCutStopping
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.CutPoincare

/-!
# Computable two-sided bounds for rational reversible networks

A scan of proper cuts supplies both a lower bound and an explicit rejection
depth above the best cut score. Vanishing of the quantum constant is
decidable even for reducible chains.
-/

@[expose] public section
open Finset
namespace QuantumRelaxation.Grid
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- Only cuts with two nonempty sides are tested. -/
def properCuts (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  (univ : Finset (ι → Bool)).filter fun s => (∃ i, s i = true) ∧ (∃ i, s i = false)

lemma proper_nonempty : (properCuts ι).Nonempty := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  exact ⟨fun k => decide (k = i),mem_filter.mpr
    ⟨mem_univ _,⟨i,by simp⟩,⟨j,by simp [hij.symm]⟩⟩⟩

/-- Least value of a rational functional on the finite cut family. -/
def cutMin (f : (ι → Bool) → ℚ) :=
  ((properCuts ι).image f).min' (proper_nonempty.image f)

variable (q : ι → ℚ) (r : ι → ι → ℚ)

/-- Explicit lower endpoint. -/
def lowerCut :=
  let m := (univ.image q).min' (univ_nonempty.image q)
  m * (m * (2 * cutMin (Cut.flux q r) / ((Fintype.card ι : ℚ)-1)))

/-- Explicit upper endpoint. -/
def upperCut := cutMin (cutRate q r)

/-- One depth covers every proper cut for this query. -/
def scanDepth (t : ℚ) :=
  (properCuts ι).sup fun s => probeHeight (cutCode q r s t)

variable {q r} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H)
local notation "Q" => (fun i => (q i : ℝ))
local notation "R" => (fun i j => (r i j : ℝ))
variable (hq : ∀ i, 0 < q i) (hb : ∀ i j, q i * r i j = q j * r j i)
variable (hn : ∑ i, q i = 1) (hr : ∀ i j, 0 ≤ r i j)

lemma min_realized (f : (ι → Bool) → ℚ) :
    ∃ s ∈ properCuts ι, f s = cutMin f := mem_image.mp (min'_mem _ _)

include hq in
omit [DecidableEq ι] [Nontrivial ι] in
lemma side_positive {s : ι → Bool} {b : Bool} (h : ∃ i, s i = b) :
    0 < sideMass q s b := by
  obtain ⟨i,hi⟩ := h
  exact sum_pos (fun j _ => hq j) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

include hq hr in
omit [DecidableEq ι] [Nontrivial ι] in
lemma flux_nonnegative (s : ι → Bool) : 0 ≤ Cut.flux q r s := by
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split
  · exact le_rfl
  exact mul_nonneg (hq i).le (hr i j)

include e hq hb hn hr
lemma scan_reject {t : ℚ} (ht : upperCut q r < t)
    {n : ℕ} (hd : scanDepth q r t ≤ n) : level q r t n = false := by
  obtain ⟨s,hs,he⟩ := min_realized (cutRate q r)
  obtain ⟨_,ha,hb'⟩ := mem_filter.mp hs
  exact cut_depth e hq hb hn hr (side_positive hq ha) (side_positive hq hb')
    (he.trans_lt ht) ((le_sup (f := fun u => probeHeight (cutCode q r u t)) hs).trans hd)

lemma upper_sound_cuts : optimum e Q R ≤ (upperCut q r : ℝ) := by
  by_contra! h
  obtain ⟨t,ht,hu⟩ := exists_rat_btwn h
  have hf := scan_reject e hq hb hn hr (by exact_mod_cast ht : upperCut q r < t) le_rfl
  exact hu.not_ge ((refutation_iff e q r hq hn hr hb t).mp ⟨_,hf⟩).le

lemma lower_sound_cuts : (lowerCut q r : ℝ) ≤ optimum e Q R := by
  let m := (univ.image q).min' (univ_nonempty.image q)
  let C := cutMin (Cut.flux q r)
  have hp (i) : 0 < (q i : ℝ) := by exact_mod_cast hq i
  have hs : ∑ i, (q i : ℝ) = 1 := by exact_mod_cast hn
  have hu (i j) : 0 ≤ (r i j : ℝ) := by exact_mod_cast hr i j
  have hv (i j) : (q i : ℝ) * r i j = (q j : ℝ) * r j i := by exact_mod_cast hb i j
  have hm : 0 < m := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (show m ∈ univ.image q from min'_mem _ _)
    exact (hq i).trans_eq hi
  have hf (i) : (m : ℝ) ≤ q i := by
    exact_mod_cast (show m ≤ q i from min'_le _ _ (mem_image_of_mem q (mem_univ i)))
  have hc : CutFloor Q R C := by
    intro s h1 h2
    rw [← Cut.cast_flux]
    exact_mod_cast (show C ≤ Cut.flux q r s from min'_le _ _
      (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h1,h2⟩)))
  change ((m * (m * (2*C / ((Fintype.card ι : ℚ)-1))) : ℚ) : ℝ) ≤ _
  push_cast
  by_cases h : 0 < C
  · exact mlsi_of_cuts e hf (by exact_mod_cast hm) hs hu hv hc (by exact_mod_cast h)
  obtain ⟨s,_,he⟩ := min_realized (Cut.flux q r)
  have hz : C = 0 := le_antisymm (le_of_not_gt h) ((flux_nonnegative hq hr s).trans_eq he)
  simp only [hz,Rat.cast_zero,mul_zero,zero_div]
  have := trial_exists e hp hs
  apply le_ciInf
  intro x
  rw [score_sum]
  exact sum_nonneg fun k _ => mul_nonneg (hu _ _) (cost_nonneg hp x k)

lemma scan_decision {t : ℚ} (ht : t ≤ lowerCut q r ∨ upperCut q r < t)
    {n : ℕ} (hd : scanDepth q r t ≤ n) :
    level q r t n = true ↔ (t : ℝ) ≤ optimum e Q R := by
  constructor
  · intro h
    rcases ht with h1 | h2
    · exact (Rat.cast_le.mpr h1).trans (lower_sound_cuts e hq hb hn hr)
    exact (Bool.false_ne_true ((scan_reject e hq hb hn hr h2 hd).symm.trans h)).elim
  intro hu
  by_contra h
  rw [Bool.not_eq_true] at h
  exact hu.not_gt ((refutation_iff e q r hq hn hr hb t).mp ⟨n,h⟩)

/-- The minimum directed cut detects exactly the zero quantum MLSI case. -/
lemma zero_iff_cut : optimum e Q R = 0 ↔ cutMin (Cut.flux q r) = 0 := by
  have hl := lower_sound_cuts e hq hb hn hr
  obtain ⟨s,hs,he⟩ := min_realized (Cut.flux q r)
  constructor
  · intro hz
    rw [hz] at hl
    have hc := (flux_nonnegative hq hr s).trans_eq he
    by_contra h
    have hp := lt_of_le_of_ne hc (Ne.symm h)
    have hm : 0 < (univ.image q).min' (univ_nonempty.image q) := by
      obtain ⟨i,_,hi⟩ := mem_image.mp (min'_mem (univ.image q) (univ_nonempty.image q))
      exact (hq i).trans_eq hi
    have hd : 0 < (Fintype.card ι : ℚ)-1 :=
      sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card (α := ι))
    apply hl.not_gt
    exact_mod_cast (show 0 < lowerCut q r from
      mul_pos hm (mul_pos hm (div_pos (mul_pos (by norm_num) hp) hd)))
  intro hz
  have hu : upperCut q r ≤ cutRate q r s := min'_le _ _ (mem_image_of_mem _ hs)
  rw [cutRate,he,hz,zero_div] at hu
  refine le_antisymm ((upper_sound_cuts e hq hb hn hr).trans (by exact_mod_cast hu)) ?_
  simpa [lowerCut,hz] using hl


omit e hb hr in
/-- The enclosure has a rate-independent multiplicative guarantee. -/
lemma cut_factor {m : ℚ} (hm : 0 < m) (hf : ∀ i, m ≤ q i)
    (hr' : ∀ i j, 0 ≤ r i j) :
    m^3 * upperCut q r ≤ ((Fintype.card ι : ℚ)-1) * lowerCut q r := by
  obtain ⟨s,hs,he⟩ := min_realized (Cut.flux q r)
  obtain ⟨_,ha,hb'⟩ := mem_filter.mp hs
  have side (b : Bool) (h : ∃ i, s i = b) : m ≤ sideMass q s b := by
    obtain ⟨i,hi⟩ := h
    exact (hf i).trans (single_le_sum (f := q) (fun j _ => (hq j).le)
      (mem_filter.mpr ⟨mem_univ _,hi⟩))
  let P := sideMass q s true
  let T := sideMass q s false
  have hp : m ≤ P := side true ha
  have ht : m ≤ T := side false hb'
  have hsum : P + T = 1 := by
    unfold P T sideMass Cut.side
    rw [sum_filter,sum_filter,← sum_add_distrib,← hn]
    refine sum_congr rfl fun i _ => ?_
    cases s i <;> simp
  have hd : m ≤ 2 * (P*T) := by
    have h1 := mul_le_mul_of_nonneg_right hp (hm.trans_le ht).le
    have h2 := mul_le_mul_of_nonneg_right ht (hm.trans_le hp).le
    linarith only [h1,h2,congrArg (fun x => m*x) hsum]
  let M := (univ.image q).min' (univ_nonempty.image q)
  have hM : m ≤ M := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (show M ∈ univ.image q from min'_mem _ _)
    exact (hf i).trans_eq hi
  have hu : upperCut q r ≤ Cut.flux q r s / (P*T) :=
    min'_le _ _ (mem_image_of_mem (cutRate q r) hs)
  have hF := flux_nonnegative hq hr' s
  have hn' : 0 < (Fintype.card ι : ℚ)-1 :=
    sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card (α := ι))
  have hl : ((Fintype.card ι : ℚ)-1) * lowerCut q r = M^2 * (2 * Cut.flux q r s) := by
    rw [he]
    unfold lowerCut M
    field_simp <;> ring
  rw [hl]
  apply le_trans (mul_le_mul_of_nonneg_left hu (pow_nonneg hm.le 3))
  rw [← mul_div_assoc,div_le_iff₀ (mul_pos (hm.trans_le hp) (hm.trans_le ht))]
  have h3 := mul_le_mul (pow_le_pow_left₀ hm.le hM 2) hd hm.le (sq_nonneg M)
  linarith only [mul_le_mul_of_nonneg_right h3 hF]

/-- A multiplicative promise suffices without knowing any spectral gap. -/
lemma factor_decision {m t : ℚ} (hm : 0 < m) (hf : ∀ i, m ≤ q i)
    (ht : (t : ℝ) ≤ optimum e Q R ∨
      ((Fintype.card ι : ℝ)-1) * optimum e Q R < (m : ℝ)^3 * t)
    {n : ℕ} (hd : scanDepth q r t ≤ n) :
    level q r t n = true ↔ (t : ℝ) ≤ optimum e Q R := by
  rcases ht with h | h
  · refine ⟨fun _ => h,fun _ => ?_⟩
    by_contra hh
    rw [Bool.not_eq_true] at hh
    exact h.not_gt ((refutation_iff e q r hq hn hr hb t).mp ⟨n,hh⟩)
  refine scan_decision e hq hb hn hr ?_ hd
  right
  have hu : (m : ℝ)^3 * upperCut q r ≤ ((Fintype.card ι : ℝ)-1) * lowerCut q r := by
    exact_mod_cast cut_factor hq hn hm hf hr
  have hd' : 0 < (Fintype.card ι : ℝ)-1 :=
    sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card (α := ι))
  have hlt := (hu.trans (mul_le_mul_of_nonneg_left
    (lower_sound_cuts e hq hb hn hr) hd'.le)).trans_lt h
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  exact Rat.cast_lt.mp (lt_of_mul_lt_mul_left hlt (pow_nonneg hm'.le 3))

end QuantumRelaxation.Grid
