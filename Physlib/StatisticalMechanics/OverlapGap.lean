/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.StatisticalMechanics.ReversibleGap
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Reversible gaps on overlap spaces

Splitting each site according to a probability vector preserves a quantitative gap.

## i. Overview

An edge between sites is split independently at both ends. The resulting
Dirichlet form separates the energy of the site means from within-site
variances. The latter are controlled by the total intensities, including loops.
Zero overlap weights are allowed.

## ii. Key results

- `lift_gap` gives the lower bound on the enlarged space.
- `modified_log_sobolev` compares entropy with logarithmic dissipation.

## iii. Table of contents

- A. Conditional means
- B. Entropy dissipation
- C. Support

## iv. References

Uses the conventions of the imported reversible flow and gap modules.

-/

@[expose] public section
noncomputable section
open Finset Real
namespace ReversibleFlow.Overlap
variable {ι : Type*} [Fintype ι] {q : ι → ℝ} {c w : ι → ι → ℝ} {g : ℝ}

/-! ## A. Conditional means -/

/-- Reference mass of a subsite. -/
def mass (q : ι → ℝ) (w : ι → ι → ℝ) (a : ι × ι) := q a.1 * w a.1 a.2

/-- Conductance after splitting both ends of the edge. -/
def edge (c w : ι → ι → ℝ) (a b : ι × ι) :=
  c a.1 b.1 * w a.1 a.2 * w b.1 b.2

/-- Conditional average over a row of the overlap matrix. -/
def avg (w : ι → ι → ℝ) (x : ι × ι → ℝ) (i : ι) := ∑ a, w i a * x (i,a)

omit [Fintype ι] in
lemma symmetry (hs : ∀ i j, c i j = c j i) (w : ι → ι → ℝ) (a b : ι × ι) :
    edge c w a b = edge c w b a := by
  unfold edge
  rw [hs a.1 b.1]
  ring

lemma split_inflow (hw : ∀ i, ∑ a, w i a = 1) (c : ι → ι → ℝ)
    (x : ι × ι → ℝ) (i a : ι) :
    inflow (edge c w) x (i,a) =
      w i a * (∑ j, c i j * (avg w x j - x (i,a))) := by
  rw [inflow, Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [edge, avg, mul_assoc, ← mul_sum, mul_sub, sum_sub_distrib, ← sum_mul, hw, one_mul]
  ring

private lemma row_identity (hw : ∀ i, ∑ a, w i a = 1) (c : ι → ι → ℝ)
    (x : ι × ι → ℝ) (i : ι) :
    ∑ a, inflow (edge c w) x (i,a) * x (i,a) =
      inflow c (avg w x) i * avg w x i - (∑ j, c i j) *
        ((∑ a, w i a * x (i,a) ^ 2) - avg w x i ^ 2) := by
  let b := ∑ j, c i j * avg w x j
  let d := ∑ j, c i j
  have hh (a : ι) : inflow (edge c w) x (i,a) * x (i,a) =
      b * (w i a * x (i,a)) - d * (w i a * x (i,a) ^ 2) := by
    rw [split_inflow hw]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, b, d]
    ring
  simp_rw [hh, sum_sub_distrib, ← mul_sum]
  change b * avg w x i - _ = _
  rw [inflow]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, b, d]
  ring

private lemma variance (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a)
    (x : ι × ι → ℝ) (i : ι) : 0 ≤ (∑ a, w i a * x (i,a) ^ 2) - avg w x i ^ 2 := by
  let b := avg w x i
  have h := sum_nonneg (s := univ) fun a _ => mul_nonneg (hn i a) (sq_nonneg (x (i,a) - b))
  have he (a : ι) : w i a * (x (i,a) - b) ^ 2 =
      w i a * x (i,a) ^ 2 - 2 * b * (w i a * x (i,a)) + b ^ 2 * w i a := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hw, mul_one] at h
  change 0 ≤ _ - 2 * b * b + b ^ 2 at h
  change 0 ≤ _ - b ^ 2
  linarith

/-- A common lower bound on the base gap and all outgoing rates lifts. -/
lemma lift_gap (hs : ∀ i j, c i j = c j i) (hw : ∀ i, ∑ a, w i a = 1)
    (hn : ∀ i a, 0 ≤ w i a) (hg : Gap c q g) (hd : ∀ i, g * q i ≤ ∑ j, c i j) :
    Gap (edge c w) (mass q w) g := by
  intro x hx
  rw [Fintype.sum_prod_type] at hx
  have hm : ∑ i, q i * avg w x i = 0 := by
    simpa only [mass, avg, mul_assoc, ← mul_sum] using hx
  have ha := pairing (edge c w) (symmetry hs w) x x
  rw [Fintype.sum_prod_type] at ha
  simp only [row_identity hw, sum_sub_distrib, pairing c hs] at ha
  have hv := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_right (hd i) (variance hw hn x i)
  have he : ∑ i, g * q i * ((∑ a, w i a * x (i,a) ^ 2) - avg w x i ^ 2) =
      g * quadratic (mass q w) x - g * quadratic q (avg w x) := by
    rw [quadratic, Fintype.sum_prod_type, quadratic]
    simp only [mass, mul_sub, sum_sub_distrib, mul_assoc, ← mul_sum]
  rw [he] at hv
  linarith only [ha, hv, hg _ hm]

/-! ## B. Entropy dissipation -/

private lemma log_slope {a b m : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hm : m * a ≤ 1) (h : b ≤ a) : m * (a - b) ≤ log a - log b := by
  have hl := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at hl
  have ht : m * (a - b) ≤ (a - b) / a := by
    rw [le_div_iff₀ ha]
    nlinarith only [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr h)]
  rw [sub_div, div_self ha.ne'] at ht
  linarith

private lemma log_edge {a b m : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hma : m * a ≤ 1) (hmb : m * b ≤ 1) :
    m * ((a - b) * (a - b)) ≤ (a - b) * (log a - log b) := by
  rcases le_total b a with h | h
  · rw [← mul_assoc, mul_comm (m * _)]
    exact mul_le_mul_of_nonneg_left (log_slope ha hb hma h) (sub_nonneg.mpr h)
  nlinarith only [mul_le_mul_of_nonneg_left (log_slope hb ha hmb h) (sub_nonneg.mpr h)]

variable {x : ι → ℝ}

/-- Modified logarithmic Sobolev inequality for densities bounded by the
reciprocal of m. Reference weights need only be nonnegative. -/
lemma modified_log_sobolev (hc : ∀ i j, 0 ≤ c i j) (hq : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i, q i = 1) (hg : Gap c q g) (hg0 : 0 ≤ g)
    (hx : ∀ i, 0 < x i) (hm : ∑ i, q i * x i = 1)
    {m : ℝ} (hm0 : 0 ≤ m) (hb : ∀ i, m * x i ≤ 1) :
    m * g * (∑ i, q i * x i * log (x i)) ≤ production c x (fun i => log (x i)) := by
  let y := fun i => x i - 1
  have hy : ∑ i, q i * y i = 0 := by simp [y, mul_sub, sum_sub_distrib, hm, hq1]
  have hD : ∑ i, q i * x i * log (x i) ≤ quadratic q y := by
    have he (i : ι) : q i * x i * log (x i) ≤ q i * y i ^ 2 + q i * y i := by
      have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (hx i))
        (mul_nonneg (hq i) (hx i).le)
      exact h.trans (le_of_eq (by unfold y; ring))
    simpa only [sum_add_distrib, hy, add_zero, quadratic] using sum_le_sum (s := univ) fun i _ => he i
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hD hg0).trans (hg y hy))
    hm0).trans ?_
  unfold production
  rw [← mul_div_assoc, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by norm_num)
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  simp only [y, sub_sub_sub_cancel_right]
  exact mul_le_mul_of_nonneg_left (log_edge (hx i) (hx j) (hb i) (hb j)) (hc i j)

/-! ## C. Support -/

/-- A nonnegative density with no inflow at its zeros has full support wherever
the reference mass is positive, provided the variational gap is positive. -/
lemma support (hc : ∀ i j, 0 ≤ c i j) (hs : ∀ i j, c i j = c j i)
    (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) (hg : Gap c q g) (hg0 : 0 < g)
    (hx : ∀ i, 0 ≤ x i) (hm : ∑ i, q i * x i = 1)
    (hz : ∀ i, x i = 0 → inflow c x i = 0) (i : ι) (hi : 0 < q i) : 0 < x i := by
  classical
  let f := fun k => if x k = 0 then (1 : ℝ) else 0
  let b := ∑ k, q k * f k
  let y := fun k => f k - b
  have hy : ∑ k, q k * y k = 0 := by
    simp only [y, mul_sub, sum_sub_distrib, ← sum_mul, hq1, one_mul, b, sub_self]
  have he (k l : ι) (h : 0 < c k l) (hk : x k = 0) : x l = 0 := by
    have hh := hz k hk
    simp only [inflow, hk, sub_zero] at hh
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hc k j) (hx j))).mp hh l (mem_univ l))).resolve_left h.ne'
  have hp : production c y y = 0 := by
    apply (production_eq_zero_iff hc (fun _ _ h => h)).mpr
    intro k l h
    have hl : x k = 0 ↔ x l = 0 := ⟨he k l h, he l k (by rw [hs]; exact h)⟩
    simp [y, f, hl]
  have hqz : quadratic q y = 0 := by
    have ht := hg y hy
    rw [hp] at ht
    exact le_antisymm (nonpos_of_mul_nonpos_right ht hg0)
      (sum_nonneg fun k _ => mul_nonneg (hq k) (sq_nonneg _))
  have hconst (k : ι) (hk : 0 < q k) : f k = b := by
    have h := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hq j) (sq_nonneg (y j)))).mp hqz k (mem_univ k)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hk.ne'))
  obtain ⟨j,hj⟩ : ∃ j, 0 < q j * x j := by
    by_contra! hh
    have h := sum_nonpos (s := univ) fun j _ => hh j
    linarith
  have hjq := pos_of_mul_pos_left hj (hx j)
  have hjx := pos_of_mul_pos_right hj (hq j)
  have hh := (hconst i hi).trans (hconst j hjq).symm
  exact (hx i).lt_of_ne fun h => by simp [f, ← h, hjx.ne'] at hh


open Filter Topology
open Set (Icc Ioc right_mem_Icc nonempty_Icc)

/-- Integrate a differential inequality using smooth lower supports touching
at each positive time. No smoothness of a moving eigenbasis is needed. -/
lemma comparison {D : ℝ → ℝ} {k t : ℝ} (ht : 0 ≤ t)
    (hD : ContinuousOn D (Icc 0 t))
    (h : ∀ s ∈ Ioc 0 t, ∃ (f : ℝ → ℝ) (d : ℝ), f s = D s ∧
      (∀ u ∈ Icc 0 t, f u ≤ D u) ∧ HasDerivAt f d s ∧ d ≤ -(k * D s)) :
    D t ≤ exp (-(k * t)) * D 0 := by
  rw [exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos _), mul_comm]
  by_contra! hn
  have ht0 : 0 < t := ht.lt_of_ne fun he => by simp [← he] at hn
  let ε := (exp (k * t) * D t - D 0) / (2 * t)
  have he : 0 < ε := div_pos (sub_pos.mpr hn) (by positivity)
  let F := fun u => exp (k * u) * D u - ε * u
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    (f := F) (by unfold F; fun_prop)
  have hs0 : 0 < s := by
    refine hs.1.lt_of_ne fun h0 => ?_
    have hh : F t ≤ F s := hm (right_mem_Icc.mpr ht)
    have hx : ε * (2 * t) = exp (k * t) * D t - D 0 := div_mul_cancel₀ _ (by positivity)
    simp [← h0, F] at hh
    linarith
  obtain ⟨f,d,hf,hle,hd,hneg⟩ := h s ⟨hs0,hs.2⟩
  let B := fun u => exp (k * u) * f u - ε * u
  have hb : ∀ u ∈ Icc 0 s, B u ≤ B s := by
    intro u hu
    have hu' : u ∈ Icc 0 t := ⟨hu.1,hu.2.trans hs.2⟩
    have hbs : B s = F s := by simp [B, F, hf]
    rw [hbs]
    apply le_trans _ (show F u ≤ F s from hm hu')
    unfold B F
    exact sub_le_sub (mul_le_mul_of_nonneg_left (hle u hu') (exp_pos _).le) le_rfl
  have dd := ((((hasDerivAt_id' s).const_mul k).exp).mul hd).sub
    ((hasDerivAt_id' s).const_mul ε)
  have htend := dd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE s)
  have hpos := ge_of_tendsto htend (by
    filter_upwards [Ico_mem_nhdsLT hs0] with u hu
    change 0 ≤ slope B s u
    rw [slope_def_field, le_div_iff_of_neg (sub_neg.mpr hu.2), zero_mul]
    exact sub_nonpos.mpr (hb u ⟨hu.1,hu.2.le⟩))
  simp only [hf, mul_one] at hpos
  nlinarith only [hpos, he, mul_le_mul_of_nonneg_left hneg (exp_pos (k * s)).le]

end ReversibleFlow.Overlap
