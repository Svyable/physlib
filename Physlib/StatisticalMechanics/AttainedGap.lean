/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.StatisticalMechanics.ReversibleGap
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Attainment of the finite reversible gap

The sharp Poincaré constant is realized by a centered eigenfunction.

## i. Overview

Normalize by the weighted square norm and minimize on a compact set. Varying
the optimizer along centered indicators identifies its eigenvalue pointwise.
No connectivity assumption is required. A zero gap retains its multiplicity
interpretation on the centered space.

## ii. Key results

- `exists_sharp_gap` constructs the gap and its eigenfunction.
- `complex_mode_bound` controls the real part of a complex diagonal mode.

## iii. Table of contents

- A. Compact minimization
- B. Centered variations
- C. Complex modes

## iv. References

The variational convention is that of `ReversibleFlow.Gap`.

-/

@[expose] public section
noncomputable section
open Finset

namespace ReversibleFlow
variable {ι : Type*} [Fintype ι] {q : ι → ℝ} {c r : ι → ι → ℝ} {g : ℝ}

/-! ## A. Compact minimization -/

/-- A gap certificate with a normalized centered eigenfunction. -/
structure SharpGap (q : ι → ℝ) (r : ι → ι → ℝ) (g : ℝ) : Prop where
  /-- Variational inequality on the whole centered space. -/
  lower : Gap (fun i j => q i * r i j) q g
  /-- A diagonal eigenmode attaining the stated rate. -/
  mode : ∃ x : ι → ℝ, (∑ i, q i * x i) = 0 ∧ quadratic q x = 1 ∧
    ∀ i, ∑ j, r i j * (x j - x i) = -g * x i

private lemma qpos (hq : ∀ i, 0 < q i) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < quadratic q x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact sum_pos' (fun j _ => mul_nonneg (hq j).le (sq_nonneg _))
    ⟨i, mem_univ _, mul_pos (hq i) (sq_pos_of_ne_zero hi)⟩

private lemma scale_quad (q x : ι → ℝ) (b : ℝ) :
    quadratic q (fun i => b * x i) = b ^ 2 * quadratic q x := by
  unfold quadratic
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

private lemma scale_prod (c : ι → ι → ℝ) (x : ι → ℝ) (b : ℝ) :
    production c (fun i => b * x i) (fun i => b * x i) = b ^ 2 * production c x x := by
  unfold production
  rw [← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

private def sphere (q : ι → ℝ) : Set (ι → ℝ) :=
  {x | (∑ i, q i * x i) = 0 ∧ quadratic q x = 1}

private lemma normalize (hq : ∀ i, 0 < q i) {x : ι → ℝ} (hx : x ≠ 0)
    (hm : ∑ i, q i * x i = 0) :
    (fun i => (Real.sqrt (quadratic q x))⁻¹ * x i) ∈ sphere q := by
  have h := qpos hq hx
  constructor
  · simp_rw [mul_left_comm (q _), ← mul_sum, hm, mul_zero]
  · rw [scale_quad, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

private lemma compact_sphere (hq : ∀ i, 0 < q i) : IsCompact (sphere q) := by
  have hc : IsClosed (sphere q) := by
    change IsClosed ({x : ι → ℝ | (∑ i, q i * x i) = 0} ∩ {x | quadratic q x = 1})
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by unfold quadratic; fun_prop) continuous_const)
  let b := fun i => Real.sqrt (1 / q i)
  apply isCompact_Icc.of_isClosed_subset hc (s := Set.Icc (-b) b)
  intro x hx
  have hh (i : ι) : |x i| ≤ b i := by
    have hi : q i * x i ^ 2 ≤ quadratic q x :=
      single_le_sum (f := fun j => q j * x j ^ 2)
        (fun j _ => mul_nonneg (hq j).le (sq_nonneg _)) (mem_univ i)
    rw [hx.2, mul_comm] at hi
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ (hq i)).mpr hi)
  exact ⟨fun i => (abs_le.mp (hh i)).1, fun i => (abs_le.mp (hh i)).2⟩

private lemma minimize [Nontrivial ι] (hq : ∀ i, 0 < q i) (c : ι → ι → ℝ) :
    ∃ x ∈ sphere q, Gap c q (production c x x) := by
  classical
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  let y := fun k => if k = i then q j else if k = j then -q i else (0 : ℝ)
  have hy : y ≠ 0 := fun h => (hq j).ne' (by simpa [y] using congrFun h i)
  have hm : ∑ k, q k * y k = 0 := by
    have he (k : ι) : q k * y k =
        (if k = i then q k * q j else 0) - (if k = j then q k * q i else 0) := by
      by_cases h : k = i
      · simp [y, h, hij]
      · by_cases hh : k = j <;> simp [y, h, hh, hij.symm]
    simp [he, sum_sub_distrib, mul_comm]
  obtain ⟨x,hx,hmin⟩ := (compact_sphere hq).exists_isMinOn
    ⟨_, normalize hq hy hm⟩ (f := fun z => production c z z)
    (by unfold production; fun_prop)
  refine ⟨x,hx,fun z hz => ?_⟩
  by_cases h : z = 0
  · simp [h, quadratic, production]
  have hp := qpos hq h
  have he : production c x x ≤ production c _ _ := hmin (normalize hq h hz)
  rw [scale_prod, inv_pow, Real.sq_sqrt hp.le, inv_mul_eq_div] at he
  exact (le_div_iff₀ hp).mp he

/-! ## B. Centered variations -/

private lemma line_deriv (a b : ℝ) :
    HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a

private lemma vary_prod (c : ι → ι → ℝ) (x y : ι → ℝ) :
    HasDerivAt (fun t : ℝ => production c (fun i => x i + t * y i)
      (fun i => x i + t * y i)) (2 * production c x y) 0 := by
  unfold production
  rw [← mul_div_assoc, mul_sum]
  apply HasDerivAt.div_const
  refine HasDerivAt.fun_sum fun i _ => ?_
  rw [mul_sum]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h := (line_deriv (x i) (y i)).sub (line_deriv (x j) (y j))
  convert (h.mul h).const_mul (c i j) using 1
  simp only [Pi.sub_apply]
  ring

private lemma variation (hg : Gap c q g) {x y : ι → ℝ}
    (hx : ∑ i, q i * x i = 0) (hy : ∑ i, q i * y i = 0)
    (he : production c x x = g * quadratic q x) :
    production c x y = g * ∑ i, q i * x i * y i := by
  let z := fun (t : ℝ) i => x i + t * y i
  have hd : HasDerivAt (fun t => quadratic q (z t)) (2 * ∑ i, q i * x i * y i) 0 := by
    unfold quadratic z
    rw [mul_sum]
    refine HasDerivAt.fun_sum fun i _ => ?_
    convert ((line_deriv (x i) (y i)).pow 2).const_mul (q i) using 1
    ring
  have hmin : IsLocalMin (fun t => production c (z t) (z t) - g * quadratic q (z t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have hm : ∑ i, q i * z t i = 0 := by
      simp only [z, mul_add, sum_add_distrib, hx, mul_left_comm (q _) t, ← mul_sum, hy,
        mul_zero, add_zero]
    have hz : z 0 = x := by ext i; simp [z]
    change production c (z 0) (z 0) - _ ≤ _
    rw [hz, he, sub_self]
    exact sub_nonneg.mpr (hg _ hm)
  linarith only [hmin.hasDerivAt_eq_zero ((vary_prod c x y).sub (hd.const_mul g))]

/-- The classical gap and a matching centered eigenfunction always exist. -/
lemma exists_sharp_gap [Nontrivial ι] (hq : ∀ i, 0 < q i) (hm : ∑ i, q i = 1)
    (hb : ∀ i j, q i * r i j = q j * r j i) : ∃ g, SharpGap q r g := by
  classical
  let w := fun i j => q i * r i j
  obtain ⟨x, ⟨hx,hu⟩, hg⟩ := minimize hq w
  let a := production w x x
  refine ⟨a, hg, x, hx, hu, fun i => ?_⟩
  let y := fun j => (if i = j then (1 : ℝ) else 0) - q i
  have hy : ∑ j, q j * y j = 0 := by simp [y, mul_sub, sum_sub_distrib, ← sum_mul, hm]
  have hv := variation hg hx hy (by rw [hu, mul_one])
  have hz : ∑ j, inflow w x j = 0 := by simpa [production] using pairing w hb x (fun _ => 1)
  have hp := pairing w hb x y
  rw [hv] at hp
  simp only [y, mul_sub, sum_sub_distrib, ← sum_mul, hx, hz, zero_mul, sub_zero,
    mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true] at hp
  apply mul_left_cancel₀ (hq i).ne'
  calc
    _ = inflow w x i := by simp [inflow, w, mul_sum, mul_assoc]
    _ = _ := by rw [hp]; unfold a; ring

/-! ## C. Complex modes -/

/-- Backward generator on classical observables. -/
def backward (r : ι → ι → ℝ) (z : ι → ℂ) (i : ι) : ℂ :=
  ∑ j, (r i j : ℂ) * (z j - z i)

/-- The real and imaginary parts have cancelling cross terms in the energy. -/
lemma complex_mode_bound (hq : ∀ i, 0 < q i)
    (hb : ∀ i j, q i * r i j = q j * r j i)
    (hg : Gap (fun i j => q i * r i j) q g)
    {z : ι → ℂ} {μ : ℂ} (hz : z ≠ 0) (hm : ∑ i, (q i : ℂ) * z i = 0)
    (he : ∀ i, backward r z i = μ * z i) : g ≤ -μ.re := by
  let x := fun i => (z i).re
  let y := fun i => (z i).im
  let w := fun i j => q i * r i j
  have hx : ∑ i, q i * x i = 0 := by
    simpa [x, Complex.re_ofReal_mul] using congrArg Complex.re hm
  have hy : ∑ i, q i * y i = 0 := by
    simpa [y, Complex.im_ofReal_mul] using congrArg Complex.im hm
  have hs : 0 < quadratic q x + quadratic q y := by
    have hnn (a : ι → ℝ) : 0 ≤ quadratic q a :=
      sum_nonneg fun i _ => mul_nonneg (hq i).le (sq_nonneg _)
    by_cases h : x = 0
    · refine add_pos_of_nonneg_of_pos (hnn _) (qpos hq ?_)
      intro h'
      exact hz (funext fun i => Complex.ext (congrFun h i) (congrFun h' i))
    exact add_pos_of_pos_of_nonneg (qpos hq h) (hnn _)
  have hf : production w x x + production w y y =
      -μ.re * (quadratic q x + quadratic q y) := by
    rw [← neg_inj, neg_add, ← pairing w hb, ← pairing w hb, ← sum_add_distrib,
      neg_mul, neg_neg, quadratic, quadratic, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hr : ∑ j, r i j * (x j - x i) = μ.re * x i - μ.im * y i := by
      simpa [backward, Complex.mul_re, x, y] using congrArg Complex.re (he i)
    have hi : ∑ j, r i j * (y j - y i) = μ.re * y i + μ.im * x i := by
      simpa [backward, Complex.mul_im, x, y] using congrArg Complex.im (he i)
    simp only [inflow, w, mul_assoc (q i), ← mul_sum, hr, hi]
    ring
  apply le_of_mul_le_mul_right _ hs
  rw [← hf, mul_add]
  exact add_le_add (hg x hx) (hg y hy)

/-- The attained eigenvalue is the greatest admissible Poincaré constant. -/
lemma SharpGap.greatest (hg : SharpGap q r g) (hb : ∀ i j, q i * r i j = q j * r j i) :
    IsGreatest {b | Gap (fun i j => q i * r i j) q b} g := by
  refine ⟨hg.lower, ?_⟩
  intro b h
  obtain ⟨x,hm,hu,hx⟩ := hg.mode
  let w := fun i j => q i * r i j
  have hp := pairing w hb x x
  have hi (i : ι) : inflow w x i * x i = -g * (q i * x i ^ 2) := by
    unfold inflow w
    simp_rw [mul_assoc, ← mul_sum, hx]
    ring
  have hu' : ∑ i, q i * x i ^ 2 = 1 := hu
  simp only [hi, ← mul_sum, hu', mul_one] at hp
  have hl : b * quadratic q x ≤ production w x x := h x hm
  rw [hu, mul_one] at hl
  exact hl.trans_eq (neg_injective hp.symm)

end ReversibleFlow
