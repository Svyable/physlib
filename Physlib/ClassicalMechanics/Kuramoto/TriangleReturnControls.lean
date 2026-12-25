/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.ClassicalMechanics.Kuramoto.TriangleReturn

/-!
# Exact nonlinear return controls for the Kuramoto triangle

## i. Overview

The positive-coupling return theorem applies above the actual equal-edge
stationary threshold, with an invariant neighborhood of the symmetric
circle. In the zero-outer-edge case the *nonlinear* return is the identity,
by solution uniqueness and reflection within each semicircle.

## ii. Key results

- `localReturn_zero_identity`: no nonlinear contraction for the connected spoke graph.
- `equal_triangle_localReturn`: invariant local tube with a strict tangent contraction
  above the exact equal-edge locking threshold.

## iii. Table of contents

- A. Nonlinear reflected solutions
- B. Equal-edge return neighborhood

## iv. References

* Chiba and Pazó, Physica D (2009), [arXiv:0903.4840](https://arxiv.org/abs/0903.4840),
  section 4.1.
-/

@[expose] public section

open Set Metric
open scoped NNReal Topology
namespace ClassicalMechanics.KuramotoTriangle

/-!
## A. Nonlinear reflected solutions
-/

/-- Reflection symmetry about the midpoint and uniqueness force equal endpoint
values of an actual scalar solution. -/
lemma reversible_closed_return (v : ℝ → ℝ → ℝ) (K : ℝ≥0) (l u : ℝ)
    (hlu : l<u) (hlip : ∀ t, LipschitzWith K (v t))
    (hrev : ∀ t x, v (l+u-t) x = -v t x)
    (m : ℝ→ℝ) (hm : ∀ t∈Icc l u, HasDerivWithinAt m (v t (m t)) (Icc l u) t) :
    m u=m l := by
  let n := fun t : ℝ => m (l+u-t)
  have hmc : ContinuousOn m (Icc l u) := fun t ht => (hm t ht).continuousWithinAt
  have hmap : MapsTo (fun t : ℝ => l+u-t) (Icc l u) (Icc l u) := by
    intro t ht
    exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hnc : ContinuousOn n (Icc l u) := hmc.comp (by fun_prop) hmap
  have hmAt (t : ℝ) (ht : t∈Ioo l u) : HasDerivAt m (v t (m t)) t :=
    (hm t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hnAt (t : ℝ) (ht : t∈Ioo l u) : HasDerivAt n (v t (n t)) t := by
    have ht' : l+u-t∈Ioo l u := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hd := (hmAt (l+u-t) ht').comp t ((hasDerivAt_id t).const_sub (l+u))
    convert hd using 1
    · rfl
    · change v t (m (l+u-t)) = v (l+u-t) (m (l+u-t)) * (-1)
      rw [hrev]
      ring
  have hmid : (l+u)/2∈Ioo l u := ⟨by linarith,by linarith⟩
  have heq0 : m ((l+u)/2)=n ((l+u)/2) := by
    change m ((l+u)/2)=m (l+u-(l+u)/2)
    congr 1
    ring
  have heq := ODE_solution_unique_of_mem_Icc (s:=fun _ => (univ : Set ℝ))
    (fun t _ => (hlip t).lipschitzOnWith) hmid hmc hmAt (fun _ _ => mem_univ _)
    hnc hnAt (fun _ _ => mem_univ _) heq0
  have hh := heq (show u∈Icc l u from ⟨hlu.le,le_rfl⟩)
  change m u=m (l+u-u) at hh
  rwa [add_sub_cancel_right] at hh

lemma protectedField_reflect_zero (b ρ d m : ℝ) :
    protectedField b 0 ρ (Real.pi-d) m = -protectedField b 0 ρ d m := by
  simp [protectedField,protectedDen,fullSlipDrift,Real.sin_pi_sub,Real.cos_pi_sub,neg_div]

lemma protectedField_reflect_zero_second (b ρ d m : ℝ) :
    protectedField b 0 ρ (3*Real.pi-d) m = -protectedField b 0 ρ d m := by
  rw [show 3*Real.pi-d=(Real.pi-d)+2*Real.pi by ring]
  simp [protectedField,protectedDen,fullSlipDrift,Real.sin_add_two_pi,Real.cos_add_two_pi,
    Real.sin_pi_sub,Real.cos_pi_sub,neg_div]

/-- In the connected two-spoke graph, the actual local angular-progress return is
the identity on the whole sufficiently small strip, not merely at first order. -/
lemma localReturn_zero_identity (b ρ δ : ℝ) (hρ : 0<ρ) (hstrip : 3*δ≤ρ)
    (hbase : ∀ d, 2*ρ≤slipDrift b 0 d) (m : ℝ→ℝ)
    (hms : ∀ t∈Icc 0 (2*Real.pi), |m t|≤δ)
    (hm : ∀ t∈Icc 0 (2*Real.pi),
      HasDerivWithinAt m (transverseField b 0 (m t) t) (Icc 0 (2*Real.pi)) t) :
    m (2*Real.pi)=m 0 := by
  have hp (t : ℝ) (ht : t∈Icc 0 (2*Real.pi)) :
      HasDerivWithinAt m (protectedField b 0 ρ t (m t)) (Icc 0 (2*Real.pi)) t := by
    rw [protectedField_eq b 0 ρ t (m t)
      (fullSlipDrift_of_strip b 0 ρ δ (m t) t hstrip (hbase t) (hms t ht))]
    exact hm t ht
  have hsub₁ : Icc 0 Real.pi ⊆ Icc 0 (2*Real.pi) :=
    fun _ ht => ⟨ht.1,ht.2.trans (by linarith [Real.pi_pos])⟩
  have hsub₂ : Icc Real.pi (2*Real.pi) ⊆ Icc 0 (2*Real.pi) :=
    fun _ ht => ⟨Real.pi_pos.le.trans ht.1,ht.2⟩
  have h₁ : m Real.pi=m 0 := reversible_closed_return (protectedField b 0 ρ)
    ⟨3/ρ+3/ρ^2,by positivity⟩ 0 Real.pi Real.pi_pos
    (fun t => protectedField_lipschitz b 0 ρ t hρ)
    (fun t x => by simpa only [zero_add] using protectedField_reflect_zero b ρ t x)
    m (fun t ht => (hp t (hsub₁ ht)).mono hsub₁)
  have h₂ : m (2*Real.pi)=m Real.pi := reversible_closed_return (protectedField b 0 ρ)
    ⟨3/ρ+3/ρ^2,by positivity⟩ Real.pi (2*Real.pi) (by linarith [Real.pi_pos])
    (fun t => protectedField_lipschitz b 0 ρ t hρ)
    (fun t x => by
      rw [show Real.pi+2*Real.pi-t=3*Real.pi-t by ring]
      exact protectedField_reflect_zero_second b ρ t x)
    m (fun t ht => (hp t (hsub₂ ht)).mono hsub₂)
  exact h₂.trans h₁

/-!
## B. Equal-edge return neighborhood
-/

lemma abs_tan_eq_tan_abs_of_lt (x : ℝ) (hx : |x| < Real.pi/2) :
    |Real.tan x|=Real.tan |x| := by
  by_cases h : 0≤x
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h
      (abs_lt.mp hx).2.le)]
  · have h' : x<0 := lt_of_not_ge h
    rw [abs_of_neg (Real.tan_neg_of_neg_of_pi_div_two_lt h' (abs_lt.mp hx).1),
      abs_of_neg h',Real.tan_neg]

/-- Within the angular strip, shrinking the tangent coordinate cannot increase
the absolute mean phase displacement. -/
lemma abs_le_of_tan_abs_le (x y δ : ℝ) (hδ : δ<Real.pi/6)
    (hx : |x|≤δ) (hy : |y|≤δ)
    (h : |Real.tan ((3/2)*x)|≤|Real.tan ((3/2)*y)|) : |x|≤|y| := by
  have h1 : |(3/2)*x|<Real.pi/2 := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3/2)]
    linarith [hx,Real.pi_pos]
  have h2 : |(3/2)*y|<Real.pi/2 := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3/2)]
    linarith [hy,Real.pi_pos]
  rw [abs_tan_eq_tan_abs_of_lt _ h1,abs_tan_eq_tan_abs_of_lt _ h2,
    abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤3/2)] at h
  by_contra! hh
  have hlt := mul_lt_mul_of_pos_left hh (by norm_num : (0:ℝ)<3/2)
  have hxmem : (3/2)*|x| ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [abs_nonneg x,Real.pi_pos],by linarith [hx,Real.pi_pos]⟩
  have hymem : (3/2)*|y| ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [abs_nonneg y,Real.pi_pos],by linarith [hy,Real.pi_pos]⟩
  exact (not_lt_of_ge h) (Real.strictMonoOn_tan hymem hxmem hlt)

/-- Above the exact equal-edge locking threshold, a whole neighborhood of
the symmetric circle has genuine local return paths; those paths remain in
the neighborhood at the next angular turn and their tangent coordinate
strictly contracts by the same uniform factor. -/
lemma equal_triangle_localReturn (b : ℝ) (hb : lockAmplitude < b) :
    ∃ r δ : ℝ, 0<r ∧ r≤δ ∧ δ<Real.pi/6 ∧
      ∀ m₀ : ℝ, |m₀|≤r → ∃ m : ℝ→ℝ, m 0=m₀ ∧
        (∀ t∈Icc 0 (2*Real.pi), |m t|≤δ) ∧
        (∀ t∈Icc 0 (2*Real.pi),
          HasDerivWithinAt m (transverseField b 2 (m t) t) (Icc 0 (2*Real.pi)) t) ∧
        |m (2*Real.pi)|≤|m₀| ∧
        |Real.tan ((3/2)*m (2*Real.pi))| ≤
          |Real.tan ((3/2)*m₀)| * Real.exp (-3*Real.pi/(2*b^3)) := by
  have hb0 : 0<b := lockAmplitude_nonneg.trans_lt hb
  let ρ := (b-lockAmplitude)/4
  have hρ : 0<ρ := by dsimp [ρ]; linarith
  let δ := min (Real.pi/12) (min (ρ/3) (2*ρ^2/(12*b^3)))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδsmall : δ<Real.pi/6 :=
    (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
  have hδρ : δ≤ρ/3 := (min_le_right _ _).trans (min_le_left _ _)
  have hstrip : 3*δ≤ρ := by linarith
  have hbudget : δ≤2*ρ^2/(12*b^3) := (min_le_right _ _).trans (min_le_right _ _)
  have hbase (t : ℝ) : 2*ρ≤slipDrift b 2 t := by
    have hg := equal_triangle_positive ((b+lockAmplitude)/2) (by linarith) t
    unfold slipDrift at hg ⊢
    dsimp [ρ]
    linarith
  let r := δ*Real.exp (-(3/ρ)*(2*Real.pi))
  have hr : 0<r := by dsimp [r]; positivity
  have he : Real.exp (-(3/ρ)*(2*Real.pi))≤1 := by
    rw [←Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hp : 0≤(3/ρ)*(2*Real.pi) := by positivity
    linarith
  have hrδ : r≤δ := by
    dsimp [r]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he hδ.le
  refine ⟨r,δ,hr,hrδ,hδsmall,fun m₀ hm₀ => ?_⟩
  obtain ⟨m,h0,hs,hm,hc⟩ := localReturn_contracting b 2 ρ δ hb0 (by norm_num) hρ
    hδ.le hδsmall hstrip hbudget hbase m₀ hm₀
  have hc' : |Real.tan ((3/2)*m (2*Real.pi))| ≤
      |Real.tan ((3/2)*m₀)| * Real.exp (-3*Real.pi/(2*b^3)) := by
    rw [show -3*(2:ℝ)*Real.pi/(4*b^3)=-3*Real.pi/(2*b^3) by ring] at hc
    exact hc
  have he' : Real.exp (-3*Real.pi/(2*b^3))≤1 := by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) (by positivity))
  have htan : |Real.tan ((3/2)*m (2*Real.pi))|≤|Real.tan ((3/2)*m₀)| :=
    hc'.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he' (abs_nonneg _))
  refine ⟨m,h0,hs,hm,?_ ,hc'⟩
  exact abs_le_of_tan_abs_le _ _ δ hδsmall (hs _ ⟨by positivity,le_rfl⟩)
    (hm₀.trans hrδ) htan

end ClassicalMechanics.KuramotoTriangle
