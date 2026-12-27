/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.CutGradient

/-!
# First variation of a sharp population test
An interior optimizer forces equal entropy gradients at sites of equal density.

## i. Overview
Mass-preserving perturbations give the stationary equations. For a
two-level optimizer they force constant escape rates on each side.

## ii. Key results
* `same_force` compares sites of equal likelihood ratio.
* `lumpable_of_touch` derives the obstruction to exactness.

## iii. Table of contents
* A. Differentiation
* B. Stationarity

## iv. References
Uses the results in CutGradient.
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology ReversibleFlow
namespace QuantumRelaxation.Cut

variable {ι : Type*} [Fintype ι] {q x z : ι → ℝ} {r : ι → ι → ℝ}
  {m g a : ℝ} {s : ι → Bool}

/-! ## A. Differentiation -/

/-- Affine likelihood perturbation with velocity v. -/
def shift (z v : ι → ℝ) (t : ℝ) (i : ι) := z i + t*v i

omit [Fintype ι] in
lemma shift_deriv (z v : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => shift z v t i) (v i) 0 := by
  simpa [shift] using ((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (z i)

omit [Fintype ι] in
lemma edge_deriv (hz : ∀ i, 0 < z i) (v : ι → ℝ) (i j : ι) :
    HasDerivAt (fun t => edgeKL (shift z v t i) (shift z v t j))
      ((log (z i)-log (z j))*v i+(1-z i/z j)*v j) 0 := by
  have hi := shift_deriv z v i
  have hj := shift_deriv z v j
  have hp (k) : shift z v 0 k ≠ 0 := by simpa [shift] using (hz k).ne'
  convert ((hi.mul ((hi.log (hp i)).sub (hj.log (hp j)))).sub hi).add hj using 1
  · rfl
  simp [shift]
  have ha := hz i
  have hb := hz j
  field_simp
  ring

lemma directed_deriv (h : Network q r m g) (hz : ∀ i, 0 < z i) (v : ι → ℝ) :
    HasDerivAt (fun t => directed q r (shift z v t)) (∑ i, q i*v i*force r z i) 0 := by
  rw [← plane_sum h]
  unfold directed
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  exact (edge_deriv hz v i j).const_mul _

lemma density_entropy (h : Network q r m g) (z : ι → ℝ) :
    classicalD q (fun i => q i*z i) = ∑ i, q i*(z i*log (z i)) := by
  unfold classicalD
  exact sum_congr rfl fun i _ => by rw [mul_div_cancel_left₀ _ (h.positive i).ne',mul_assoc]

lemma density_deriv (h : Network q r m g) (hz : ∀ i, 0 < z i) (v : ι → ℝ) :
    HasDerivAt (fun t => classicalD q (fun i => q i*shift z v t i))
      (∑ i, q i*(v i*(log (z i)+1))) 0 := by
  simp_rw [density_entropy h]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hi := shift_deriv z v i
  have hp : shift z v 0 i ≠ 0 := by simpa [shift] using (hz i).ne'
  convert (hi.mul (hi.log hp)).const_mul (q i) using 1
  simp [shift,mul_div_cancel₀ _ (hz i).ne']
  left
  ring

/-! ## B. Stationarity -/

lemma tangent_zero (h : Network q r m g) (hz : ∀ i, 0 < z i) (hn : ∑ i, q i*z i = 1)
    (ha : PopulationBound q r a) (he : directed q r z = a*classicalD q (fun i => q i*z i))
    (v : ι → ℝ) (hv : ∑ i, q i*v i = 0) :
    ∑ i, q i*v i*(force r z i-a*(log (z i)+1)) = 0 := by
  let f := fun t => directed q r (shift z v t) -
    a*classicalD q (fun i => q i*shift z v t i)
  have hm : IsLocalMin f 0 := by
    have hp : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < shift z v t i := by
      refine eventually_all.mpr fun i => (shift_deriv z v i).continuousAt.eventually
        (lt_mem_nhds ?_)
      simpa [shift] using hz i
    filter_upwards [hp] with t ht
    have h0 : shift z v 0 = z := by funext i; simp [shift]
    change f 0 ≤ f t
    unfold f
    rw [h0,he,sub_self,directed_eq h,sub_nonneg]
    apply ha _ (fun i => mul_pos (h.positive i) (ht i))
    simp only [shift,mul_add,sum_add_distrib,hn]
    simp_rw [mul_left_comm (q _) t,← mul_sum,hv]
    ring
  have hd := hm.hasDerivAt_eq_zero ((directed_deriv h hz v).sub ((density_deriv h hz v).const_mul a))
  rw [← hd,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma same_force (h : Network q r m g) (hz : ∀ i, 0 < z i) (hn : ∑ i, q i*z i = 1)
    (ha : PopulationBound q r a) (he : directed q r z = a*classicalD q (fun i => q i*z i))
    (i j : ι) (hij : z i = z j) : force r z i = force r z j := by
  classical
  let v := fun k => ((if k = i then 1 else 0) - (if k = j then 1 else 0)) / q k
  have hv (k) : q k*v k = (if k = i then 1 else 0) - (if k = j then 1 else 0) :=
    mul_div_cancel₀ _ (h.positive k).ne'
  have hh := tangent_zero h hz hn ha he v (by simp [hv,sum_sub_distrib])
  simp [hv,sub_mul,sum_sub_distrib,hij] at hh
  linarith

lemma response_ne {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hne : b ≠ c) :
    response b c ≠ 0 := by
  unfold response
  rcases lt_or_gt_of_ne hne with h|h
  · have hd := (one_lt_div hb).mpr h
    linarith only [hd,log_lt_log hb h]
  have hd := (div_lt_one hb).mpr h
  linarith only [hd,log_lt_log hc h]

/-- A sharp nonconstant two-level trial forces strong lumpability. -/
lemma lumpable_of_touch (h : Network q r m g) (f : Bool → ℝ) (hf : ∀ b, 0 < f b)
    (hd : f true ≠ f false) (hn : ∑ i, q i*f (s i) = 1)
    (ha : PopulationBound q r a)
    (he : directed q r (fun i => f (s i)) = a*classicalD q (fun i => q i*f (s i))) :
    Lumpable r s := by
  intro i j hij
  have hh := same_force h (z := fun k => f (s k)) (fun k => hf _) hn ha he i j (by rw [hij])
  rw [force_split r s f hf,force_split r s f hf,hij] at hh
  exact mul_right_cancel₀ (response_ne (hf _) (hf _) (by cases s j <;> simp [hd,Ne.symm hd])) hh

end QuantumRelaxation.Cut
