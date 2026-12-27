/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetShape

/-!
# A dimension-dependent lower bound for uniform reset

At a two-level stationary spectrum, compare the logarithmic mean
with the geometric mean. Normalization then eliminates both levels.
-/

@[expose] public section
open Finset Real
namespace QuantumRelaxation.UniformReset

lemma log_secant {s : ℝ} (hs : 1 < s) : 2 * log s < s - 1/s := by
  let f := fun z : ℝ => z - 1/z - 2 * log z
  have hd (z : ℝ) (hz : 0 < z) :
      HasDerivAt f ((z-1)^2 / z^2) z := by
    have hi := hasDerivAt_id' z
    convert (hi.sub (hi.inv hz.ne')).sub ((hi.log hz.ne').const_mul 2) using 1
    · funext x
      simp [f]
    simp
    field_simp
    ring
  have hm : StrictMonoOn f (Set.Icc 1 s) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun z hz => (hd z (zero_lt_one.trans_le hz.1)).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro z hz
    have hp := zero_lt_one.trans hz.1
    rw [(hd z hp).deriv]
    exact div_pos (sq_pos_of_pos (sub_pos.mpr hz.1)) (by positivity)
  have h := hm (Set.left_mem_Icc.mpr hs.le) (Set.right_mem_Icc.mpr hs.le) hs
  simpa [f,sub_pos] using h

set_option maxHeartbeats 900000 in
lemma stationary_floor {a b u t c : ℝ} (hu : 0 < u) (hb : 0 < b) (hab : b < a)
    (hn : u*a + (1-u)*b = u) (he : slope u t a = slope u t b)
    (hc : 0 < c) (hq : c^2 ≤ 4*u*(1-u)) : 1+c < t := by
  have ha := hb.trans hab
  let s := sqrt (a/b)
  have hs : s^2 = a/b := sq_sqrt (div_pos ha hb).le
  have hp : 0 < s := sqrt_pos.mpr (div_pos ha hb)
  have h1 : 1 < s := by
    nlinarith only [hs,hp,(one_lt_div hb).mpr hab]
  have hl : log (a/u) - log (b/u) = 2 * log s := by
    rw [log_div ha.ne' hu.ne',log_div hb.ne' hu.ne',sub_sub_sub_cancel_right,
      ← log_div ha.ne' hb.ne',← hs,log_pow]
    norm_num
  have ht : (t-1)*(2*log s) = u/b-u/a := by
    rw [← hl]
    unfold slope at he
    linarith only [he]
  have hc' : c*s ≤ u/b := by
    have hx : u*s^2 + (1-u) = u/b := by
      rw [hs]
      field_simp
      linarith only [hn]
    rw [← hx]
    apply le_of_mul_le_mul_left _ hu
    linarith only [sq_nonneg (2*u*s-c),hq]
  have hy : (u/b)*(s-1/s) = (u/b-u/a)*s := by
    have hsa := (eq_div_iff hb.ne').mp hs
    rw [← hsa]
    field_simp
  have hz := log_secant h1
  have hl' : 0 < 2*log s := mul_pos (by norm_num) (log_pos h1)
  have h : c*(2*log s) < (t-1)*(2*log s) := by
    rw [ht]
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [← hy,mul_right_comm]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hz (mul_pos hc hp))
      (mul_le_mul_of_nonneg_right hc' (hl'.trans hz).le)
  linarith only [lt_of_mul_lt_mul_right h hl'.le]

variable {ι H : Type*} [Fintype ι] [Nontrivial ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma reset_floor (e : OrthonormalBasis ι ℂ H) {u c : ℝ}
    (hu : 0 < u) (hn : ∑ _i : ι, u = 1) (hd : 2 < Fintype.card ι)
    (hc : 0 < c) (hq : c^2 ≤ 4*u*(1-u)) :
    1+c < optimum e (fun _ => u) (refresh fun _ => u) := by
  classical
  obtain ⟨p,hp,h1,he,_,i,b,hb,hlo,hhi,hs⟩ := attained_shape e hu hn hd
  have hr := reset_network hu (fun _ : ι => le_rfl) hn
  have ha := (diagonal_iff e hu hn _).mp (sharp_constant e hr.positive hn hr.rates).1
  obtain ⟨j,hj⟩ := exists_ne i
  have h := stationary hu hp h1 ha he i j
  rw [hs j hj] at h
  refine stationary_floor hu hb (hlo.trans hhi) ?_ h hc hq
  have ht : ∑ k, (p k-b) = p i-b := by
    apply sum_eq_single i
    · intro k _ hk
      rw [hs k hk,sub_self]
    simp
  rw [sum_sub_distrib,h1,sum_const,card_univ,nsmul_eq_mul] at ht
  rw [sum_const,card_univ,nsmul_eq_mul] at hn
  linarith only [congrArg (fun z => u*z) ht,congrArg (fun z => z*b) hn]

lemma reset_floor_sqrt (e : OrthonormalBasis ι ℂ H) {u : ℝ}
    (hu : 0 < u) (hn : ∑ _i : ι, u = 1) (hd : 2 < Fintype.card ι) :
    1 + 2 * sqrt (u*(1-u)) < optimum e (fun _ => u) (refresh fun _ => u) := by
  have h : u < 1 := by
    have hc : (2:ℝ) < Fintype.card ι := by exact_mod_cast hd
    have h1 := hn
    rw [sum_const,card_univ,nsmul_eq_mul] at h1
    nlinarith only [h1,mul_lt_mul_of_pos_right hc hu,hu]
  have hp := mul_pos hu (sub_pos.mpr h)
  apply reset_floor e hu hn hd (by positivity)
  rw [mul_pow,sq_sqrt hp.le]
  exact le_of_eq (by ring)

end QuantumRelaxation.UniformReset
