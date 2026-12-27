/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.RankStability
public import PhyslibAlpha.Plasma.CubicObstruction
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity

/-!
# Optimal exponent for matched cold flows at common voltage
The compact pulse attains the linear bound on the labels swept by the field zero.

## i. Overview

The initial spatial charge is identical. At time one an arbitrarily small
velocity pulse gives displacement equal to its maximum speed discrepancy
over the swept labels. Even measuring velocity on all labels and including
the initial current oscillation cannot give a uniform superlinear estimate.

## ii. Key results

* `saturates` proves exact attainment under common voltage.
* `optimal` excludes every real exponent greater than one.

## iii. Table of contents

- A. Pulse trajectories
- B. Sharp constants
- C. Optimal exponent

## iv. References

See RankStability for the upper bound and CubicObstruction for the initial traces.
-/

@[expose] public section
noncomputable section
namespace TwoStream.Pulse
open Set Real Filter Topology

/-! ## A. Pulse trajectories -/

variable {δ t : ℝ}

lemma flow (h : small δ) :
    Rank.Flow (Icc (-1) 0) 1 (fun u => -u) (path δ) (speed δ) (E δ) := by
  constructor
  · intro u hu a _ b _ l
    exact ordered h hu (add_lt_add_left l u)
  · intro u hu a _
    rw [path,gauss h hu,sub_neg_eq_add]
  · exact fun u hu a _ => (motion h hu a).1
  · exact fun u hu a _ => (motion h hu a).2

lemma currentExact (h : small δ) (ht : t ∈ Icc (0:ℝ) 1) :
    |X δ t 0 - radius shape.l| = t^3/2 * |J δ (-t) - J 0 (-t)| := by
  have hr : -t ∈ Icc (-1:ℝ) 0 := ⟨neg_le_neg ht.2,neg_nonpos.mpr ht.1⟩
  have e := Rank.cubicCurrent (flow h) (flow baseline) ht hr rfl
    (by simp [path,X]) (currentLaw δ (-t)) (currentLaw 0 (-t))
  simp only [path,neg_add_cancel] at e
  rw [show X 0 t 0 = radius shape.l by norm_num [X,shape,radius]] at e
  exact e

/-! ## B. Sharp constants -/

lemma swept (h : small δ) {a : ℝ} (ha : a ∈ Icc (-1:ℝ) 0) :
    |speed δ a 0 - speed 0 a 0| ≤ 64*δ := by
  have l : 0 ≤ -a := neg_nonneg.mpr ha.2
  have u : -a ≤ 1 := by linarith [ha.1]
  have m : 0 ≤ 9-a^2 := by nlinarith
  have v : -a*(9-a^2) ≤ 8 := by
    nlinarith [mul_nonneg (show 0 ≤ 1+a by linarith)
      (show 0 ≤ 8+a-a^2 by nlinarith)]
  have sq : (-a*(9-a^2))^2 ≤ 64 := by nlinarith [mul_nonneg l m]
  have z : |bump a| ≤ 64 := by
    have a3 : a^3 ≤ 0 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg ha.2 (sq_nonneg a)]
    rw [bump,cut,max_eq_left m,abs_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg a3 (sq_nonneg _))]
    linarith [mul_le_mul_of_nonneg_right u (sq_nonneg (-a*(9-a^2)))]
  simp only [speed,zero_mul,add_zero,add_sub_cancel_left,abs_mul,abs_of_nonneg h.1]
  exact (mul_le_mul_of_nonneg_left z h.1).trans_eq (mul_comm _ _)

lemma saturates (h : small δ) :
    (∀ a ∈ Icc (-1:ℝ) 0, |speed δ a 0 - speed 0 a 0| ≤ 64*δ) ∧
    |speed δ (-1) 0 - speed 0 (-1) 0| = 64*δ ∧
    |X δ 1 0 - radius shape.l| = 64*δ ∧
    (∀ u ∈ Icc (0:ℝ) 1, (∫ x in (0:ℝ)..128/3, E δ u x) = 0) := by
  refine ⟨fun _ ha => swept h ha,?_,shift h,fun _ hu => voltage h hu⟩
  rw [show speed δ (-1) 0 - speed 0 (-1) 0 = -(64*δ) by
    norm_num [speed,bump,cut,max_def]; ring,abs_neg,
    abs_of_nonneg (mul_nonneg (by norm_num) h.1)]

/-! ## C. Optimal exponent -/

lemma allSpeeds (h : small δ) (a : ℝ) :
    |speed δ a 0 - speed 0 a 0| ≤ 2187*δ := by
  have e := error h a
  by_cases l : 9 ≤ a^2
  · simp only [speed,off l,mul_zero,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) h.1
  have q : speed δ a 0 - speed 0 a 0 = (J δ a - J 0 a)*a^2/2 := by
    linarith [currentLaw δ a,currentLaw 0 a]
  rw [q,abs_div,abs_mul,abs_of_nonneg (sq_nonneg a),abs_of_pos (show (0:ℝ) < 2 from two_pos)]
  linarith [mul_le_mul e (le_of_not_ge l) (sq_nonneg a)
    (mul_nonneg (by norm_num) h.1)]

/-- No fixed prefactor works even for arbitrarily small full velocity
and current budgets, with identical initial charge and common voltage. -/
lemma optimal {α η : ℝ} (ha : 1 < α) (K : ℝ) (he : 0 < η) :
    ∃ δ ε : ℝ, small δ ∧ 0 < ε ∧ ε < η ∧
      (∀ x, E δ 0 x = E 0 0 x) ∧
      (∀ a, |speed δ a 0 - speed 0 a 0| ≤ ε) ∧
      (∀ x y, |(spatial δ x - spatial 0 x) - (spatial δ y - spatial 0 y)| ≤ ε) ∧
      (∀ u ∈ Icc (0:ℝ) 1, (∫ x in (0:ℝ)..128/3, E δ u x) = 0) ∧
      K * ε ^ α < |X δ 1 0 - radius shape.l| := by
  have p := sub_pos.mpr ha
  have c : Continuous (fun u : ℝ => K * u ^ (α-1)) :=
    continuous_const.mul (continuous_id'.rpow_const (fun _ => Or.inr p.le))
  have z : ∀ᶠ u in 𝓝[>] (0:ℝ), K * u ^ (α-1) < 64/2187 :=
    (c.continuousAt.eventually (gt_mem_nhds
      (show K * (0:ℝ) ^ (α-1) < 64/2187 by rw [zero_rpow p.ne']; norm_num))).filter_mono
        nhdsWithin_le_nhds
  have q : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioc (0:ℝ) (2187/100000) :=
    Ioc_mem_nhdsGT (by norm_num)
  obtain ⟨ε,⟨hε,l⟩,v⟩ := ((q.and (eventually_lt_nhds he |>.filter_mono
    nhdsWithin_le_nhds)).and z).exists
  have h : small (ε/2187) := ⟨by linarith [hε.1],by linarith [hε.2]⟩
  refine ⟨_,ε,h,hε.1,l,initial _,fun a => by linarith [allSpeeds h a],
    fun x y => by linarith [spatialBound h x y,hε.1],fun _ hu => voltage h hu,?_⟩
  have w : ε ^ α = ε ^ (α-1) * ε := by
    rw [← Real.rpow_add_one hε.1.ne',sub_add_cancel]
  rw [shift h,w]
  linarith [mul_lt_mul_of_pos_right v hε.1]

end TwoStream.Pulse
