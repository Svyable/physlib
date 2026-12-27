/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetFloor

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetContact

/-!
# Locating the uniform reset optimizer
The sharp rate and the large eigenvalue solve a pair of scalar equations.

## i. Overview
Grouping equal eigenvalues preserves the slack and its first variation.
A marginal sign oracle halves the search interval at each step.

## ii. Key results
* `optimal_contact` connects the scalar problem to the quantum optimum.
* `bisect_spec` gives coverage and exact width for each finite search.

## iii. Table of contents
* A. Spectral reduction
* B. Binary search

## iv. References
Uses the attained spectrum of ResetShape and the comparison in ResetContact.
-/

@[expose] public section
open Finset Real
namespace QuantumRelaxation.UniformReset

/-! ## A. Spectral reduction -/

variable {ι H : Type*} [Fintype ι] {u t x b : ℝ}

lemma group_contact {p : ι → ℝ} {i : ι} (hu : 0 < u) (hn : ∑ _k : ι, u = 1)
    (hv : u < 1) (ht : 0 < t) (hb : 0 < b) (hi : u < p i)
    (hs : ∀ j, j ≠ i → p j = b) (h1 : ∑ k, p k = 1)
    (he : loss u p = t * entropy u p) (hm : slope u t (p i) = slope u t b) :
    Contact u t (p i) := by
  classical
  have hg (f : ℝ → ℝ) :
      ∑ k, f (p k) = f (p i) + ((Fintype.card ι:ℝ)-1)*f b := by
    have hh : ∑ k, (f (p k)-f b) = f (p i)-f b := by
      apply sum_eq_single i
      · intro k _ hk
        rw [hs k hk,sub_self]
      simp
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hh
    linarith only [hh]
  rw [sum_const,card_univ,nsmul_eq_mul] at hn
  have hw : ((Fintype.card ι:ℝ)-1)*u = 1-u := by linarith
  have hz : ((Fintype.card ι:ℝ)-1)*b = 1-p i := by
    have h := hg (fun z => z)
    linarith only [h,h1]
  have ha := sub_pos.mpr hv
  have hc : 0 < (Fintype.card ι:ℝ)-1 := pos_of_mul_pos_left (hw.symm ▸ ha) hu.le
  have hd : 0 < 1-p i := hz ▸ mul_pos hc hb
  have hr : (1-p i)/(1-u) = b/u := by
    rw [← hz,← hw,mul_div_mul_left _ _ hc.ne']
  refine ⟨ht,hi,sub_pos.mp hd,?_,?_⟩
  · have ha' := hg (term u t)
    rw [slack_sum,he,sub_self] at ha'
    unfold binarySlack term
    rw [hr,← hw,← hz]
    unfold term at ha'
    linarith only [ha']
  have hr' : (1-u)/(1-p i) = u/b := by
    rw [← hz,← hw,mul_div_mul_left _ _ hc.ne']
  rw [marginal,hm]
  simp only [slope,hr,hr',sub_self]

variable [Nontrivial ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The optimal rate has one and only one large eigenvalue parameter. -/
lemma optimal_contact (e : OrthonormalBasis ι ℂ H)
    (hu : 0 < u) (hn : ∑ _k : ι, u = 1) (hd : 2 < Fintype.card ι) :
    ∃! x, Contact u (optimum e (fun _ => u) (refresh fun _ => u)) x := by
  obtain ⟨p,hp,h1,he,_,i,y,hy,_,hhi,hs⟩ := attained_shape e hu hn hd
  have hr := reset_network hu (fun _ : ι => le_rfl) hn
  have ha := (diagonal_iff e hu hn _).mp (sharp_constant e hr.positive hn hr.rates).1
  obtain ⟨j,hj⟩ := exists_ne i
  have h := stationary hu hp h1 ha he i j
  rw [hs j hj] at h
  have ht := reset_floor_sqrt e hu hn hd
  have hc := group_contact hu hn (hhi.trans_le (by
    have hm := single_le_sum (f := p) (fun k _ => (hp k).le) (mem_univ i)
    exact hm.trans_eq h1)) (lt_trans (by positivity) ht) hy hhi hs h1 he h
  exact ⟨p i,hc,fun _ hk => (contact_unique hu hk hc).2⟩

/-- Any nonuniform positive-rate contact certifies the quantum optimum. -/
lemma rate_of_contact (e : OrthonormalBasis ι ℂ H)
    (hu : 0 < u) (hn : ∑ _k : ι, u = 1) (hd : 2 < Fintype.card ι)
    (h : Contact u t x) : t = optimum e (fun _ => u) (refresh fun _ => u) := by
  obtain ⟨_,hk,_⟩ := optimal_contact e hu hn hd
  exact (contact_unique hu h hk).1

/-! ## B. Binary search -/

/-- The entropy quotient at a proposed large eigenvalue. -/
noncomputable def trialRate (u y : ℝ) := binarySlack u 0 y / binaryEntropy u y

lemma trial_zero {y : ℝ} (hu : 0 < u) (hy : u < y) (hy' : y < 1) :
    binarySlack u (trialRate u y) y = 0 := by
  rw [slack_change u (trialRate u y) 0 y,zero_sub,neg_mul,trialRate,
    div_mul_cancel₀ _ (binaryEntropy_pos hu hy hy').ne',add_neg_cancel]

/-- An exact comparison of real logarithms. A tie retains the right half. -/
noncomputable def moveRight (u : ℝ) (y : ℚ) : Bool := by
  classical
  exact decide (marginal u (trialRate u y) y ≤ 0)

/-- Rational endpoint updates parameterized by a sign oracle. -/
def bisect (right : ℚ → Bool) (a b : ℚ) : ℕ → ℚ × ℚ
  | 0 => (a,b)
  | n+1 =>
    let p := bisect right a b n
    let m := (p.1+p.2)/2
    if right m then (m,p.2) else (p.1,m)

lemma bisect_width (right : ℚ → Bool) (a b : ℚ) (n : ℕ) :
    (bisect right a b n).2 - (bisect right a b n).1 = (b-a)/2^n := by
  induction n with
  | zero => simp [bisect]
  | succ n ih =>
    have hw : (b-a)/2^(n+1) = ((b-a)/2^n)/2 := by rw [pow_succ,div_div]
    rw [hw,← ih,bisect]
    split <;> ring

/-- Every iterate brackets the large eigenvalue. The initial interval may
include both singular endpoints, since only interior points are queried. -/
lemma bisect_spec (a : ℚ) (ha : (a:ℝ) = u) (hu : 0 < u) (h : Contact u t x) (n : ℕ) :
    let p := bisect (moveRight u) a 1 n
    u ≤ (p.1:ℝ) ∧ (p.1:ℝ) ≤ x ∧ x ≤ (p.2:ℝ) ∧ (p.2:ℝ) ≤ 1 := by
  induction n with
  | zero => simp [bisect,ha,h.2.1.le,h.2.2.1.le]
  | succ n ih =>
    let p := bisect (moveRight u) a 1 n
    let m := (p.1+p.2)/2
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    have hm : (m:ℝ) = ((p.1:ℝ)+p.2)/2 := by unfold m; push_cast; rfl
    have hl : u < (m:ℝ) := by unfold p at hm; linarith only [h₁,h₃,hm,h.2.1]
    have hr : (m:ℝ) < 1 := by unfold p at hm; linarith only [h₂,h₄,hm,h.2.2.1]
    have hs := marginal_sign hu h hl hr (trial_zero hu hl hr)
    rw [bisect]
    by_cases he : marginal u (trialRate u m) m ≤ 0
    · have hb : moveRight u m = true := by simp [moveRight,he]
      change let q := if moveRight u m then (m,p.2) else (p.1,m)
             u ≤ (q.1:ℝ) ∧ (q.1:ℝ) ≤ x ∧ x ≤ (q.2:ℝ) ∧ (q.2:ℝ) ≤ 1
      rw [ite_eq_left hb]
      exact ⟨hl.le,le_of_not_gt (fun hh => he.not_gt (hs.2 hh)),h₃,h₄⟩
    have hb : moveRight u m ≠ true := by simp [moveRight,he]
    change let q := if moveRight u m then (m,p.2) else (p.1,m)
           u ≤ (q.1:ℝ) ∧ (q.1:ℝ) ≤ x ∧ x ≤ (q.2:ℝ) ∧ (q.2:ℝ) ≤ 1
    rw [ite_eq_right hb]
    exact ⟨h₁,h₂,le_of_not_gt (fun hh => he (hs.1 hh).le),hr.le⟩

end QuantumRelaxation.UniformReset
