/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.MovingLog

/-!
# Executable uniform reset enclosures
A total rational program returns a certified interval of prescribed width.

## i. Overview
At round n use n contractions and n logarithm terms. Initial rounds
may touch a pole, so the stopping predicate explicitly checks readiness.

## ii. Key results
* `stops` proves termination at every positive tolerance.
* `resetInterval_spec` locates the sharp quantum rate in dimension n+3.

## iii. Table of contents
* A. Convergence of rate intervals
* B. Certified stopping

## iv. References
Uses the contact equation and the moving series estimates from MovingLog.
-/

@[expose] public section
open Real Filter Topology
namespace QuantumRelaxation.UniformReset

/-! ## A. Convergence of rate intervals -/

variable {u ε : ℚ} {t x : ℝ}

/-- Candidate endpoints at a fixed search depth. -/
def candidate (hu : Searchable u) (n : ℕ) :=
  enclose u (locate hu n).lo (locate hu n).hi n

lemma ratio_limit (hu : 0 < u) (hx : x < 1) {a : ℕ → ℚ}
    (ha : Tendsto (fun n => (a n:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n => (ratioQ u (a n):ℝ)) atTop (𝓝 (ratioR u x)) := by
  have hp : (0:ℝ) < u := by exact_mod_cast hu
  simp only [ratio_cast,ratioR]
  exact (ha.mul_const _).div ((ha.const_sub 1).const_mul _) (mul_pos hp (sub_pos.mpr hx)).ne'

lemma rate_limits (hu : Searchable u) (h : Contact u t x) :
    Tendsto (fun n => ((candidate hu n).1 : ℝ)) atTop (𝓝 t) ∧
    Tendsto (fun n => ((candidate hu n).2 : ℝ)) atTop (𝓝 t) := by
  have hp : (0:ℝ) < u := by exact_mod_cast hu.1
  have hr := ratio_one hp h.2.1 h.2.2.1
  obtain ⟨ha,hb⟩ := window_limits hu h
  have hl := (moving_log hr (ratio_limit hu.1 h.2.2.1 ha)).1
  have hh := (moving_log hr (ratio_limit hu.1 h.2.2.1 hb)).2
  have hd := (mul_pos (mul_pos (hp.trans h.2.1) (sub_pos.mpr h.2.2.1)) (log_pos hr)).ne'
  have h₁ := ((ha.sub_const (u:ℝ)).div ((hb.mul (ha.const_sub 1)).mul hh) hd).const_add 1
  have h₂ := ((hb.sub_const (u:ℝ)).div ((ha.mul (hb.const_sub 1)).mul hl) hd).const_add 1
  rw [← odds_rate hp h]
  dsimp only [candidate,enclose]
  push_cast
  exact ⟨h₁,h₂⟩

/-! ## B. Certified stopping -/

/-- Accept only valid, sufficiently narrow intervals. -/
def doneAt (hu : Searchable u) (ε : ℚ) (n : ℕ) : Bool :=
  ready u (locate hu n).lo (locate hu n).hi n &&
    decide ((candidate hu n).2 - (candidate hu n).1 < ε)

lemma stops (hu : Searchable u) (he : 0 < ε) : ∃ n, doneAt hu ε n = true := by
  obtain ⟨t,x,h⟩ := hu.2.2
  have hp : (0:ℝ) < u := by exact_mod_cast hu.1
  have hr := ratio_one hp h.2.1 h.2.2.1
  obtain ⟨ha,hb⟩ := window_limits hu h
  have hl := (moving_log hr (ratio_limit hu.1 h.2.2.1 ha)).1
  obtain ⟨hc,hd⟩ := rate_limits hu h
  have hw := hd.sub hc
  rw [sub_self] at hw
  have hz : (0:ℝ) < ε := by exact_mod_cast he
  apply Eventually.exists (f := atTop)
  filter_upwards [ha.eventually (lt_mem_nhds h.2.1),hb.eventually (gt_mem_nhds h.2.2.1),
    hl.eventually (lt_mem_nhds (log_pos hr)),hw.eventually (gt_mem_nhds hz)] with n a b c d
  simp only [doneAt,Bool.and_eq_true,ready,decide_eq_true_eq]
  change (u:ℝ) < (locate hu n).lo at a
  change ((locate hu n).hi:ℝ) < 1 at b
  change (0:ℝ) < logLo (ratioQ u (locate hu n).lo) n at c
  change ((candidate hu n).2:ℝ) - (candidate hu n).1 < ε at d
  exact ⟨⟨by exact_mod_cast a,by exact_mod_cast b,by exact_mod_cast c⟩,by exact_mod_cast d⟩

/-- Search for the first valid enclosure. Termination proofs erase at runtime. -/
def solveReset (hu : Searchable u) (he : 0 < ε) :=
  candidate hu (Nat.find (stops hu he))

lemma solveReset_spec (hu : Searchable u) (he : 0 < ε) (h : Contact u t x) :
    let p := solveReset hu he
    (p.1:ℝ) ≤ t ∧ t ≤ (p.2:ℝ) ∧ p.2-p.1 < ε := by
  let n := Nat.find (stops hu he)
  have hs := Nat.find_spec (stops hu he)
  rw [doneAt,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨ha,hb⟩ := (locate_spec hu h n).1
  obtain ⟨hl,hr⟩ := enclose_sound hu.1 h ha hb hs.1
  exact ⟨hl,hr,hs.2⟩

/-- The input n denotes a uniform network of size n+3. -/
def resetInterval (n : ℕ) (ε : ℚ) (he : 0 < ε) := solveReset (uniform_searchable n) he

lemma resetInterval_spec {ι H : Type*} [Fintype ι] [Nontrivial ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : OrthonormalBasis ι ℂ H)
    {n : ℕ} (hn : Fintype.card ι = n+3) (he : 0 < ε) :
    let q := fun _ : ι => 1 / (Fintype.card ι:ℝ)
    let p := resetInterval n ε he
    (p.1:ℝ) ≤ optimum e q (refresh q) ∧ optimum e q (refresh q) ≤ (p.2:ℝ) ∧ p.2-p.1 < ε := by
  have hh : (0:ℝ) < 1 / (Fintype.card ι:ℝ) := by positivity
  obtain ⟨x,hx,_⟩ := optimal_contact e hh (by simp) (by omega)
  have hp : ((1/((n:ℚ)+3) : ℚ) : ℝ) = 1 / (Fintype.card ι:ℝ) := by rw [hn]; push_cast; rfl
  apply solveReset_spec (uniform_searchable n) he (x := x)
  rw [hp]
  exact hx

end QuantumRelaxation.UniformReset
