/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ResetSign

/-!
# Terminating rational search for the reset spectrum
Two interior probes avoid equality at a single trial.

## i. Overview
At least one of the two strict comparisons must eventually succeed.
The existence of the stationary spectrum enters only the proof of termination.

## ii. Key results
* `race_terminates` proves that every refinement terminates.
* `locate_spec` proves containment and the exact geometric width.

## iii. Table of contents
* A. Certified signs
* B. Two-probe search

## iv. References
Uses ResetSign for rational bounds and ResetBisection for existence.
-/

@[expose] public section
open Real Filter Topology
namespace QuantumRelaxation.UniformReset

/-! ## A. Certified signs -/

variable {u y : ℚ} {x t : ℝ}

lemma weighted_sign (hu : 0 < u) (h : Contact u t x) (hy : u < y) (hz : y < 1) :
    ((y:ℝ) < x → weighted u y < 0) ∧ (x < (y:ℝ) → 0 < weighted u y) := by
  have ha : (0:ℝ) < u := by exact_mod_cast hu
  have hb : (u:ℝ) < y := by exact_mod_cast hy
  have hc : (y:ℝ) < 1 := by exact_mod_cast hz
  have hs := marginal_sign ha h hb hc (trial_zero ha hb hc)
  have hd := binaryEntropy_pos ha hb hc
  exact ⟨fun hl => mul_neg_of_neg_of_pos (hs.1 hl) hd,fun hr => mul_pos (hs.2 hr) hd⟩

/-- A rational interval inside the closed spectral search domain. -/
structure Window (u : ℚ) where
  lo : ℚ
  hi : ℚ
  left : u ≤ lo
  gap : lo < hi
  right : hi ≤ 1

/-- Interior probe nearer the lower end. -/
def firstProbe (w : Window u) := (2*w.lo+w.hi)/3

/-- Interior probe nearer the upper end. -/
def lastProbe (w : Window u) := (w.lo+2*w.hi)/3

lemma inside (w : Window u) :
    w.lo < firstProbe w ∧ firstProbe w < lastProbe w ∧ lastProbe w < w.hi := by
  unfold firstProbe lastProbe
  exact ⟨by linarith only [w.gap],by linarith only [w.gap],by linarith only [w.gap]⟩

/-- Domain of the rational search. No real data is stored at runtime. -/
def Searchable (u : ℚ) : Prop := 0 < u ∧ u < 1 ∧ ∃ t x, Contact u t x

lemma race_terminates (hu : Searchable u) (w : Window u) :
    ∃ n, (probe u (firstProbe w) n).2 < 0 ∨ 0 < (probe u (lastProbe w) n).1 := by
  obtain ⟨hp,_,t,x,h⟩ := hu
  obtain ⟨ha,hb,hc⟩ := inside w
  have hl := w.left.trans_lt ha
  have hr := hc.trans_le w.right
  rcases lt_or_ge (firstProbe w : ℝ) x with hx|hx
  · have hs := (weighted_sign hp h hl (hb.trans hr)).1 hx
    obtain ⟨n,hn⟩ := ((probe_limits hp hl (hb.trans hr)).2.eventually
      (gt_mem_nhds hs)).exists
    refine ⟨n,Or.inl ?_⟩
    exact_mod_cast (show ((probe u (firstProbe w) n).2 : ℝ) < 0 from hn)
  have hs := (weighted_sign hp h (hl.trans hb) hr).2 (hx.trans_lt (Rat.cast_lt.mpr hb))
  obtain ⟨n,hn⟩ := ((probe_limits hp (hl.trans hb) hr).1.eventually
    (lt_mem_nhds hs)).exists
  refine ⟨n,Or.inr ?_⟩
  exact_mod_cast (show (0:ℝ) < (probe u (lastProbe w) n).1 from hn)

/-! ## B. Two-probe search -/

/-- Use the first precision certifying a strict sign on either side. -/
def advance (hu : Searchable u) (w : Window u) : Window u :=
  let n := Nat.find (race_terminates hu w)
  if (probe u (firstProbe w) n).2 < 0 then
    ⟨firstProbe w,w.hi,w.left.trans (inside w).1.le,(inside w).2.1.trans (inside w).2.2,w.right⟩
  else
    ⟨w.lo,lastProbe w,w.left,(inside w).1.trans (inside w).2.1,(inside w).2.2.le.trans w.right⟩

lemma advance_contains (hu : Searchable u) (w : Window u) (h : Contact u t x)
    (hw : (w.lo:ℝ) ≤ x ∧ x ≤ (w.hi:ℝ)) :
    ((advance hu w).lo:ℝ) ≤ x ∧ x ≤ ((advance hu w).hi:ℝ) := by
  obtain ⟨ha,hb,hc⟩ := inside w
  have hl := w.left.trans_lt ha
  have hr := hc.trans_le w.right
  let n := Nat.find (race_terminates hu w)
  simp only [advance]
  split
  · rename_i he
    have hn : ((probe u (firstProbe w) n).2 : ℝ) < 0 := by exact_mod_cast he
    have hs := (probe_bounds hu.1 hl (hb.trans hr) n).2.trans_lt hn
    exact ⟨le_of_not_gt fun hx => hs.not_ge
      ((weighted_sign hu.1 h hl (hb.trans hr)).2 hx).le,hw.2⟩
  rename_i he
  have hn := (Nat.find_spec (race_terminates hu w)).resolve_left he
  have hv : (0:ℝ) < (probe u (lastProbe w) n).1 := by exact_mod_cast hn
  have hs := hv.trans_le (probe_bounds hu.1 (hl.trans hb) hr n).1
  exact ⟨hw.1,le_of_not_gt fun hx => hs.not_ge
    ((weighted_sign hu.1 h (hl.trans hb) hr).1 hx).le⟩

/-- Perform a prescribed number of certified interval contractions. -/
def locate (hu : Searchable u) : ℕ → Window u
  | 0 => ⟨u,1,le_rfl,hu.2.1,le_rfl⟩
  | n+1 => advance hu (locate hu n)

lemma locate_spec (hu : Searchable u) (h : Contact u t x) (n : ℕ) :
    let w := locate hu n
    ((w.lo:ℝ) ≤ x ∧ x ≤ (w.hi:ℝ)) ∧ w.hi-w.lo = (1-u)*(2/3)^n := by
  induction n with
  | zero => simp [locate,h.2.1.le,h.2.2.1.le]
  | succ n ih =>
    refine ⟨advance_contains hu _ h ih.1,?_⟩
    have hw := ih.2
    simp only [locate,advance,pow_succ,← mul_assoc,← hw]
    split <;> simp only [firstProbe,lastProbe] <;> ring

lemma uniform_searchable (n : ℕ) : Searchable (1/((n:ℚ)+3)) := by
  have hn : (0:ℚ) < (n:ℚ)+3 := by positivity
  refine ⟨by positivity,(div_lt_one hn).mpr (by linarith),?_⟩
  let e := EuclideanSpace.basisFun (Fin (n+3)) ℂ
  have hp : (0:ℝ) < ((1/((n:ℚ)+3) : ℚ) : ℝ) := by positivity
  obtain ⟨x,hx,_⟩ := optimal_contact e hp
    (by simp [div_eq_mul_inv]; field_simp) (by simp)
  exact ⟨_,x,hx⟩

/-- Search in dimension n+3 using rational arithmetic alone. -/
def resetWindow (n k : ℕ) : ℚ × ℚ :=
  let w := locate (uniform_searchable n) k
  (w.lo,w.hi)

end QuantumRelaxation.UniformReset
