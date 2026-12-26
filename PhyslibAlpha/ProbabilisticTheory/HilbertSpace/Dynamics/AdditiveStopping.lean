/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.MultiscaleBounds

/-!
# Additive certificates and finite-window stability

Retain the best upper bound seen so far. A narrow enclosure certifies
absolute accuracy. A stable window has a separate computable bound even
when the lower estimate is loose. A stable window need not certify accuracy.
-/

@[expose] public section
open Finset Filter
namespace QuantumRelaxation.Grid
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
variable (q : ι → ℚ) (r : ι → ι → ℚ)

/-- Running minimum, initialized by the cut search. -/
def ceilingAt : ℕ → ℚ
  | 0 => upperCut q r
  | n+1 => min (ceilingAt n) ((upper q r n).getD (upperCut q r))

/-- A strict additive certificate. -/
def certified (ε : ℚ) (n : ℕ) :=
  decide (ceilingAt q r n < multiscale q r + ε)

/-- Maximum number of disjoint drops of at least ε. -/
def dropBudget (ε : ℚ) := ⌊(upperCut q r - multiscale q r) / ε⌋₊

lemma ceiling_antitone : Antitone (ceilingAt q r) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [ceilingAt]
  exact min_le_left _ _

variable {q r} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H)
local notation "Q" => (fun i => (q i : ℝ))
local notation "R" => (fun i j => (r i j : ℝ))
variable (hq : ∀ i, 0 < q i) (hb : ∀ i j, q i * r i j = q j * r j i)
variable (hn : ∑ i, q i = 1) (hr : ∀ i j, 0 ≤ r i j)
include hq hb hn hr

lemma ceiling_sound (n : ℕ) : optimum e Q R ≤ (ceilingAt q r n : ℝ) := by
  have h := upper_sound_cuts e hq hb hn hr
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [ceilingAt,Rat.cast_min,le_min_iff]
    refine ⟨ih,?_⟩
    cases he : upper q r n with
    | none => exact h
    | some a => exact (upper_sound e q r hq hn hr hb he).le

lemma certified_error {ε : ℚ} {n : ℕ} (h : certified q r ε n = true) :
    0 ≤ (ceilingAt q r n : ℝ) - optimum e Q R ∧
      (ceilingAt q r n : ℝ) - optimum e Q R < ε := by
  rw [certified,decide_eq_true_eq] at h
  have hh : (ceilingAt q r n : ℝ) < (multiscale q r : ℝ) + ε := by exact_mod_cast h
  exact ⟨sub_nonneg.mpr (ceiling_sound e hq hb hn hr n),
    by linarith only [hh,multiscale_sound e hq hb hn hr]⟩

/-- Exact termination criterion, including the obstruction at equality. -/
lemma certification_iff (ε : ℚ) :
    (∃ n, certified q r ε n = true) ↔
      optimum e Q R < (multiscale q r : ℝ) + ε := by
  constructor
  · rintro ⟨n,h⟩
    rw [certified,decide_eq_true_eq] at h
    exact (ceiling_sound e hq hb hn hr n).trans_lt (by exact_mod_cast h)
  intro h
  obtain ⟨n,a,ha,_,hu⟩ := (upper_converges e q r hq hn hr hb (sub_pos.mpr h)).exists
  have ht : (a : ℝ) < (multiscale q r : ℝ) + ε := by linarith only [hu]
  refine ⟨n+1,?_⟩
  rw [certified,decide_eq_true_eq,ceilingAt,ha]
  exact lt_of_le_of_lt (min_le_right _ _) (by exact_mod_cast ht : a < multiscale q r + ε)

include e in
lemma drops_bounded {ε : ℚ} (he : 0 < ε) (f : ℕ → ℕ) (k : ℕ)
    (hd : ∀ i < k, ε ≤ ceilingAt q r (f i) - ceilingAt q r (f (i+1))) :
    k ≤ dropBudget q r ε := by
  apply Nat.le_floor
  rw [le_div_iff₀ he]
  have hsum : (k : ℚ) * ε ≤ ceilingAt q r (f 0) - ceilingAt q r (f k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      linarith only [ih (fun i hi => hd i (by omega)),hd k (by omega)]
  have hu : ceilingAt q r (f 0) ≤ upperCut q r := ceiling_antitone q r (Nat.zero_le _)
  have hl : multiscale q r ≤ ceilingAt q r (f k) := Rat.cast_le.mp
    ((multiscale_sound e hq hb hn hr).trans (ceiling_sound e hq hb hn hr _))
  linarith

include e in
/-- For any requested horizon function, only a bounded number of consecutive
windows need be checked to find one with total variation less than ε. -/
lemma stable_window {ε : ℚ} (he : 0 < ε) (f : ℕ → ℕ) :
    ∃ i ≤ dropBudget q r ε, ∀ a b, f i ≤ a → a ≤ b → b ≤ f (i+1) →
      ceilingAt q r a - ceilingAt q r b < ε := by
  have hw : ∃ i ≤ dropBudget q r ε,
      ceilingAt q r (f i) - ceilingAt q r (f (i+1)) < ε := by
    by_contra! h
    have hh := drops_bounded e hq hb hn hr he f (dropBudget q r ε + 1)
      (fun i hi => h i (Nat.le_of_lt_succ hi))
    omega
  obtain ⟨i,hi,hh⟩ := hw
  exact ⟨i,hi,fun a b ha _ hb' => lt_of_le_of_lt
    (sub_le_sub (ceiling_antitone q r ha) (ceiling_antitone q r hb')) hh⟩

end QuantumRelaxation.Grid
