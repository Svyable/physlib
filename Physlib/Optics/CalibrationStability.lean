/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Optics.ArrayRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Sharp stability of interferometric station calibration

Weighted paths control phase uncertainty and odd closed walks control log gain uncertainty.

## i. Overview

A baseline carries a nonnegative budget for the discrepancy between two predicted
responses. For two fits each within a given tolerance of the same measurement,
the sum of the tolerances is a valid discrepancy budget. Phase uses circular distance.

The statements characterize every attainable error magnitude, even for infinite arrays.
They need no shortest walk assumption. A missing path leaves the phase free up to a
half turn. Without an odd return walk the log gain error is unbounded.

## ii. Key results

- `Optics.Interferometry.Stability.phase_iff` gives the exact reference phase radius.
- `Optics.Interferometry.Stability.amplitude_iff` gives the exact log amplitude radius.

## iii. Table of contents

- A. Weighted walks
- B. Capped distances
- C. Phase stability
- D. Log amplitude stability
- E. Common noisy observations

## iv. References

- For the station model see Blackburn et al., Closure Statistics in Interferometric Data,
  ApJ 894, 31 (2020). https://doi.org/10.3847/1538-4357/ab8469

-/

@[expose] public section

noncomputable section

namespace Optics.Interferometry.Stability

open Real

/-!

## A. Weighted walks

-/

/-- The orientation used to store a baseline does not affect its noise budget. -/
def Link {V : Type*} (E : V → V → ℝ → Prop) (i j : V) (c : ℝ) : Prop :=
  0 ≤ c ∧ (E i j c ∨ E j i c)

/-- A walk from a fixed station with parity (true for odd) and accumulated budget. -/
inductive Walk {V : Type*} (E : V → V → ℝ → Prop) (r : V) : V → Bool → ℝ → Prop
  | start : Walk E r r false 0
  | step {i j p s c} : Walk E r i p s → Link E i j c → Walk E r j (!p) (s + c)

variable {V : Type*} {E : V → V → ℝ → Prop} {r i j : V} {p : Bool} {s c t : ℝ}

lemma Link.rev (h : Link E i j c) : Link E j i c := ⟨h.1, h.2.symm⟩

lemma Walk.nonneg (h : Walk E r i p s) : 0 ≤ s := by
  induction h with
  | start => exact le_rfl
  | step _ he ih => exact add_nonneg ih he.1

/-!

## B. Capped distances

-/

/-- Infimum of walk costs of prescribed parity with an extra fallback cost. -/
def cost (E : V → V → ℝ → Prop) (r : V) (t : ℝ) (i : V) (p : Bool) : ℝ :=
  sInf (insert t {s | Walk E r i p s})

private lemma le_cost {x : ℝ} (hx : x ≤ t) (hw : ∀ s, Walk E r i p s → x ≤ s) :
    x ≤ cost E r t i p := by
  apply le_csInf ⟨t, Set.mem_insert _ _⟩
  rintro s (rfl | h)
  · exact hx
  · exact hw s h

private lemma lower (ht : 0 ≤ t) : BddBelow (insert t {s | Walk E r i p s}) := by
  refine ⟨0, ?_⟩
  rintro s (rfl | h)
  · exact ht
  · exact Walk.nonneg h

private lemma cap (ht : 0 ≤ t) : cost E r t i p ≤ t :=
  csInf_le (lower ht) (Set.mem_insert _ _)

private lemma cost_walk (ht : 0 ≤ t) (h : Walk E r i p s) : cost E r t i p ≤ s :=
  csInf_le (lower ht) (Set.mem_insert_of_mem _ h)

private lemma pos (ht : 0 ≤ t) : 0 ≤ cost E r t i p :=
  le_cost ht fun _ h => h.nonneg

private lemma origin (ht : 0 ≤ t) : cost E r t r false = 0 :=
  le_antisymm (cost_walk ht .start) (pos ht)

private lemma cross (ht : 0 ≤ t) (h : Link E i j c) (b : Bool) :
    cost E r t j (!b) ≤ cost E r t i b + c := by
  apply sub_le_iff_le_add.mp
  exact le_cost ((sub_le_self _ h.1).trans (cap ht)) fun _ hw =>
    sub_le_iff_le_add.mpr (cost_walk ht (hw.step h))

/-!

## C. Phase stability

-/

/-- Allowed phase error field with zero reference offset. -/
def PhaseOK (E : V → V → ℝ → Prop) (r : V) (x : V → Angle) : Prop :=
  x r = 0 ∧ ∀ i j c, Link E i j c → ‖x i - x j‖ ≤ c

private lemma angle_norm (x : ℝ) (hx : |x| ≤ π) : ‖(x : Angle)‖ = |x| := by
  apply (AddCircle.norm_coe_eq_abs_iff (2 * π) (by positivity)).mpr
  rw [abs_of_pos (by positivity : 0 < 2 * π)]
  linarith

private def short (E : V → V → ℝ → Prop) (r : V) (t : ℝ) (i : V) : ℝ :=
  min (cost E r t i false) (cost E r t i true)

private lemma short_step (ht : 0 ≤ t) (h : Link E i j c) :
    short E r t j ≤ short E r t i + c := by
  rw [short, short, ← min_add_add_right]
  exact le_min ((min_le_right _ _).trans (cross ht h false))
    ((min_le_left _ _).trans (cross ht h true))

/-- A phase error is attainable exactly up to a half turn and every path budget. -/
lemma phase_iff (ht : 0 ≤ t) :
    (∃ x, PhaseOK E r x ∧ ‖x i‖ = t) ↔
      t ≤ π ∧ ∀ b s, Walk E r i b s → t ≤ s := by
  constructor
  · rintro ⟨x, ⟨hr, hx⟩, rfl⟩
    constructor
    · have h := AddCircle.norm_le_half_period (2 * π) (x := x i) (by positivity)
      rw [abs_of_pos (by positivity : 0 < 2 * π)] at h
      exact h.trans (by linarith)
    · intro b s hw
      clear ht
      induction hw with
      | start => simp [hr]
      | @step u v b s c _ he ih =>
        have h := norm_add_le (x u) (x v - x u)
        rw [add_sub_cancel] at h
        exact h.trans (add_le_add ih (hx v u c he.rev))
  · rintro ⟨hp, hw⟩
    have bounds (v : V) : 0 ≤ short E r t v ∧ short E r t v ≤ t :=
      ⟨le_min (pos ht) (pos ht), (min_le_left _ _).trans (cap ht)⟩
    have hi : short E r t i = t :=
      le_antisymm (bounds i).2 (le_min (le_cost le_rfl (hw false)) (le_cost le_rfl (hw true)))
    have hr : short E r t r = 0 := le_antisymm
      ((min_le_left _ _).trans (origin ht).le) (bounds r).1
    refine ⟨fun v => ↑(short E r t v), ⟨by simp [hr], ?_⟩, ?_⟩
    · intro u v c he
      rw [← Angle.coe_sub, angle_norm]
      · exact abs_le.mpr (by constructor <;>
          linarith [short_step (r := r) ht he, short_step (r := r) ht he.rev])
      · exact abs_le.mpr (by constructor <;> linarith [(bounds u).1, (bounds u).2,
          (bounds v).1, (bounds v).2])
    · dsimp only
      rw [hi, angle_norm t (by rwa [abs_of_nonneg ht]), abs_of_nonneg ht]

/-!

## D. Log amplitude stability

-/

/-- Allowed log gain error field for baseline sums. -/
def AmplitudeOK (E : V → V → ℝ → Prop) (x : V → ℝ) : Prop :=
  ∀ i j c, Link E i j c → |x i + x j| ≤ c

private lemma transport {x : V → ℝ} (hx : AmplitudeOK E x) (hw : Walk E r i p s) :
    |x r - (if p then -x i else x i)| ≤ s := by
  induction hw with
  | start => simp
  | @step u v b s c _ he ih =>
    have ha := abs_le.mp (hx u v c he)
    have hb := abs_le.mp ih
    cases b <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hb ⊢
    all_goals exact abs_le.mpr (by constructor <;> linarith [ha.1, ha.2, hb.1, hb.2])

/-- The sharp log gain radius is half the least odd return cost. The witness uses
the difference of capped odd and even distances to the station of interest. -/
lemma amplitude_iff (ht : 0 ≤ t) :
    (∃ x, AmplitudeOK E x ∧ |x r| = t) ↔ ∀ s, Walk E r r true s → 2 * t ≤ s := by
  constructor
  · rintro ⟨x, hx, rfl⟩ s hw
    have h := transport hx hw
    simpa [sub_neg_eq_add, ← two_mul, abs_mul] using h
  · intro hw
    have ht' : 0 ≤ 2 * t := by positivity
    have ho : cost E r (2 * t) r true = 2 * t :=
      le_antisymm (cap ht') (le_cost le_rfl hw)
    refine ⟨fun i => (cost E r (2 * t) i true - cost E r (2 * t) i false) / 2, ?_, ?_⟩
    · intro u v c he
      have h (i j : V) (e : Link E i j c) :
          cost E r (2 * t) j true ≤ cost E r (2 * t) i false + c ∧
          cost E r (2 * t) j false ≤ cost E r (2 * t) i true + c :=
        ⟨cross ht' e false, cross ht' e true⟩
      exact abs_le.mpr (by constructor <;>
        linarith [(h u v he).1, (h u v he).2, (h v u he.rev).1, (h v u he.rev).2])
    · dsimp only
      rw [ho, origin ht', sub_zero, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
        abs_of_nonneg ht]

/-!

## E. Common noisy observations

-/

/-- Two phase predictions can share a reading at half the discrepancy budget. The
midpoint uses the principal representative of the difference to handle wraparound. -/
lemma common_phase (x y : Angle) (c : ℝ) :
    (∃ m : Angle, ‖x - m‖ ≤ c / 2 ∧ ‖y - m‖ ≤ c / 2) ↔ ‖x - y‖ ≤ c := by
  constructor
  · rintro ⟨m, hx, hy⟩
    have h := norm_sub_le (x - m) (y - m)
    rw [sub_sub_sub_cancel_right] at h
    linarith
  · intro h
    let d := (x - y).toReal / 2
    have ha := Angle.abs_toReal_le_pi (x - y)
    have hd : |d| = |(x - y).toReal| / 2 := by simp [d, abs_div]
    have hn := angle_norm (x - y).toReal ha
    rw [Angle.coe_toReal] at hn
    have hh : ‖(d : Angle)‖ ≤ c / 2 := by
      rw [angle_norm d (by rw [hd]; linarith [Real.pi_pos]), hd]
      linarith
    have he : (d : Angle) + ↑d = x - y := by
      rw [← Angle.coe_add, show d + d = (x - y).toReal by unfold d; ring, Angle.coe_toReal]
    refine ⟨y + ↑d, ?_, ?_⟩
    · rw [← sub_sub, ← he, add_sub_cancel_right]
      exact hh
    · simpa using hh

/-- Two log predictions can share a reading precisely up to twice its tolerance. -/
lemma common_log (x y c : ℝ) :
    (∃ m : ℝ, |x - m| ≤ c / 2 ∧ |y - m| ≤ c / 2) ↔ |x - y| ≤ c := by
  simp only [abs_le]
  constructor
  · rintro ⟨m, ⟨h₁, h₂⟩, h₃, h₄⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    refine ⟨(x + y) / 2, ?_⟩
    constructor <;> constructor <;> linarith

end Optics.Interferometry.Stability

end
