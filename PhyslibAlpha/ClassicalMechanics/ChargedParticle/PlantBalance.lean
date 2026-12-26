/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.CollectorOutput
public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.MirrorConverter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Plant balance for multistage direct conversion

A bypass calculation and a limiting calculation determine every attainable net output.

## i. Overview

The plant installs k collectors, any of which may sit idle. The stage load is charged
on all installed collectors. Electrical supply comes from direct conversion, a separate
generator and thermal recovery of the remaining longitudinal power. The latter model
assumes that the plant can route all rejected and residual energy to its heat cycle.
The other generator must exclude that same energy. Fixed demand includes all other
auxiliaries, including any external heating charged to this system boundary.

A watt of direct recovery displaces some thermal generation and incurs proportional
recirculation. Either effect can change the preferred operating point. A strict
collector can reach zero output and every positive output below its capacity.
This makes the bypass endpoint attainable. The other endpoint can be approached
but can only be attained if it coincides with the bypass endpoint.

## ii. Key results

- `net_eq_iff` characterizes every exact plant output, including break-even at zero.
- `positive_export_iff` tests for strictly positive export.
- `no_deficit_iff` treats a limiting balance of zero separately from actual break-even.
- `mirror_export_iff` applies the test to the spectrum transmitted through a mirror.

## iii. Table of contents

- A. System boundary
- B. Exact plant output
- C. Export and break-even
- D. Magnetic mirror supply

## iv. References

* W. L. Barr and R. W. Moir, Test Results on Plasma Direct Converters. [ref: barr_moir_1983]
  The thermal and auxiliary loads here are model inputs independent of their experiment.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

open Finset

/-!

## A. System boundary

-/

/-- Constant parameters of the plant. Physically the fractions lie between zero
and one. The affine balance identities also hold without sign restrictions. -/
structure Plant where
  /-- Electrical generation outside the collector and its heat cycle. -/
  other : ℝ
  /-- Fixed electrical demand outside the stage and recirculation terms. -/
  fixedLoad : ℝ
  /-- Operating demand per installed collector. -/
  stageLoad : ℝ
  /-- Fraction of unrecovered longitudinal power returned as electricity. -/
  heat : ℝ
  /-- Fraction of direct electrical output used internally. -/
  recirculation : ℝ

variable {ι : Type*} [Fintype ι] (A : Plant) (U I : ι → ℝ) (k : ℕ)

/-- Net electrical export for direct power P. The heat term excludes P. -/
def plantNet (P : ℝ) : ℝ :=
  A.other + P + A.heat * ((∑ i, U i * I i) - P) -
    (A.fixedLoad + k * A.stageLoad + A.recirculation * P)

/-- Net change per additional watt recovered directly. -/
def margin : ℝ := 1 - A.heat - A.recirculation

lemma net_affine (P : ℝ) :
    plantNet A U I k P = plantNet A U I k 0 + P * margin A := by
  unfold plantNet margin
  ring

/-- Another installed stage improves the limiting balance precisely when its
marginal net recovery pays for its own operating load. -/
lemma stage_worthwhile_iff :
    plantNet A U I k (capacity U I k) < plantNet A U I (k + 1) (capacity U I (k + 1)) ↔
      A.stageLoad < (capacity U I (k + 1) - capacity U I k) * margin A := by
  unfold plantNet margin
  rw [Nat.cast_add, Nat.cast_one]
  constructor <;> intro h <;> linarith

/-!

## B. Exact plant output

-/

/-- Every point strictly between the two endpoint balances is attainable, in either
order. The bypass balance itself is always attainable. -/
lemma net_eq_iff (hI : ∀ i, 0 ≤ I i) (N : ℝ) :
    (∃ s : Finset ℝ, s.card ≤ k ∧ plantNet A U I k (strictPower U I s) = N) ↔
      N = plantNet A U I k 0 ∨
      (plantNet A U I k 0 < N ∧ N < plantNet A U I k (capacity U I k)) ∨
      (plantNet A U I k (capacity U I k) < N ∧ N < plantNet A U I k 0) := by
  let B := plantNet A U I k 0
  let C := capacity U I k
  have hc : plantNet A U I k C = B + C * margin A := net_affine A U I k C
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases (strictPower_nonneg s U I hI).eq_or_lt with h | h
    · exact Or.inl (congrArg (plantNet A U I k) h.symm)
    have hu := strictPower_lt_capacity s U I hI hs h
    rw [net_affine A U I k (strictPower U I s), hc]
    rcases lt_trichotomy (margin A) 0 with hm | hm | hm
    · exact Or.inr (Or.inr ⟨add_lt_add_right (mul_lt_mul_of_neg_right hu hm) _,
        add_lt_of_neg_right _ (mul_neg_of_pos_of_neg h hm)⟩)
    · simp [hm]
    · exact Or.inr (Or.inl ⟨lt_add_of_pos_right _ (mul_pos h hm),
        add_lt_add_right (mul_lt_mul_of_pos_right hu hm) _⟩)
  have realize (hp : 0 < (N - B) / margin A) (hl : (N - B) / margin A < C)
      (hm : margin A ≠ 0) :
      ∃ s : Finset ℝ, s.card ≤ k ∧ plantNet A U I k (strictPower U I s) = N := by
    obtain ⟨s, hs, he⟩ := (strictPower_eq_iff U I hI k _).mpr (Or.inr ⟨hp, hl⟩)
    refine ⟨s, hs, ?_⟩
    rw [he, net_affine, div_mul_cancel₀ _ hm, add_sub_cancel]
  have hn := capacity_nonneg U I k hI
  rintro (he | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
  · exact ⟨∅, by simp, by simp [strictPower, bias, he]⟩
  · have hm : 0 < margin A :=
      pos_of_mul_pos_right (show 0 < C * margin A by linarith) hn
    exact realize (div_pos (sub_pos.mpr h₁) hm) ((div_lt_iff₀ hm).mpr (by linarith)) hm.ne'
  · have hm : margin A < 0 := by
      by_contra! h
      linarith [mul_nonneg hn h]
    exact realize (div_pos_of_neg_of_neg (sub_neg.mpr h₂) hm)
      ((div_lt_iff_of_neg hm).mpr (by linarith)) hm.ne

/-!

## C. Export and break-even

-/

/-- Either endpoint being strictly positive is necessary and sufficient for export. -/
lemma positive_export_iff (hI : ∀ i, 0 ≤ I i) :
    (∃ s : Finset ℝ, s.card ≤ k ∧ 0 < plantNet A U I k (strictPower U I s)) ↔
    0 < plantNet A U I k 0 ∨ 0 < plantNet A U I k (capacity U I k) := by
  constructor
  · rintro ⟨s, hs, hp⟩
    rcases (net_eq_iff A U I k hI _).mp ⟨s, hs, rfl⟩ with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl (hp.trans_eq h)
    · exact Or.inr (hp.trans h)
    · exact Or.inl (hp.trans h)
  intro h
  by_cases hb : 0 < plantNet A U I k 0
  · exact ⟨∅, by simp, by simpa [strictPower, bias] using hb⟩
  obtain ⟨N, hn, ht⟩ := exists_between (h.resolve_left hb)
  obtain ⟨s, hs, he⟩ := (net_eq_iff A U I k hI N).mpr
    (Or.inr (Or.inl ⟨(not_lt.mp hb).trans_lt hn, ht⟩))
  exact ⟨s, hs, hn.trans_eq he.symm⟩

/-- A limiting balance of exactly zero does not rescue a negative bypass balance. -/
lemma no_deficit_iff (hI : ∀ i, 0 ≤ I i) :
    (∃ s : Finset ℝ, s.card ≤ k ∧ 0 ≤ plantNet A U I k (strictPower U I s)) ↔
    0 ≤ plantNet A U I k 0 ∨ 0 < plantNet A U I k (capacity U I k) := by
  constructor
  · rintro ⟨s, hs, hp⟩
    rcases (net_eq_iff A U I k hI _).mp ⟨s, hs, rfl⟩ with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl (hp.trans_eq h)
    · exact Or.inr (hp.trans_lt h)
    · exact Or.inl (hp.trans h.le)
  rintro (h | h)
  · exact ⟨∅, by simp, by simpa [strictPower, bias] using h⟩
  obtain ⟨s, hs, hp⟩ := (positive_export_iff A U I k hI).mpr (Or.inr h)
  exact ⟨s, hs, hp.le⟩

/-!

## D. Magnetic mirror supply

-/

open Set ChargedParticle

/-- For a continuous mirror profile the peak controls the incident currents.
The exit field determines the stopping voltages used in both endpoint tests. -/
lemma mirror_export_iff (S : ChargedParticle) (T μ : ι → ℝ) {B : ℝ → ℝ} {a b p : ℝ}
    (hB : ContinuousOn B (Icc a b)) (hμ : ∀ i, 0 ≤ μ i) (hT : ∀ i, μ i * B a < T i)
    (hp : p ∈ Icc a b) (hmax : IsMaxOn B (Icc a b) p) (hI : ∀ i, 0 ≤ I i) :
    let W := S.exitVoltage T μ (B b)
    let J := S.mirrorCurrent T μ I B a b
    let Jp := peakCurrent T μ I (B p)
    (∃ s : Finset ℝ, s.card ≤ k ∧ 0 < plantNet A W J k (strictPower W J s)) ↔
      0 < plantNet A W Jp k 0 ∨ 0 < plantNet A W Jp k (capacity W Jp k) := by
  dsimp only
  rw [S.mirrorCurrent_eq T μ I hB hμ hT hp hmax]
  apply positive_export_iff
  intro i
  unfold peakCurrent
  split <;> simp [hI]

end ClassicalMechanics.DirectConverter
