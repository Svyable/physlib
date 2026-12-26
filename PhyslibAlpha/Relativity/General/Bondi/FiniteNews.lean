/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Bondi.PolynomialNews

/-!
# An obstruction to finite angular truncation

A radiating polynomial history must leave a higher angular moment in the mass aspect.

## i. Overview

Assume both polarizations are polynomials in the cosine of colatitude,
with one finite degree bound throughout the observation interval. Impose
the necessary pole condition that the polarizations vanish on the axis.
If the mass-aspect change is at most affine, the top coefficient identity
successively eliminates every positive degree. This applies to the exact
coefficientwise vacuum balance, without projecting away the products.
It places no such restriction on an approximate truncated evolution.

## ii. Key results

- `finite_news_rigidity` rules out any nonzero news under these conditions.
- `mass_degree_of_radiation` bounds the required degree from below.

## iii. Table of contents

- A. Eliminating the top mode
- B. Endpoint obstruction

## iv. References

* Direct consequence of the vacuum constraint in `Bondi.Memory`.
-/

@[expose] public section

namespace GeneralRelativity.Bondi

open Set

open Polynomial

/-!
## A. Eliminating the top mode
-/

variable {m p q : ℝ → ℝ[X]} {a b : ℝ} {n : ℕ}

private lemma drop_mode {P : ℝ[X]} (h : P.natDegree ≤ n + 1)
    (hz : P.coeff (n + 1) = 0) : P.natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rcases (Nat.succ_le_of_lt hk).eq_or_lt with he | he
  · exact he ▸ hz
  · exact coeff_eq_zero_of_natDegree_lt (h.trans_lt he)

private lemma pole_zero {P : ℝ[X]} (h : P.natDegree ≤ 0) (hp : P.eval 1 = 0) :
    P = 0 := by
  rw [eq_C_of_natDegree_le_zero h, eval_C] at hp
  rw [eq_C_of_natDegree_le_zero h, hp, map_zero]

/-- A nonzero degree-n coefficient at even one time forces an endpoint mass-aspect
coefficient of degree 2n with strictly negative sign. -/
lemma mass_degree_of_radiation (h : PolynomialBalance m p q) (hn : 0 < n) (hab : a < b)
    (hp : ∀ u ∈ Icc a b, (p u).natDegree ≤ n)
    (hq : ∀ u ∈ Icc a b, (q u).natDegree ≤ n)
    (hw : ∃ u ∈ Icc a b, (p u).coeff n ≠ 0 ∨ (q u).coeff n ≠ 0) :
    (m b - m a).coeff (n + n) < 0 ∧ n + n ≤ (m b - m a).natDegree := by
  have hne : (m b - m a).coeff (n + n) ≠ 0 := by
    intro hz
    obtain ⟨u, hu, he⟩ := hw
    obtain ⟨ha, hb⟩ := (top_news_zero_iff h hn hab hp hq).mp hz u hu
    exact he.elim (fun e => e ha) (fun e => e hb)
  constructor
  · have hnz : 0 ≤ radiation (fun u => (p u).coeff n) (fun u => (q u).coeff n) a b :=
      intervalIntegral.integral_nonneg hab.le (fun _ _ => by positivity)
    rw [← mass_double_degree h hn hab.le hp hq] at hnz
    apply lt_of_le_of_ne _ hne
    rw [coeff_sub]
    linarith
  · exact le_of_not_gt fun hl => hne (coeff_eq_zero_of_natDegree_lt hl)

/-!
## B. Endpoint obstruction
-/

/-- A polynomial news truncation with bounded angular degree cannot radiate between
cuts whose mass aspects differ by only a monopole and dipole. -/
lemma finite_news_rigidity (h : PolynomialBalance m p q) (hab : a < b)
    (hm : (m b - m a).natDegree ≤ 1)
    (hs : ∀ u ∈ Icc a b, (p u).eval 1 = 0 ∧ (q u).eval 1 = 0)
    (hp : ∀ u ∈ Icc a b, (p u).natDegree ≤ n)
    (hq : ∀ u ∈ Icc a b, (q u).natDegree ≤ n) :
    ∀ u ∈ Icc a b, p u = 0 ∧ q u = 0 := by
  induction n with
  | zero =>
    intro u hu
    exact ⟨pole_zero (hp u hu) (hs u hu).1, pole_zero (hq u hu) (hs u hu).2⟩
  | succ n ih =>
    have hz : (m b - m a).coeff (n + 1 + (n + 1)) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    have ht := (top_news_zero_iff h (Nat.succ_pos n) hab hp hq).mp hz
    exact ih (fun u hu => drop_mode (hp u hu) (ht u hu).1)
      (fun u hu => drop_mode (hq u hu) (ht u hu).2)

end GeneralRelativity.Bondi
