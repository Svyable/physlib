/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Optics.Interferometry
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!

# Independent interferometric closures

One triangle per nonreference edge and one fewer quadrangle give independent coordinates.

## i. Overview

Order the nonreference stations and choose a root edge from the least station.
Compare each other edge at the least station with the root. Compare every remaining
edge with the edge joining its smaller endpoint to the least station. These comparisons
are quadrangles since the edges in each comparison share a vertex.

Every coordinate tuple occurs in the polar data model. The lower bounds apply to
additive phase readouts and real-linear log amplitude readouts separately. They
do not assume that a sky brightness distribution realizes every data table.

## ii. Key results

- `Optics.Interferometry.Basis.complete_iff` identifies equality of all closures.
- `Optics.Interferometry.Basis.independent` realizes arbitrary simultaneous values.
- `Optics.Interferometry.Basis.phase_minimal` bounds the number of phase coordinates.
- `Optics.Interferometry.Basis.amplitude_minimal` bounds the number of log coordinates.

## iii. Table of contents

- A. Selecting the closures
- B. Completeness
- C. Independent realization
- D. Size and minimality

## iv. References

- Blackburn et al., Closure Statistics in Interferometric Data, ApJ 894, 31 (2020).
  https://doi.org/10.3847/1538-4357/ab8469

-/

@[expose] public section

noncomputable section

namespace Optics.Interferometry.Basis

/-!

## A. Selecting the closures

-/

variable {ι : Type*} [LinearOrder ι]

/-- An unoriented nonreference baseline, represented in increasing order. -/
abbrev Edge (ι : Type*) [LinearOrder ι] := {e : ι × ι // e.1 < e.2}

/-- An edge from the least station fixes the common residual offset. -/
structure Root (ι : Type*) [LinearOrder ι] where
  /-- Distinguished edge. -/
  edge : Edge ι
  /-- Its first endpoint is least. -/
  least : ∀ i, edge.val.1 ≤ i

variable (R : Root ι)

/-- Each edge except the root contributes one amplitude comparison. -/
abbrev Other (R : Root ι) := {e : Edge ι // e ≠ R.edge}

/-- The reference triangle for an increasing edge. -/
def phases (X : Data ι) (e : Edge ι) : Real.Angle := triangle X e.val.1 e.val.2

/-- Parent in the tree of residual comparisons. The root is its own parent. -/
def parent (e : Edge ι) : Edge ι :=
  if h : R.edge.val.1 = e.val.1 then R.edge
  else ⟨(R.edge.val.1, e.val.1), lt_of_le_of_ne (R.least _) h⟩

/-- Residual at one edge. -/
def value (X : Data ι) (e : Edge ι) : ℝ := residual X e.val.1 e.val.2

/-- One comparison per nonroot edge. -/
def amplitudes (X : Data ι) (e : Other R) : ℝ :=
  value X e.val - value X (parent R e.val)

/-- The selected comparisons are actual quadrangles with distinct nonreference vertices. -/
lemma is_quadrangle (X : Data ι) (e : Other R) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ amplitudes R X e = quadrangle X i j k := by
  obtain ⟨⟨⟨i, j⟩, hij⟩, he⟩ := e
  change i < j at hij
  by_cases h : R.edge.val.1 = i
  · subst i
    refine ⟨_, j, R.edge.val.2, hij.ne, R.edge.property.ne, ?_, ?_⟩
    · exact fun hj => he (Subtype.ext (Prod.ext rfl hj))
    · simp [amplitudes, parent, value, quadrangle]
  · have hi := lt_of_le_of_ne (R.least _) h
    refine ⟨i, j, R.edge.val.1, hij.ne, hi.ne', (hi.trans hij).ne', ?_⟩
    simp [amplitudes, parent, value, quadrangle, h, residual, X.symm i R.edge.val.1]
    ring

/-!

## B. Completeness

-/

private lemma parent_parent (e : Edge ι) : parent R (parent R e) = R.edge := by
  unfold parent
  split <;> simp

private lemma equal_shift {X Y : Data ι} (ha : amplitudes R X = amplitudes R Y)
    (e : Edge ι) : value X e - value Y e = value X R.edge - value Y R.edge := by
  have step (u : Edge ι) : value X u - value Y u =
      value X (parent R u) - value Y (parent R u) := by
    by_cases h : u = R.edge
    · subst u
      simp [parent]
    have he := congrFun ha ⟨u, h⟩
    change value X u - value X (parent R u) = value Y u - value Y (parent R u) at he
    linarith
  exact (step e).trans (by rw [step (parent R e), parent_parent])

/-- Comparing the chosen coordinates suffices for every reference triangle and quadrangle. -/
lemma complete_iff (X Y : Data ι) :
    phases X = phases Y ∧ amplitudes R X = amplitudes R Y ↔ SameClosures X Y := by
  constructor
  · rintro ⟨hp, ha⟩
    have shift (i j : ι) (hij : i ≠ j) :
        residual X i j - residual Y i j = value X R.edge - value Y R.edge := by
      rcases lt_or_gt_of_ne hij with h | h
      · exact equal_shift R ha ⟨(i, j), h⟩
      have hs := equal_shift R ha ⟨(j, i), h⟩
      change residual X j i - residual Y j i = _ at hs
      unfold residual at hs ⊢
      rw [X.symm i j, Y.symm i j]
      linarith
    constructor
    · intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact congrFun hp ⟨(i, j), h⟩
      have ht : triangle X j i = triangle Y j i := congrFun hp ⟨(j, i), h⟩
      have rev (Z : Data ι) : triangle Z i j = -triangle Z j i := by
        unfold triangle
        rw [Z.reverse i j hij]
        abel
      rw [rev X, rev Y, ht]
    · intro i j k hij hik _
      unfold quadrangle
      linarith [shift i j hij, shift i k hik]
  · intro h
    refine ⟨funext fun e => h.1 _ _ e.property.ne, funext fun e => ?_⟩
    have hs := h.shift_eq (parent R e.val).property.ne e.val.property.ne
    unfold amplitudes value
    linarith

/-- The selected coordinates alone determine whether a unique calibration exists. -/
lemma calibration_iff (X Y : Data ι) :
    phases X = phases Y ∧ amplitudes R X = amplitudes R Y ↔ ∃! g, Calibrates X Y g :=
  (complete_iff R X Y).trans (sameClosures_iff R.edge.property.ne)

/-!

## C. Independent realization

-/

/-- Extend an amplitude tuple by zero at the root. -/
def extend (a : Other R → ℝ) (e : Edge ι) : ℝ :=
  if h : e = R.edge then 0 else a ⟨e, h⟩

/-- Sum the comparisons on a path of length at most two. -/
def level (a : Other R → ℝ) (e : Edge ι) : ℝ :=
  extend R a e + extend R a (parent R e)

/-- A representative with zero reference phases, reference log amplitudes and root residual. -/
def realize (p : Edge ι → Real.Angle) (a : Other R → ℝ) : Data ι where
  refPhase _ := 0
  refLog _ := 0
  phase i j := if h : i < j then p ⟨(i, j), h⟩ else
    if h : j < i then -p ⟨(j, i), h⟩ else 0
  logAmp i j := if h : i < j then level R a ⟨(i, j), h⟩ else
    if h : j < i then level R a ⟨(j, i), h⟩ else 0
  symm i j := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · subst j; rfl
    · simp [h, h.not_gt]
  reverse i j hij := by
    rcases lt_or_gt_of_ne hij with h | h <;> simp [h, h.not_gt]

/-- A right inverse proves simultaneous freedom of all the coordinates. -/
lemma independent (p : Edge ι → Real.Angle) (a : Other R → ℝ) :
    phases (realize R p a) = p ∧ amplitudes R (realize R p a) = a := by
  have hv (e : Edge ι) : value (realize R p a) e = level R a e := by
    simp [value, residual, realize, e.property]
  constructor
  · funext e
    simp [phases, triangle, realize, e.property]
  · funext e
    unfold amplitudes
    rw [hv, hv]
    unfold level
    rw [parent_parent]
    have he : extend R a e.val = a e := by simp [extend, e.property]
    rw [he, show extend R a R.edge = 0 by simp [extend]]
    ring

/-!

## D. Size and minimality

-/

variable [Fintype ι]

/-- Among ordered pairs there are the diagonal and two copies of the increasing edges. -/
lemma phase_count (ι : Type*) [LinearOrder ι] [Fintype ι] :
    2 * Fintype.card (Edge ι) = Fintype.card ι * (Fintype.card ι - 1) := by
  let f : ι ⊕ (Edge ι ⊕ Edge ι) → ι × ι :=
    Sum.elim (fun i => (i, i)) (Sum.elim Subtype.val (fun e => e.val.swap))
  have hi : Function.Injective f := by
    rintro (i | e | e) (j | d | d) h
    · exact congrArg Sum.inl (congrArg Prod.fst h)
    · exact False.elim (d.property.ne (by
        change (i, i) = d.val at h
        rw [← h]))
    · exact False.elim (d.property.ne (by
        change (i, i) = d.val.swap at h
        have he := congrArg Prod.swap h
        simp only [Prod.swap_swap, Prod.swap_prod_mk] at he
        rw [← he]))
    · exact False.elim (e.property.ne (by
        change e.val = (j, j) at h
        rw [h]))
    · exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext h))
    · change e.val = d.val.swap at h
      have he := e.property
      rw [h] at he
      exact False.elim (d.property.not_gt he)
    · exact False.elim (e.property.ne (by
        change e.val.swap = (j, j) at h
        have he := congrArg Prod.swap h
        simp only [Prod.swap_swap, Prod.swap_prod_mk] at he
        rw [he]))
    · change e.val.swap = d.val at h
      have hd := d.property
      rw [← h] at hd
      exact False.elim (e.property.not_gt hd)
    · exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext (Prod.swap_injective h)))
  have hs : Function.Surjective f := by
    rintro ⟨i, j⟩
    rcases lt_trichotomy i j with h | h | h
    · exact ⟨.inr (.inl ⟨(i, j), h⟩), rfl⟩
    · subst j; exact ⟨.inl i, rfl⟩
    · exact ⟨.inr (.inr ⟨(j, i), h⟩), rfl⟩
  have he := Fintype.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod] at he
  rw [Nat.mul_sub, Nat.mul_one, ← he]
  omega

/-- Removing exactly one root edge gives the amplitude count. -/
lemma amplitude_count : Fintype.card (Other R) + 1 = Fintype.card (Edge ι) := by
  simpa [Other] using Fintype.card_congr (Equiv.optionSubtypeNe R.edge)

variable {J : Type*} [Fintype J]

/-- An injective additive readout cannot compress the phase tuple. Restricting to half
turns makes both the test alphabet and the output alphabet binary. -/
lemma angle_minimal {K : Type*} [Fintype K] (L : (K → Real.Angle) →+ (J → Real.Angle))
    (h : Function.Injective L) : Fintype.card K ≤ Fintype.card J := by
  classical
  let encode (b : K → Bool) (e : K) : Real.Angle :=
    if b e then (Real.pi : Real.Angle) else 0
  let read (b : K → Bool) (j : J) : Bool := decide (L (encode b) j = 0)
  have hr (b : K → Bool) (j : J) :
      L (encode b) j = if read b j then 0 else (Real.pi : Real.Angle) := by
    have hn : (2 : ℕ) • encode b = 0 := by
      funext e
      simp only [Pi.smul_apply, encode, Pi.zero_apply]
      split <;> simp [Real.Angle.two_nsmul_coe_pi]
    have he : (2 : ℕ) • L (encode b) j = 0 := by
      simpa only [map_nsmul, map_zero, Pi.smul_apply, Pi.zero_apply] using
        congrFun (congrArg L hn) j
    rcases Real.Angle.two_nsmul_eq_zero_iff.mp he with hz | hz <;>
      simp [read, hz, Real.Angle.pi_ne_zero]
  have hi : Function.Injective read := by
    intro b c he
    have heq := h (show L (encode b) = L (encode c) from funext fun j => by
      rw [hr b j, hr c j, he])
    funext e
    have hval := congrFun heq e
    cases hb : b e <;> cases hc : c e <;>
      simp [encode, hb, hc, Real.Angle.pi_ne_zero, Ne.symm Real.Angle.pi_ne_zero] at hval ⊢
  have hh := Fintype.card_le_of_injective read hi
  simp only [Fintype.card_fun, Fintype.card_bool] at hh
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh

/-- Specialization to the complete array. -/
lemma phase_minimal (L : (Edge ι → Real.Angle) →+ (J → Real.Angle))
    (h : Function.Injective L) : Fintype.card (Edge ι) ≤ Fintype.card J :=
  angle_minimal L h

/-- An injective real-linear readout needs at least one output per log coordinate. -/
lemma amplitude_minimal (L : (Other R → ℝ) →ₗ[ℝ] (J → ℝ)) (h : Function.Injective L) :
    Fintype.card (Other R) ≤ Fintype.card J := by
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective h

end Optics.Interferometry.Basis

end
