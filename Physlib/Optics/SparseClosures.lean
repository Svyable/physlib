/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Optics.ClosureBasis
import Mathlib.Tactic.Abel

/-!

# Closure bases on sparse interferometric arrays

Fitting a maximal freely assignable set of baselines gives independent closure coordinates.

## i. Overview

Index exactly the measured baselines by a finite type. Each has two endpoints and a
chosen orientation. Repeated measurements and disconnected arrays are permitted.
Use separate pivot sets for phase differences and log amplitude sums. The fitted
baseline response is unique even when the station gains are ambiguous.

Subtracting this response leaves one free coordinate on each nonpivot baseline.
These are generalized closures. Sparse arrays need not contain triangles or quadrangles.
The minimality statements concern additive phase and real-linear log amplitude readouts.

## ii. Key results

- `Optics.Interferometry.Sparse.phase_basis` gives pivots for circular phases.
- `Optics.Interferometry.Sparse.amplitude_basis` gives pivots for log amplitudes.
- `Optics.Interferometry.Sparse.Pivots.complete` detects exact gain equivalence.
- `Optics.Interferometry.Sparse.Pivots.independent` realizes every tuple.

## iii. Table of contents

- A. Pivot selection
- B. Closure coordinates
- C. Station responses
- D. Minimality

## iv. References

- Blackburn et al., Closure Statistics in Interferometric Data, ApJ 894, 31 (2020).
  https://doi.org/10.3847/1538-4357/ab8469

-/

@[expose] public section

noncomputable section

namespace Optics.Interferometry.Sparse

/-!

## A. Pivot selection

-/

variable {V E A : Type*} [AddCommGroup A]
variable {F : (V → A) →+ (E → A)} {S : Set E}

/-- Any readings on the selected edges can be produced by station offsets. -/
def FreeOn (F : (V → A) →+ (E → A)) (S : Set E) : Prop :=
  ∀ x : E → A, ∃ g, ∀ e ∈ S, F g e = x e

/-- Pivot responses are freely assignable and determine the entire baseline response. -/
structure Pivots (F : (V → A) →+ (E → A)) (S : Set E) : Prop where
  /-- Interpolation on pivot edges. -/
  free : FreeOn F S
  /-- No nonzero baseline response vanishes on every pivot edge. -/
  detects : ∀ g, (∀ e ∈ S, F g e = 0) → F g = 0

/-- If a remaining edge can change while the pivots stay fixed, any value can be
realized there. This property makes maximal interpolation sufficient. -/
def Adjustable (F : (V → A) →+ (E → A)) : Prop :=
  ∀ (g : V → A) (e : E), F g e ≠ 0 → ∀ t : A,
    ∃ h, F h e = t ∧ ∀ i, F g i = 0 → F h i = 0

/-- A maximal freely assignable set detects all observable station changes. -/
lemma exists_pivots [Finite E] (h : Adjustable F) : ∃ S, Pivots F S := by
  classical
  let T := {S : Set E | FreeOn F S}
  have he : (∅ : Set E) ∈ T := fun _ => ⟨0, by simp⟩
  obtain ⟨S, hs, hm⟩ := (Set.toFinite T).exists_maximal ⟨∅, he⟩
  refine ⟨S, hs, fun g hg => ?_⟩
  change FreeOn F S at hs
  funext e
  change F g e = 0
  by_contra hn
  have hf : insert e S ∈ T := by
    intro x
    obtain ⟨f, hfit⟩ := hs x
    obtain ⟨d, hd, hz⟩ := h g e hn (x e - F f e)
    refine ⟨f + d, ?_⟩
    rintro i (rfl | hi)
    · simp [hd]
    · simp [hfit i hi, hz i (hg i hi)]
  exact hn (hg e (hm hf (Set.subset_insert e S) (Set.mem_insert _ _)))

/-!

## B. Closure coordinates

-/

/-- Choose any station fit on the pivots. -/
def Pivots.fit (h : Pivots F S) (x : E → A) : V → A := (h.free x).choose

/-- Residuals after fitting the pivots. -/
def Pivots.closure (h : Pivots F S) (x : E → A) (e : ↥(Sᶜ : Set E)) : A :=
  x e.val - F (h.fit x) e.val

lemma Pivots.fit_on (h : Pivots F S) (x : E → A) (e : E) (he : e ∈ S) :
    F (h.fit x) e = x e := (h.free x).choose_spec e he

/-- The response of any fit agrees with the chosen response on all measured edges. -/
lemma Pivots.unique_response (h : Pivots F S) {x : E → A} {g : V → A}
    (hg : ∀ e ∈ S, F g e = x e) : F (h.fit x) = F g := by
  rw [← sub_eq_zero, ← map_sub]
  apply h.detects
  intro e he
  simp [hg e he, h.fit_on x e he]

/-- Equal residuals are equivalent to a station change, for any array topology. -/
lemma Pivots.complete (h : Pivots F S) (x y : E → A) :
    h.closure x = h.closure y ↔ ∃ g, x - y = F g := by
  constructor
  · intro he
    refine ⟨h.fit x - h.fit y, ?_⟩
    rw [map_sub]
    funext e
    by_cases hs : e ∈ S
    · simp [h.fit_on x e hs, h.fit_on y e hs]
    have hd := congrFun he ⟨e, hs⟩
    change x e - F (h.fit x) e = y e - F (h.fit y) e at hd
    simp only [Pi.sub_apply]
    rw [sub_eq_iff_eq_add.mp hd]
    abel
  · rintro ⟨g, hg⟩
    have hf : F (h.fit x) = F (g + h.fit y) := by
      apply h.unique_response
      intro e he
      simp [← hg, h.fit_on y e he]
    funext e
    unfold closure
    rw [hf, map_add, ← hg, Pi.add_apply, Pi.sub_apply]
    abel

open Classical in
/-- Extend a coordinate tuple by zero on the pivot baselines. -/
def fill (S : Set E) (z : ↥(Sᶜ : Set E) → A) (e : E) : A :=
  if he : e ∈ S then 0 else z ⟨e, he⟩

/-- Arbitrary closure coordinates occur simultaneously. -/
lemma Pivots.independent (h : Pivots F S) (z : ↥(Sᶜ : Set E) → A) :
    h.closure (fill S z) = z := by
  have hf : F (h.fit (fill S z)) = F 0 := by
    apply h.unique_response
    intro e he
    simp [fill, he]
  funext e
  have he : e.val ∉ S := e.property
  simp [closure, hf, fill, he]

/-- Baseline subtraction descends to coordinate subtraction. -/
lemma Pivots.sub (h : Pivots F S) (x y : E → A) :
    h.closure (x - y) = h.closure x - h.closure y := by
  have hf : F (h.fit (x - y)) = F (h.fit x - h.fit y) := by
    apply h.unique_response
    intro e he
    simp [h.fit_on x e he, h.fit_on y e he]
  funext e
  simp only [closure, hf, map_sub, Pi.sub_apply]
  abel

/-!

## C. Station responses

-/

variable (u v : E → V)

/-- Oriented station differences, valid also for circular phases. -/
def difference : (V → A) →+ (E → A) where
  toFun g e := g (u e) - g (v e)
  map_zero' := by funext; simp
  map_add' := by intros; funext; simp; abel

/-- The phase level set through one endpoint supplies a free cut rotation. -/
lemma difference_basis [Finite E] : ∃ S, Pivots (difference (A := A) u v) S := by
  classical
  apply exists_pivots
  intro g e h t
  change g (u e) - g (v e) ≠ 0 at h
  refine ⟨fun i => if g i = g (v e) then 0 else t, ?_, ?_⟩
  · simp [difference, sub_ne_zero.mp h]
  · intro i hi
    change g (u i) - g (v i) = 0 at hi
    simp [difference, sub_eq_zero.mp hi]

/-- Log gain sums on the measured baselines. -/
def total : (V → ℝ) →+ (E → ℝ) where
  toFun g e := g (u e) + g (v e)
  map_zero' := by funext; simp
  map_add' := by intros; funext; simp; abel

/-- Scaling an offset supplies every remaining independent log comparison. -/
lemma amplitude_basis [Finite E] : ∃ S, Pivots (total u v) S := by
  apply exists_pivots
  intro g e h t
  change g (u e) + g (v e) ≠ 0 at h
  refine ⟨fun i => (t / (g (u e) + g (v e))) * g i, ?_, ?_⟩
  · simp only [total, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← mul_add]
    exact div_mul_cancel₀ t h
  · intro i hi
    change g (u i) + g (v i) = 0 at hi
    simp [total, ← mul_add, hi]

/-- Real incidence pivots also work for phases modulo one turn. Lifting the target
gives interpolation. The indicator of a phase level set gives detection. -/
lemma phase_basis [Finite E] : ∃ S, Pivots (difference (A := ℝ) u v) S ∧
    Pivots (difference (A := Real.Angle) u v) S := by
  classical
  obtain ⟨T, h⟩ := difference_basis (A := ℝ) u v
  refine ⟨T, h, ?_, ?_⟩
  · intro x
    obtain ⟨g, hg⟩ := h.free (fun e => (x e).toReal)
    refine ⟨fun i => ↑(g i), fun e he => ?_⟩
    change (g (u e) : Real.Angle) - ↑(g (v e)) = x e
    rw [← Real.Angle.coe_sub, show g (u e) - g (v e) = (x e).toReal from hg e he,
      Real.Angle.coe_toReal]
  · intro g hg
    funext e
    let d : V → ℝ := fun i => if g i = g (v e) then 0 else 1
    have hd : difference u v d = 0 := by
      apply h.detects
      intro i hi
      have he : g (u i) = g (v i) := sub_eq_zero.mp (hg i hi)
      simp [difference, d, he]
    have he : d (u e) = d (v e) := sub_eq_zero.mp (congrFun hd e)
    by_cases hq : g (u e) = g (v e)
    · simp [difference, hq]
    · simp [d, hq] at he

/-- Ordinary real incidence map. -/
def oriented : (V → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun := difference u v
  map_add' := map_add _
  map_smul' := by intros; funext; simp [difference, mul_sub]

/-- Signless real incidence map. -/
def signless : (V → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun := total u v
  map_add' := map_add _
  map_smul' := by intros; funext; simp [total, mul_add]

/-!

## D. Minimality

-/

variable {J : Type*} [Fintype J]

/-- The number of free coordinates is the edge count minus the incidence rank.
Use the oriented map for phase and the signless map for amplitude. -/
lemma coordinate_count [Fintype E] [Fintype S] [Fintype ↥(Sᶜ : Set E)]
    (L : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (h : Pivots L.toAddMonoidHom S) :
    Fintype.card ↥(Sᶜ : Set E) = Fintype.card E - Module.finrank ℝ L.range := by
  classical
  let f : L.range →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x e => x.val e.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective f := by
    rintro ⟨x, g, rfl⟩ ⟨y, k, rfl⟩ he
    apply Subtype.ext
    change L g = L k
    rw [← sub_eq_zero, ← map_sub]
    apply h.detects
    intro e he'
    change L (g - k) e = 0
    rw [map_sub, Pi.sub_apply, sub_eq_zero]
    exact congrFun he ⟨e, he'⟩
  have hs : Function.Surjective f := by
    intro z
    let x : E → ℝ := fun e => if he : e ∈ S then z ⟨e, he⟩ else 0
    obtain ⟨g, hg⟩ := h.free x
    refine ⟨⟨L g, g, rfl⟩, ?_⟩
    funext e
    change L.toAddMonoidHom g e.val = z e
    rw [hg _ e.property]
    simp [x, e.property]
  rw [Fintype.card_compl_set, (LinearEquiv.ofBijective f ⟨hi, hs⟩).finrank_eq,
    Module.finrank_pi]

private lemma separates (h : Pivots F S) {B : Type*} (L : (E → A) → B)
    (hl : ∀ x y, L x = L y → ∃ g, x - y = F g) :
    Function.Injective (fun z => L (fill S z)) := by
  intro x y he
  have hh := (h.complete _ _).mpr (hl _ _ he)
  rwa [h.independent, h.independent] at hh

/-- Every additive phase measurement family distinguishing all calibration classes
requires at least as many outputs as the nonpivot set. -/
lemma phase_minimal [Fintype ↥(Sᶜ : Set E)]
    (h : Pivots (difference (A := Real.Angle) u v) S)
    (L : (E → Real.Angle) →+ (J → Real.Angle))
    (hl : ∀ x y, L x = L y → ∃ g, x - y = difference u v g) :
    Fintype.card ↥(Sᶜ : Set E) ≤ Fintype.card J := by
  let f : (↥(Sᶜ : Set E) → Real.Angle) →+ (J → Real.Angle) :=
    AddMonoidHom.mk' (fun z => L (fill S z)) (by
      intro x y
      rw [← map_add]
      congr 1
      funext e
      by_cases he : e ∈ S <;> simp [fill, he])
  exact Basis.angle_minimal f (separates h L hl)

/-- The analogous lower bound for real-linear log measurements. -/
lemma amplitude_minimal [Fintype ↥(Sᶜ : Set E)] (h : Pivots (total u v) S)
    (L : (E → ℝ) →ₗ[ℝ] (J → ℝ))
    (hl : ∀ x y, L x = L y → ∃ g, x - y = total u v g) :
    Fintype.card ↥(Sᶜ : Set E) ≤ Fintype.card J := by
  let f : (↥(Sᶜ : Set E) → ℝ) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fill S
      map_add' := by
        intro x y
        funext e
        by_cases he : e ∈ S <;> simp [fill, he]
      map_smul' := by
        intro a x
        funext e
        by_cases he : e ∈ S <;> simp [fill, he] }
  have hi : Function.Injective (L.comp f) := separates h L hl
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

/-- The log closure coordinates themselves respect real scaling. -/
lemma closure_smul (h : Pivots (total u v) S) (a : ℝ) (x : E → ℝ) :
    h.closure (a • x) = a • h.closure x := by
  have hf : total u v (h.fit (a • x)) = total u v (a • h.fit x) := by
    apply h.unique_response
    intro e he
    change signless u v (a • h.fit x) e = _
    rw [map_smul, Pi.smul_apply]
    exact congrArg (a • ·) (h.fit_on x e he)
  funext e
  simp only [Pivots.closure, hf, Pi.smul_apply, smul_sub]
  change _ - signless u v (a • h.fit x) e.val = _
  rw [map_smul]
  rfl

end Optics.Interferometry.Sparse

end
