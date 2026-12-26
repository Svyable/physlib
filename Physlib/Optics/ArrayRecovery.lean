/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Optics.Interferometry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!

# Station gain recovery with missing baselines

A connected, nonbipartite array is necessary and sufficient to identify normalized gains.

## i. Overview

An observed baseline measures a phase difference and a log gain sum. The mask may
delete arbitrary baselines, including those incident to the reference. One orientation
per baseline suffices. Connectivity and bipartiteness refer to the underlying undirected
graph and are expressed by cuts and two-colorings. We allow infinite station sets.

The question is uniqueness given a consistent measurement. A disconnected component
admits a free phase offset. A bipartite array admits opposite log offsets on the two
parts. Neither ambiguity requires changing any measured baseline.

## ii. Key results

- `Optics.Interferometry.Array.identifiable_iff` gives the exact mask criterion.
- `Optics.Interferometry.Array.unique_iff` applies it to any consistent observation.

## iii. Table of contents

- A. Observation masks
- B. Ambiguities
- C. Recovery
- D. Complete array specialization

## iv. References

- Blackburn et al., Closure Statistics in Interferometric Data, ApJ 894, 31 (2020).
  https://doi.org/10.3847/1538-4357/ab8469

-/

@[expose] public section

noncomputable section

namespace Optics.Interferometry.Array

variable {V : Type*} {E : V → V → Prop} {r : V}

/-!

## A. Observation masks

-/

/-- A cut containing the reference and crossed by no observation contains every station. -/
def Connected (E : V → V → Prop) (r : V) : Prop :=
  ∀ S : V → Prop, S r → (∀ i j, E i j → (S i ↔ S j)) → ∀ i, S i

/-- Every retained baseline crosses between two color classes. -/
def Bipartite (E : V → V → Prop) : Prop :=
  ∃ S : V → Prop, ∀ i j, E i j → (S i ↔ ¬ S j)

/-- A phase and a log amplitude at each station, including the reference. -/
abbrev Field (V : Type*) := V → Real.Angle × ℝ

/-- Phase and log amplitude changes induced on a baseline by station gains. -/
def response (g : Field V) (i j : V) : Real.Angle × ℝ :=
  ((g i).1 - (g j).1, (g i).2 + (g j).2)

/-- Agreement with the observations on the mask, in the reference phase convention. -/
def Fits (E : V → V → Prop) (r : V) (D : V → V → Real.Angle × ℝ) (g : Field V) : Prop :=
  (g r).1 = 0 ∧ ∀ i j, E i j → response g i j = D i j

/-- The zero observation has only the zero normalized solution. -/
def Identifiable (E : V → V → Prop) (r : V) : Prop :=
  ∀ g, Fits E r 0 g → g = 0

/-!

## B. Ambiguities

-/

/-- A free phase rotation on the far side of an unobserved cut violates uniqueness. -/
lemma Identifiable.connected (h : Identifiable E r) : Connected E r := by
  classical
  intro S hr hs i
  let g : Field V := fun j => (if S j then 0 else (Real.pi : Real.Angle), 0)
  have hg : Fits E r 0 g := by
    refine ⟨by simp [g, hr], fun j k hjk => ?_⟩
    simp [response, g, hs j k hjk]
  by_contra hi
  have he := congrArg Prod.fst (congrFun (h g hg) i)
  exact Real.Angle.pi_ne_zero (by simpa [g, hi] using he)

/-- The two color classes can trade any common log gain without affecting observations. -/
lemma bipartite_offset (h : Bipartite E) (r : V) (t : ℝ) :
    ∃ g, Fits E r 0 g ∧ (g r).2 = t := by
  classical
  obtain ⟨S, hs⟩ := h
  let c := if S r then t else -t
  refine ⟨fun j => (0, if S j then c else -c), ⟨rfl, ?_⟩, ?_⟩
  · intro i j hij
    by_cases hj : S j <;> simp [response, hs i j hij, hj]
  · by_cases hr : S r <;> simp [c, hr]

/-!

## C. Recovery

-/

/-- A connected array fixes phase. Any surviving nonzero log offset would be nonzero
everywhere and its sign would give a two-coloring. -/
lemma identifiable_iff : Identifiable E r ↔ Connected E r ∧ ¬ Bipartite E := by
  constructor
  · intro h
    refine ⟨h.connected, fun hb => ?_⟩
    obtain ⟨g, hg, ht⟩ := bipartite_offset hb r 1
    rw [h g hg] at ht
    exact zero_ne_one ht
  · rintro ⟨hc, hn⟩ g ⟨hr, he⟩
    have hp (i j) (h : E i j) : (g i).1 = (g j).1 :=
      sub_eq_zero.mp (congrArg Prod.fst (he i j h))
    have ha (i j) (h : E i j) : (g i).2 = -(g j).2 :=
      eq_neg_of_add_eq_zero_left (congrArg Prod.snd (he i j h))
    have phase := hc (fun i => (g i).1 = 0) hr (fun i j h => by rw [hp i j h])
    have zero : (g r).2 = 0 := by
      by_contra h
      have nz := hc (fun i => (g i).2 ≠ 0) h (fun i j hij => by rw [ha i j hij]; simp)
      apply hn
      refine ⟨fun i => 0 < (g i).2, fun i j hij => ?_⟩
      change 0 < (g i).2 ↔ ¬ 0 < (g j).2
      rw [ha i j hij]
      rcases lt_or_gt_of_ne (nz j) with hj | hj <;> constructor <;> intro ht <;> linarith
    have amp := hc (fun i => (g i).2 = 0) zero (fun i j h => by rw [ha i j h]; simp)
    exact funext fun i => Prod.ext (phase i) (amp i)

/-- Subtracting a known solution reduces reconstruction to the zero observation. -/
lemma fits_sub_iff {D : V → V → Real.Angle × ℝ} {g : Field V} (hg : Fits E r D g)
    (f : Field V) : Fits E r 0 (f - g) ↔ Fits E r D f := by
  have hd (i j : V) : response (f - g) i j = response f i j - response g i j := by
    ext <;> simp only [response, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub] <;> abel
  simp only [Fits, Pi.sub_apply, Prod.fst_sub, hg.1, sub_zero, hd, Pi.zero_apply,
    sub_eq_zero]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun j =>
    forall_congr' fun h => by rw [hg.2 i j h]

/-- For consistent data this criterion determines exactly which deletions lose uniqueness. -/
lemma unique_iff {D : V → V → Real.Angle × ℝ} {g : Field V} (hg : Fits E r D g) :
    (∃! f, Fits E r D f) ↔ Connected E r ∧ ¬ Bipartite E := by
  rw [← identifiable_iff]
  constructor
  · intro h f hf
    have he := h.unique ((fits_sub_iff hg (f + g)).mp (by simpa using hf)) hg
    exact add_right_cancel (he.trans (zero_add g).symm)
  · exact fun h => ⟨g, hg, fun f hf => sub_eq_zero.mp (h _ ((fits_sub_iff hg f).mpr hf))⟩

/-- Recovery is monotone under adding observations. -/
lemma Identifiable.mono {F : V → V → Prop} (h : Identifiable E r)
    (hEF : ∀ i j, E i j → F i j) : Identifiable F r :=
  fun g hg => h g ⟨hg.1, fun i j hij => hg.2 i j (hEF i j hij)⟩

/-- A deletion destroys recovery exactly when it covers a full cut or every within-class
baseline of some two-class partition. The initial mask may itself be incomplete. -/
lemma deletion_iff (D : V → V → Prop) :
    ¬ Identifiable (fun i j => E i j ∧ ¬ D i j) r ↔
      (∃ S : V → Prop, S r ∧ (∃ i, ¬ S i) ∧ ∀ i j, E i j → ¬ (S i ↔ S j) → D i j) ∨
      (∃ S : V → Prop, ∀ i j, E i j → (S i ↔ S j) → D i j) := by
  classical
  rw [identifiable_iff]
  unfold Connected Bipartite
  constructor
  · intro h
    by_cases hb : ∃ S : V → Prop, ∀ i j, E i j ∧ ¬ D i j → (S i ↔ ¬ S j)
    · obtain ⟨S, hs⟩ := hb
      exact Or.inr ⟨S, fun i j he hij => by
        by_contra hd
        have := hs i j ⟨he, hd⟩
        tauto⟩
    have hc : ¬ Connected (fun i j => E i j ∧ ¬ D i j) r := fun hc => h ⟨hc, hb⟩
    unfold Connected at hc
    push Not at hc
    obtain ⟨S, hr, hs, i, hi⟩ := hc
    exact Or.inl ⟨S, hr, ⟨i, hi⟩, fun j k he hjk =>
      Classical.byContradiction fun hd => hjk (hs j k ⟨he, hd⟩)⟩
  · rintro (⟨S, hr, ⟨i, hi⟩, hs⟩ | ⟨S, hs⟩) ⟨hc, hn⟩
    · exact hi (hc S hr (fun j k h => Classical.byContradiction fun h' =>
        h.2 (hs j k h.1 h')) i)
    · apply hn
      refine ⟨S, fun i j h => ?_⟩
      have : ¬ (S i ↔ S j) := fun hij => h.2 (hs i j h.1 hij)
      tauto

/-!

## D. Complete array specialization

-/

variable {ι : Type*}

/-- Adjoin the reference as the extra station with zero phase. -/
def stations (g : Gain ι) : Field (Option ι)
  | none => (0, g.refLog)
  | some i => (g.phase i, g.logAmp i)

/-- Changes in observed visibilities, with reversed orientation for reference-first edges. -/
def change (X Y : Data ι) : Option ι → Option ι → Real.Angle × ℝ
  | none, none => 0
  | some i, none => (Y.refPhase i - X.refPhase i, Y.refLog i - X.refLog i)
  | none, some i => (X.refPhase i - Y.refPhase i, Y.refLog i - X.refLog i)
  | some i, some j => (Y.phase i j - X.phase i j, Y.logAmp i j - X.logAmp i j)

/-- With no deletions the observation equations coincide with the polar calibration model. -/
lemma fits_complete_iff (X Y : Data ι) (g : Gain ι) :
    Fits (· ≠ ·) none (change X Y) (stations g) ↔ Calibrates X Y g := by
  constructor
  · rintro ⟨_, h⟩
    have hr (i : ι) := h (some i) none (by simp)
    have he (i j : ι) (hij : i ≠ j) := h (some i) (some j) (by simpa using hij)
    simp only [response, stations, change, Prod.mk.injEq, sub_zero] at hr he
    refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
    · rw [(hr i).1]; abel
    · linarith [(hr i).2]
    · rw [add_sub_assoc, (he i j hij).1]; abel
    · linarith [(he i j hij).2]
  · rintro ⟨hp, ha, hq, hb⟩
    refine ⟨rfl, ?_⟩
    rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · simp only [response, stations, change, hp, ha, Prod.mk.injEq]
      constructor <;> abel
    · simp only [response, stations, change, hp, ha, Prod.mk.injEq]
      constructor <;> abel
    · have hij : i ≠ j := by simpa using h
      simp only [response, stations, change, hq i j hij, hb i j hij, Prod.mk.injEq]
      constructor <;> abel

end Optics.Interferometry.Array

end
