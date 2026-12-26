/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringZonotope

/-!
# Minimum cardinality for three binary qubit settings

An exact geometric test determines the least number of labels, including for dependent axes.

## i. Overview

Absorb the visibilities into the three observables. Test the positive blocks against
all linear functionals using the support of a zonotope with a prescribed number of
positive generators. Zero padding makes these tests monotone. The cube construction
bounds the search by eight. A failure at four is witnessed by a separating functional
for each normalized candidate list of four generators.

## ii. Key results

- `Steering.minimum_iff` characterizes the minimum by two adjacent geometric tests.
- `Steering.minimum_search` bounds the search for every compatible triple.
- `Steering.more_than_four_iff` separates failure at four from incompatibility.

## iii. Table of contents

- A. Padding and exact sizes
- B. Bounded search
- C. Obstruction at four

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {A B C : HermitianMat Qubit ℂ} {n m : ℕ}

/-! ## A. Padding and exact sizes -/

/-- A test on positive generators with no hidden response laws. -/
def FitsLabels (A B C : HermitianMat Qubit ℂ) (n : ℕ) : Prop :=
  ∃ G : Fin n → HermitianMat Qubit ℂ, GeneratorCover G A B C

/-- Cardinalities realized by finite ensembles allowing stochastic reports. -/
def labelSizes (A B C : HermitianMat Qubit ℂ) : Set ℕ :=
  {n | ∃ (I : Type) (_ : Fintype I), Fintype.card I = n ∧
    HiddenTriple I (noisy A 1) (noisy B 1) (noisy C 1)}

lemma fit_of_embedding {I : Type} [Fintype I] (G : I → HermitianMat Qubit ℂ)
    (hg : GeneratorCover G A B C) (e : I ↪ Fin n) : FitsLabels A B C n := by
  let H := Function.extend e G (fun _ => 0)
  have hz (i : Fin n) (hi : i ∉ Set.range e) : H i = 0 := Function.extend_apply' _ _ _ hi
  have he (i : I) : H (e i) = G i := e.injective.extend_apply _ _ i
  have liftCover (X : HermitianMat Qubit ℂ) (hx : Covered G X) : Covered H X := by
    intro f
    refine (hx f).trans_eq (Fintype.sum_of_injective e e.injective _ _ ?_ ?_)
    · intro i hi; simp [hz i hi]
    · intro i; rw [he]
  obtain ⟨hp, ht, ha, hb, hc⟩ := hg
  refine ⟨H, ?_, ?_, liftCover _ ha, liftCover _ hb, liftCover _ hc⟩
  · intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [he]; exact hp j
    · exact (hz i hi).ge
  · exact (Fintype.sum_of_injective e e.injective G H hz (fun i => (he i).symm)).symm.trans ht

lemma fitsLabels_mono (h : FitsLabels A B C m) (hm : m ≤ n) : FitsLabels A B C n := by
  obtain ⟨G, hg⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (Fin n) by simpa using hm)
  exact fit_of_embedding G hg e

lemma fitsLabels_iff : FitsLabels A B C n ↔ n ∈ labelSizes A B C := by
  constructor
  · exact fun h => ⟨Fin n, inferInstance, Fintype.card_fin n, (cover_iff_hidden A B C).mp h⟩
  · rintro ⟨I, inst, rfl, h⟩
    obtain ⟨G, hg⟩ := (cover_iff_hidden A B C).mpr h
    exact fit_of_embedding G hg (Fintype.equivFin I).toEmbedding

lemma zero_impossible : ¬ FitsLabels A B C 0 := by
  rintro ⟨G, _, ht, _⟩
  have he := congrArg HermitianMat.trace ht
  simp [MState.tr] at he

/-! ## B. Bounded search -/

/-- The first successful support test gives the exact minimum. -/
lemma minimum_iff : IsLeast (labelSizes A B C) n ↔
    FitsLabels A B C n ∧ ¬ FitsLabels A B C (n - 1) := by
  constructor
  · intro h
    have hf := fitsLabels_iff.mpr h.1
    refine ⟨hf, fun hm => ?_⟩
    have hn : n ≠ 0 := by rintro rfl; exact zero_impossible hf
    have := h.2 (fitsLabels_iff.mp hm)
    omega
  · rintro ⟨h, hn⟩
    refine ⟨fitsLabels_iff.mp h, ?_⟩
    intro m hm
    by_contra! hl
    exact hn (fitsLabels_mono (fitsLabels_iff.mpr hm) (by omega))

lemma eight_of_center (h : FitsCenter A B C) : FitsLabels A B C 8 := by
  apply fitsLabels_iff.mpr
  refine ⟨Bool × Bool × Bool, inferInstance, by simp, hidden_of_cube (cube_of_center h) ?_⟩
  rw [← Fintype.sum_bool (noisy A 1), noisy_total, MState.tr]

/-- The minimum lies between one and eight and exists exactly in the compatible region. -/
lemma minimum_search (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0) :
    FitsCenter A B C ↔ ∃ n ∈ Set.Icc 1 8, IsLeast (labelSizes A B C) n := by
  classical
  constructor
  · intro h
    have hex : ∃ n, FitsLabels A B C n := ⟨8, eight_of_center h⟩
    have ht := Nat.find_spec hex
    have hn : Nat.find hex ≠ 0 := fun he => zero_impossible (he ▸ ht)
    refine ⟨Nat.find hex, ⟨Nat.pos_of_ne_zero hn, Nat.find_min' hex (eight_of_center h)⟩,
      fitsLabels_iff.mp ht, ?_⟩
    exact fun _ hm => Nat.find_min' hex (fitsLabels_iff.mpr hm)
  · rintro ⟨n, _, h⟩
    obtain ⟨I, inst, _, model⟩ := h.1
    exact (triple_center_iff ha hb hc).mp ⟨I, inst, model⟩

/-! ## C. Obstruction at four -/

/-- Every candidate list has some functional whose positive support misses a report. -/
def FourObstruction (A B C : HermitianMat Qubit ℂ) : Prop :=
  ∀ G : Fin 4 → HermitianMat Qubit ℂ, (∀ i, 0 ≤ G i) →
    (∑ i, G i) = (MState.uniform : MState Qubit).M →
    ∃ f : HermitianMat Qubit ℂ →L[ℝ] ℝ, (∑ i, max (f (G i)) 0) <
      max (f (noisy A 1 true)) (max (f (noisy B 1 true)) (f (noisy C 1 true)))

lemma obstruction_iff : FourObstruction A B C ↔ ¬ FitsLabels A B C 4 := by
  constructor
  · rintro h ⟨G, hp, ht, ha, hb, hc⟩
    obtain ⟨f, hf⟩ := h G hp ht
    exact hf.not_ge (max_le (ha f) (max_le (hb f) (hc f)))
  · intro h G hp ht
    by_contra! hn
    exact h ⟨G, hp, ht, fun f => (max_le_iff.mp (hn f)).1,
      fun f => (max_le_iff.mp (max_le_iff.mp (hn f)).2).1,
      fun f => (max_le_iff.mp (max_le_iff.mp (hn f)).2).2⟩

/-- A strict advantage over four labels requires compatibility as well as obstruction. -/
lemma more_than_four_iff (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0) :
    (∃ n, IsLeast (labelSizes A B C) n ∧ 4 < n) ↔
      FitsCenter A B C ∧ FourObstruction A B C := by
  rw [obstruction_iff]
  constructor
  · rintro ⟨n, h, hn⟩
    obtain ⟨I, inst, _, model⟩ := h.1
    exact ⟨(triple_center_iff ha hb hc).mp ⟨I, inst, model⟩,
      fun hf => hn.not_ge (h.2 (fitsLabels_iff.mp hf))⟩
  · rintro ⟨h, hf⟩
    obtain ⟨n, _, hn⟩ := (minimum_search ha hb hc).mp h
    exact ⟨n, hn, lt_of_not_ge fun hl => hf (fitsLabels_mono (fitsLabels_iff.mpr hn.1) hl)⟩

end Steering
