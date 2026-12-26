/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringBalance
public import QuantumInfo.Measurements.SteeringMinimum
import Mathlib.Tactic.Module

/-!
# Seven labels always suffice and are sometimes necessary

The sharp worst-case hidden cardinality of three compatible unbiased binary qubit settings is seven.

## i. Overview

The balanced construction leaves one corner empty. Reading each bit gives the
desired three reports. Drop the empty block before normalizing the seven remaining
generators. The negatively perturbed orthogonal family attains the bound.

## ii. Key results

- `Steering.seven_of_center` proves a universal seven-label bound.
- `Steering.sharp_seven` certifies optimality over all compatible triples.
- `Steering.minimumLabels_spec` computes the exact count using finitely many support tests.

## iii. Table of contents

- A. Removing one zero generator
- B. The three reports
- C. Sharp universal bound

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

variable {A B C : HermitianMat Qubit ℂ}

/-! ## A. Removing one zero generator -/

lemma remove_generator (F : Bool × Fin 4 → HermitianMat Qubit ℂ)
    (h : GeneratorCover F A B C) (j : Bool × Fin 4) (hz : F j = 0) :
    FitsLabels A B C 7 := by
  let J := {i : Bool × Fin 4 // i ≠ j}
  let e : J → Bool × Fin 4 := Subtype.val
  have he : Function.Injective e := Subtype.val_injective
  have hs {E : Type} [AddCommMonoid E] (g : HermitianMat Qubit ℂ → E) (hg : g 0 = 0) :
      ∑ i : J, g (F (e i)) = ∑ i, g (F i) := by
    refine Fintype.sum_of_injective e he _ _ ?_ (fun _ => rfl)
    intro i hi
    have hij : i = j := by
      by_contra hn
      exact hi ⟨⟨i, hn⟩, rfl⟩
    rw [hij, hz, hg]
  have hc (X : HermitianMat Qubit ℂ) (hx : Covered F X) :
      Covered (fun i => F (e i)) X := by
    intro f
    exact (hx f).trans_eq (hs (fun Y => max (f Y) 0) (by simp)).symm
  obtain ⟨hp, ht, ha, hb, hd⟩ := h
  have hj : Fintype.card J = 7 := by simp [J]
  apply fitsLabels_iff.mpr
  refine ⟨J, inferInstance, hj, (cover_iff_hidden A B C).mp ?_⟩
  exact ⟨fun i => F (e i), fun i => hp (e i), (hs id rfl).trans ht,
    hc _ ha, hc _ hb, hc _ hd⟩

/-! ## B. The three reports -/

/-- The two rows of four generators associated to opposite vertices. -/
def pairRows (G H : Fin 4 → HermitianMat Qubit ℂ) (i : Bool × Fin 4) : HermitianMat Qubit ℂ :=
  if i.1 then G i.2 else H i.2

lemma select_pairs (G H : Fin 4 → HermitianMat Qubit ℂ) (b : Fin 4 → Bool) :
    Covered (pairRows G H) (∑ i, if b i then G i else H i) := by
  intro f
  rw [map_sum, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [pairRows, Bool.false_eq_true, ↓reduceIte]
  split
  · exact (le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _))
  · exact (le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right _ _))

lemma pair_reports (G H : Fin 4 → HermitianMat Qubit ℂ) (D : HermitianMat Qubit ℂ)
    (ht : ∑ i, (G i + H i) = (1 / 2 : ℝ) • (1 : HermitianMat Qubit ℂ))
    (he : ∀ i, G i - H i = (1 / 8 : ℝ) • (D + vertices A B C i)) :
    Covered (pairRows G H) (noisy A 1 true) ∧ Covered (pairRows G H) (noisy B 1 true) ∧
      Covered (pairRows G H) (noisy C 1 true) := by
  rw [Fin.sum_univ_four] at ht
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  have h3 := he 3
  simp [vertices] at h0 h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · have hs := select_pairs G H ![true, true, false, false]
    simp [Fin.sum_univ_four] at hs
    have hx : G 0 + G 1 + H 2 + H 3 = noisy A 1 true := by
      calc
        _ = (1 / 2 : ℝ) • ((G 0 + H 0 + (G 1 + H 1) + (G 2 + H 2) + (G 3 + H 3)) +
            (G 0 - H 0) + (G 1 - H 1) - (G 2 - H 2) - (G 3 - H 3)) := by module
        _ = _ := by rw [ht, h0, h1, h2, h3]; simp [noisy, signedCoord]; module
    rwa [← hx]
  · have hs := select_pairs G H ![true, false, true, false]
    simp [Fin.sum_univ_four] at hs
    have hx : G 0 + H 1 + G 2 + H 3 = noisy B 1 true := by
      calc
        _ = (1 / 2 : ℝ) • ((G 0 + H 0 + (G 1 + H 1) + (G 2 + H 2) + (G 3 + H 3)) +
            (G 0 - H 0) - (G 1 - H 1) + (G 2 - H 2) - (G 3 - H 3)) := by module
        _ = _ := by rw [ht, h0, h1, h2, h3]; simp [noisy, signedCoord]; module
    rwa [← hx]
  · have hs := select_pairs G H ![true, false, false, true]
    simp [Fin.sum_univ_four] at hs
    have hx : G 0 + H 1 + H 2 + G 3 = noisy C 1 true := by
      calc
        _ = (1 / 2 : ℝ) • ((G 0 + H 0 + (G 1 + H 1) + (G 2 + H 2) + (G 3 + H 3)) +
            (G 0 - H 0) - (G 1 - H 1) - (G 2 - H 2) + (G 3 - H 3)) := by module
        _ = _ := by rw [ht, h0, h1, h2, h3]; simp [noisy, signedCoord]; module
    rwa [← hx]

/-! ## C. Sharp universal bound -/

/-- Every compatible triple of traceless qubit observables has a seven-label realization. -/
lemma seven_of_center (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0)
    (h : FitsCenter A B C) : FitsLabels A B C 7 := by
  obtain ⟨G, H, D, j, hg, hh, hz, ht, he⟩ := balanced_pairs ha hb hc h
  refine remove_generator (pairRows G H) ?_ (false, j) hz
  refine ⟨?_, ?_, pair_reports G H D ht he⟩
  · rintro ⟨i, k⟩
    cases i
    · exact hh k
    · exact hg k
  · rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    simp only [pairRows, Bool.false_eq_true, ↓reduceIte, ht, CPTPMap.uniform_matrix,
      Qubit, Fintype.card_fin, Nat.cast_ofNat, one_div]

/-- Seven is the smallest uniform bound, allowing arbitrary stochastic responses. -/
lemma sharp_seven : IsLeast {n : ℕ | ∀ A B C : HermitianMat Qubit ℂ,
    A.trace = 0 → B.trace = 0 → C.trace = 0 → FitsCenter A B C → FitsLabels A B C n} 7 := by
  refine ⟨fun _ _ _ => seven_of_center, ?_⟩
  intro n hn
  have hs := seven_labels pauliTriad
    (by constructor <;> norm_num : FullDirection (2/3) (2/3) (1/3))
    (by norm_num : (0 : ℝ) < 1/4) (by norm_num)
  obtain ⟨I, inst, _, model⟩ := hs.1
  apply hs.2
  apply fitsLabels_iff.mp
  refine hn _ _ _ (axis_trace _ _ _ _) (axis_trace _ _ _ _) (axis_trace _ _ _ _) ?_
  exact (triple_center_iff (axis_trace _ _ _ _) (axis_trace _ _ _ _)
    (axis_trace _ _ _ _)).mp ⟨I, inst, model⟩

/-- Number of failed geometric tests below seven. Interpreted only on compatible triples. -/
def minimumLabels (A B C : HermitianMat Qubit ℂ) : ℕ := by
  classical
  exact ((Finset.range 7).filter fun n => ¬ FitsLabels A B C n).card

/-- The fixed finite list of geometric tests gives the exact minimum on every compatible triple. -/
lemma minimumLabels_spec (ha : A.trace = 0) (hb : B.trace = 0) (hc : C.trace = 0)
    (h : FitsCenter A B C) : IsLeast (labelSizes A B C) (minimumLabels A B C) := by
  classical
  obtain ⟨n, _, hn⟩ := (minimum_search ha hb hc).mp h
  have hn7 := hn.2 (fitsLabels_iff.mp (seven_of_center ha hb hc h))
  have he : ((Finset.range 7).filter fun k => ¬ FitsLabels A B C k) = Finset.range n := by
    ext k
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    constructor
    · rintro ⟨_, hk⟩
      exact lt_of_not_ge fun hl => hk (fitsLabels_mono (fitsLabels_iff.mpr hn.1) hl)
    · exact fun hk => ⟨hk.trans_le hn7, fun hf => hk.not_ge (hn.2 (fitsLabels_iff.mp hf))⟩
  unfold minimumLabels
  rwa [he, Finset.card_range]

end Steering
