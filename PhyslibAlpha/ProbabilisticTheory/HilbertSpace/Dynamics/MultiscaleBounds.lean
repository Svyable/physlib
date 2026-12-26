/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.LayerResistance

/-!
# Computable multiscale lower bounds for quantum entropy decay

Use the largest reciprocal crossing flow separately at each cardinality.
Cap the resulting gap by the measured minimum total jump intensity.
The previous cut estimate remains available even for zero crossing flow.
-/

@[expose] public section
open Finset ReversibleFlow
namespace QuantumRelaxation.Grid
variable {ι : Type*} [Fintype ι] [Nontrivial ι]

lemma resistance_gap {q : ι → ℝ} {r : ι → ι → ℝ} {w : ℕ → ℝ}
    (hq : ∀ i, 0 < q i) (hn : ∑ i, q i = 1) (hr : ∀ i j, 0 ≤ r i j)
    (hw : ∀ k, 0 ≤ w k) (hc : Covers q r w)
    (hs : 0 < ∑ k ∈ range (Fintype.card ι + 1), w k) :
    Gap (fun i j => q i * r i j) q (2 / ∑ k ∈ range (Fintype.card ι + 1), w k) := by
  intro x hx
  obtain ⟨a,_,ha⟩ := exists_min_image univ x univ_nonempty
  obtain ⟨b,_,hb⟩ := exists_max_image univ x univ_nonempty
  have hv := range_variance hq hn hx (fun i => ha i (mem_univ i)) (fun i => hb i (mem_univ i))
  have hl := multiscale_layers hq hr hw hc (Fintype.card ι) x a
    (fun i => ha i (mem_univ i)) (card_le_univ _) b a
  rw [div_mul_eq_mul_div,div_le_iff₀ hs]
  linarith only [hl,hv]

variable [DecidableEq ι] (q : ι → ℚ) (r : ι → ι → ℚ)

/-- Empty size classes contribute zero. -/
def resistance (k : ℕ) :=
  let cuts := (properCuts ι).filter fun s => (Cut.side s false).card = k
  (insert 0 (cuts.image fun s => (Cut.flux q r s)⁻¹)).max' (by exact ⟨_,mem_insert_self _ _⟩)

/-- Sum of reciprocal crossing allowances. -/
def totalResistance := ∑ k ∈ range (Fintype.card ι + 1), resistance q r k

/-- The lift also needs a lower bound on the intensity at every site. -/
def cappedGap :=
  min (2 / totalResistance q r)
    ((univ.image fun i => ∑ j, r i j).min' (univ_nonempty.image _))

/-- Only use inverses if all cuts have positive flow. -/
def multiscale :=
  if 0 < cutMin (Cut.flux q r) ∧ 0 < totalResistance q r ∧ 0 < cappedGap q r then
    max (lowerCut q r) ((univ.image q).min' (univ_nonempty.image q) * cappedGap q r)
  else lowerCut q r

lemma improves : lowerCut q r ≤ multiscale q r := by
  unfold multiscale
  split
  · exact le_max_left _ _
  exact le_rfl

variable {q r}
local notation "Q" => (fun i => (q i : ℝ))
local notation "R" => (fun i j => (r i j : ℝ))

omit [Nontrivial ι] in
lemma resistance_nonneg (k : ℕ) : 0 ≤ resistance q r k :=
  le_max' _ _ (mem_insert_self _ _)

lemma resistance_covers (h : 0 < cutMin (Cut.flux q r)) :
    Covers Q R (fun k => resistance q r k) := by
  intro s ha hb
  have hs : s ∈ properCuts ι := mem_filter.mpr ⟨mem_univ _,ha,hb⟩
  have hp : 0 < Cut.flux q r s := lt_of_lt_of_le h
    (min'_le _ _ (mem_image_of_mem _ hs))
  have hl : (Cut.flux q r s)⁻¹ ≤ resistance q r (Cut.side s false).card :=
    by
      unfold resistance
      apply le_max'
      apply mem_insert_of_mem
      exact mem_image.mpr ⟨s,mem_filter.mpr ⟨hs,rfl⟩,rfl⟩
  rw [← Cut.cast_flux]
  dsimp only
  exact_mod_cast (show 1 ≤ resistance q r (Cut.side s false).card * Cut.flux q r s by
    simpa only [inv_mul_cancel₀ hp.ne'] using mul_le_mul_of_nonneg_right hl hp.le)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H)
variable (hq : ∀ i, 0 < q i) (hb : ∀ i j, q i * r i j = q j * r j i)
variable (hn : ∑ i, q i = 1) (hr : ∀ i j, 0 ≤ r i j)
include hq hb hn hr

lemma multiscale_sound : (multiscale q r : ℝ) ≤ optimum e Q R := by
  have hbase := lower_sound_cuts e hq hb hn hr
  unfold multiscale
  split
  · rename_i h
    rw [Rat.cast_max,max_le_iff,Rat.cast_mul]
    refine ⟨hbase,?_⟩
    let m := (univ.image q).min' (univ_nonempty.image q)
    have hp (i) : 0 < (q i : ℝ) := by exact_mod_cast hq i
    have hs : ∑ i, (q i : ℝ) = 1 := by exact_mod_cast hn
    have hu (i j) : 0 ≤ (r i j : ℝ) := by exact_mod_cast hr i j
    have hv (i j) : (q i : ℝ) * r i j = (q j : ℝ) * r j i := by exact_mod_cast hb i j
    have hm : 0 < m := by
      obtain ⟨i,_,hi⟩ := mem_image.mp (show m ∈ univ.image q from min'_mem _ _)
      exact (hq i).trans_eq hi
    have hf (i) : (m : ℝ) ≤ q i := by
      exact_mod_cast (show m ≤ q i from min'_le _ _ (mem_image_of_mem q (mem_univ i)))
    have hw (k) : 0 ≤ (resistance q r k : ℝ) := by exact_mod_cast resistance_nonneg k
    have ht : 0 < ∑ k ∈ range (Fintype.card ι + 1), (resistance q r k : ℝ) := by
      rw [← Rat.cast_sum]
      exact_mod_cast h.2.1
    have hg := resistance_gap hp hs hu hw (resistance_covers h.1) ht
    have hnet : Network Q R m (cappedGap q r) := by
      refine ⟨by exact_mod_cast hm,by exact_mod_cast h.2.2,hf,hs,hu,hv,?_,?_⟩
      · intro x hx
        apply le_trans _ (hg x hx)
        apply mul_le_mul_of_nonneg_right
        · rw [← Rat.cast_sum]
          exact_mod_cast (show cappedGap q r ≤ 2 / totalResistance q r from min_le_left _ _)
        exact sum_nonneg fun i _ => mul_nonneg (hp i).le (sq_nonneg _)
      intro i
      simp only [← Rat.cast_sum]
      exact Rat.cast_le.mpr ((min_le_right _ _).trans
        (min'_le _ _ (mem_image_of_mem (fun a => ∑ j, r a j) (mem_univ i))))
    exact (sharp_constant e hp hs hu).2 (fun ρ hρ => quantum_mlsi e ρ hnet hρ)
  exact hbase

end QuantumRelaxation.Grid
