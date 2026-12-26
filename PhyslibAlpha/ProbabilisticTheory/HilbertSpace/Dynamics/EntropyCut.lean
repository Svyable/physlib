/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.PopulationReduction
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.QubitEntropy

/-!
# Quantum entropy bounds from cuts of a reversible network

Two-valued diagonal densities probe arbitrarily large finite networks.

## i. Overview

A balanced cut has half the stationary probability on each side. Its total
directed crossing flux controls the quantum modified logarithmic Sobolev
constant. The test bias can be chosen explicitly for any positive tolerance.

## ii. Key results

- `cut_upper` bounds the optimum by four times the directed crossing flux.
- `cut_witness` gives a finite perturbation violating a proposed larger rate.

## iii. Table of contents

- A. Cut calculus
- B. Two-valued densities
- C. Upper certificates

## iv. References

The spectral bias convention follows QubitEntropy.
-/

@[expose] public section
noncomputable section
open Finset Real ReversibleFlow
namespace QuantumRelaxation.Cut
open Qubit

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {q : ι → ℝ} {r : ι → ι → ℝ} {m g : ℝ} {s : ι → Bool}

/-! ## A. Cut calculus -/

/-- The sites on one side of a cut. -/
def side (s : ι → Bool) (b : Bool) := univ.filter (fun i => s i = b)

/-- Each side has probability one half. -/
def Balanced (q : ι → ℝ) (s : ι → Bool) := ∀ b, ∑ i ∈ side s b, q i = 1 / 2

/-- Both directions of crossing are counted. -/
def crossing (q : ι → ℝ) (r : ι → ι → ℝ) (s : ι → Bool) :=
  ∑ i, ∑ j, if s i = s j then 0 else q i * r i j

lemma sides_add (s : ι → Bool) (f : ι → ℝ) :
    (∑ i ∈ side s true, f i) + (∑ i ∈ side s false, f i) = ∑ i, f i := by
  simp only [side,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases s i <;> simp

lemma on_side (b : Bool) {i : ι} (hi : i ∈ side s b) : s i = b := (mem_filter.mp hi).2

lemma crossing_nonneg (h : Network q r m g) (s : ι → Bool) : 0 ≤ crossing q r s := by
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split
  · exact le_rfl
  exact mul_nonneg (h.positive i).le (h.rates i j)

/-- Symmetric edge expression for the measured entropy production. -/
lemma population_form (hb : ∀ i j, q i * r i j = q j * r j i) (hq : ∀ i, 0 < q i)
    (x : ι → ℝ) :
    classicalI q r (fun i => q i * x i) =
      production (fun i j => q i * r i j) x (fun i => log (x i)) := by
  rw [← neg_inj,← pairing _ hb,classicalI,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_div_cancel_left₀ _ (hq i).ne',← neg_mul,neg_sub,outRate,incoming,inflow,sum_mul,
    ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sub,hb i j]
  linear_combination -x i * hb i j

/-! ## B. Two-valued densities -/

/-- Positive bias increases the mass of the true side. -/
def tilt (s : ι → Bool) (u : ℝ) (i : ι) := if s i then 1 + u else 1 - u

lemma tilt_sum (hs : Balanced q s) (u : ℝ) :
    ∑ i, q i * tilt s u i = 1 := by
  rw [← sides_add s]
  have he (b : Bool) : ∑ i ∈ side s b, q i * tilt s u i =
      (1/2) * (if b then 1 + u else 1 - u) := by
    rw [← hs b, sum_mul]
    exact sum_congr rfl fun i hi => by rw [tilt,on_side b hi]
  rw [he,he]
  norm_num
  ring

lemma tilt_entropy (hs : Balanced q s) (hq : ∀ i, 0 < q i) (u : ℝ) :
    classicalD q (fun i => q i * tilt s u i) = binary u := by
  let f := fun i => q i * tilt s u i * log (q i * tilt s u i / q i)
  have he (b : Bool) : ∑ i ∈ side s b, f i =
      (1/2) * (if b then (1+u)*log (1+u) else (1-u)*log (1-u)) := by
    rw [← hs b, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    unfold f
    rw [mul_div_cancel_left₀ _ (hq i).ne',tilt,on_side b hi,mul_assoc]
    cases b <;> rfl
  change ∑ i, f i = _
  rw [← sides_add s,he,he,binary]
  norm_num
  ring

lemma tilt_production_of_balance (hq : ∀ i, 0 < q i)
    (hb : ∀ i j, q i * r i j = q j * r j i) (s : ι → Bool) (u : ℝ) :
    classicalI q r (fun i => q i * tilt s u i) = crossing q r s * (u * odds u) := by
  rw [population_form hb hq,production,div_eq_iff (by norm_num : (2:ℝ) ≠ 0),
    crossing,sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  cases hi : s i <;> cases hj : s j <;> simp [tilt,hi,hj,odds] <;> ring

lemma tilt_production (h : Network q r m g) (s : ι → Bool) (u : ℝ) :
    classicalI q r (fun i => q i * tilt s u i) = crossing q r s * (u * odds u) :=
  tilt_production_of_balance h.positive h.balance s u

/-! ## C. Upper certificates -/

/-- A positive bias chosen without a limiting argument. -/
def bias (a F : ℝ) := (a - 4 * F) / (2 * a)

/-- Every proposed coefficient above the cut bound fails on this explicit density. -/
lemma cut_witness_of_balance (hq : ∀ i, 0 < q i)
    (hb : ∀ i j, q i * r i j = q j * r j i) (hr : ∀ i j, 0 ≤ r i j) (hs : Balanced q s) {a : ℝ}
    (ha : 4 * crossing q r s < a) :
    let u := bias a (crossing q r s)
    let p := fun i => q i * tilt s u i
    (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ classicalI q r p < a * classicalD q p := by
  let F := crossing q r s
  have hf : 0 ≤ F := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    split
    · exact le_rfl
    exact mul_nonneg (hq i).le (hr i j)
  have hp : 0 < a := lt_of_le_of_lt (by positivity : 0 ≤ 4 * F) ha
  let u := bias a F
  have hu : 0 < u := div_pos (sub_pos.mpr ha) (by positivity)
  have hl : u < 1 := (div_lt_one (by positivity : 0 < 2*a)).mpr (by linarith)
  refine ⟨fun i => mul_pos (hq _) (show 0 < tilt s u i by unfold tilt; split <;> linarith),
    tilt_sum hs _,?_⟩
  rw [tilt_production_of_balance hq hb s u,tilt_entropy hs hq u]
  have hd := (tilted (by linarith) hl hu.ne').1
  have he : u * (2*a) = a - 4*F := div_mul_cancel₀ _ (by positivity)
  have hk : 4*F < a * (1-u) := by change 4*F < a at ha; linarith
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hl.le)
  change (1-u) * (F * _) < _
  linarith [mul_le_mul_of_nonneg_left (binary_upper hu hl) hf,
    mul_lt_mul_of_pos_right hk hd]

lemma cut_witness (h : Network q r m g) (hs : Balanced q s) {a : ℝ}
    (ha : 4 * crossing q r s < a) :
    let u := bias a (crossing q r s)
    let p := fun i => q i * tilt s u i
    (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ classicalI q r p < a * classicalD q p :=
  cut_witness_of_balance h.positive h.balance h.rates hs ha

/-- An exact upper certificate from any balanced partition. -/
lemma cut_upper [Nontrivial ι] (e : OrthonormalBasis ι ℂ H)
    (h : Network q r m g) (hs : Balanced q s) : optimum e q r ≤ 4 * crossing q r s := by
  by_contra! ha
  obtain ⟨hp,hn,hl⟩ := cut_witness h hs ha
  exact (not_lt_of_ge (diagonal_bound e h (sharp_constant e h.positive h.norm h.rates).1 _ hp hn)) hl

end QuantumRelaxation.Cut
