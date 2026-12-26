/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.SeparationDimension

/-!
# Rational subdivision for closed polynomial relaxations

Use pairs of monotone polynomials on the nonnegative orthant. A cell
survives if each left side at its lower corner is at most the right
side at its upper corner. Compactness gives completeness for closed
boxes, with no claim of a decision at an open boundary.
-/

@[expose] public section
open Finset Filter Topology
namespace QuantumRelaxation.Grid

inductive PosPoly (J : Type*) where
  | var (i : J)
  | num (a : ℕ)
  | plus (p q : PosPoly J)
  | times (p q : PosPoly J)

variable {J : Type*}

def evalQ (x : J → ℚ) : PosPoly J → ℚ
  | .var i => x i
  | .num a => a
  | .plus p q => evalQ x p + evalQ x q
  | .times p q => evalQ x p * evalQ x q

noncomputable def evalR (x : J → ℝ) : PosPoly J → ℝ
  | .var i => x i
  | .num a => a
  | .plus p q => evalR x p + evalR x q
  | .times p q => evalR x p * evalR x q

lemma eval_cast (p : PosPoly J) (x : J → ℚ) :
    (evalQ x p : ℝ) = evalR (fun i => x i) p := by
  induction p <;> simp_all [evalQ,evalR]

lemma eval_continuous (p : PosPoly J) : Continuous (fun x => evalR x p) := by
  induction p with
  | var i => exact continuous_apply i
  | num => exact continuous_const
  | plus _ _ h g => exact h.add g
  | times _ _ h g => exact h.mul g

lemma eval_order (p : PosPoly J) {x y : J → ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    0 ≤ evalR x p ∧ evalR x p ≤ evalR y p := by
  induction p with
  | var i => exact ⟨hx i,h i⟩
  | num a => exact ⟨Nat.cast_nonneg _,le_rfl⟩
  | plus _ _ a b => exact ⟨add_nonneg a.1 b.1,add_le_add a.2 b.2⟩
  | times _ _ a b => exact ⟨mul_nonneg a.1 b.1,mul_le_mul a.2 b.2 b.1 (a.1.trans a.2)⟩

abbrev Rules (J : Type*) := List (PosPoly J × PosPoly J)

def models (R : Rules J) (x : J → ℝ) :=
  ∀ p ∈ R, evalR x p.1 ≤ evalR x p.2

def lo (n : ℕ) (z : J → ℕ) (i : J) : ℚ := z i / ((n : ℚ)+1)
def hi (n : ℕ) (z : J → ℕ) (i : J) : ℚ := lo n z i + 1 / ((n : ℚ)+1)

variable [Fintype J] [DecidableEq J]

def survivors (R : Rules J) (b : J → ℚ) (n : ℕ) :=
  (Fintype.piFinset fun i => range (⌊b i * ((n : ℚ)+1)⌋₊ + 1)).filter fun z =>
    (∀ i, lo n z i ≤ b i) ∧
    R.all (fun p => decide (evalQ (lo n z) p.1 ≤ evalQ (hi n z) p.2)) = true

/-- Retain every previous exclusion, including those from nonnested grids. -/
def excluded (R : Rules J) (b : J → ℚ) (n : ℕ) :=
  (List.range (n+1)).any fun k => decide ((survivors R b k).card = 0)

variable {R : Rules J} {b : J → ℚ} {n : ℕ}
local notation "B" => (fun i => (b i : ℝ))

lemma model_survives {x : J → ℝ} (hx : x ∈ Set.Icc 0 B) (h : models R x) (n : ℕ) :
    (survivors R b n).Nonempty := by
  let z := fun i => ⌊x i * ((n : ℝ)+1)⌋₊
  have hd : 0 < (n : ℝ)+1 := by positivity
  have hl (i) : (lo n z i : ℝ) ≤ x i := by
    simp only [lo,Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_one]
    exact (div_le_iff₀ hd).mpr (Nat.floor_le (mul_nonneg (hx.1 i) hd.le))
  have hu (i) : x i ≤ (hi n z i : ℝ) := by
    have ht : x i * ((n : ℝ)+1) < (z i : ℝ)+1 := Nat.lt_floor_add_one _
    simp only [hi,lo,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,← add_div]
    exact (le_div_iff₀ hd).mpr ht.le
  have hb (i) : lo n z i ≤ b i := Rat.cast_le.mp ((hl i).trans (hx.2 i))
  refine ⟨z,mem_filter.mpr ⟨?_,hb,?_⟩⟩
  · simp only [Fintype.mem_piFinset,mem_range]
    intro i
    exact Nat.lt_succ_of_le (Nat.le_floor ((div_le_iff₀
      (by positivity : 0 < (n : ℚ)+1)).mp (hb i)))
  rw [List.all_eq_true]
  intro p hp
  rw [decide_eq_true_eq]
  refine Rat.cast_le.mp (show (evalQ (lo n z) p.1 : ℝ) ≤ evalQ (hi n z) p.2 from ?_)
  rw [eval_cast,eval_cast]
  have hz : 0 ≤ fun i => (lo n z i : ℝ) := by
    intro i
    change 0 ≤ (lo n z i : ℝ)
    unfold lo
    positivity
  exact (eval_order _ hz hl).2.trans ((h p hp).trans (eval_order _ hx.1 hu).2)

lemma exclude_mono (R : Rules J) (b : J → ℚ) {m : ℕ} (h : m ≤ n)
    (hm : excluded R b m = true) : excluded R b n = true := by
  simp only [excluded,List.any_eq_true,decide_eq_true_eq,Finset.card_eq_zero,List.mem_range] at hm ⊢
  obtain ⟨k,hk,he⟩ := hm
  exact ⟨k,by omega,he⟩

lemma subdivision_iff :
    (∃ n, excluded R b n = true) ↔ ¬ ∃ x ∈ Set.Icc 0 B, models R x := by
  constructor
  · rintro ⟨m,hm⟩ ⟨x,hx,h⟩
    simp only [excluded,List.any_eq_true,decide_eq_true_eq,Finset.card_eq_zero] at hm
    obtain ⟨k,_,hk⟩ := hm
    obtain ⟨z,hz⟩ := model_survives hx h k
    simp [hk] at hz
  intro hno
  by_contra hn
  apply hno
  have hs (n : ℕ) : (survivors R b n).Nonempty := by
    by_contra he
    have hem := Finset.not_nonempty_iff_eq_empty.mp he
    apply hn
    refine ⟨n,?_⟩
    simp only [excluded,List.any_eq_true,decide_eq_true_eq,Finset.card_eq_zero,List.mem_range]
    exact ⟨n,Nat.lt_succ_self _,hem⟩
  choose z hz using hs
  let l := fun n i => (lo n (z n) i : ℝ)
  let u := fun n i => (hi n (z n) i : ℝ)
  have hl (n) : l n ∈ Set.Icc 0 B := by
    constructor
    · intro i
      change 0 ≤ (lo n (z n) i : ℝ)
      unfold lo
      positivity
    intro i
    exact Rat.cast_le.mpr ((mem_filter.mp (hz n)).2.1 i)
  obtain ⟨x,hx,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hl
  refine ⟨x,hx,?_⟩
  have hu : Tendsto (fun j => u (φ j)) atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have ha := tendsto_pi_nhds.mp ht i
    have hd : Tendsto (fun j => (1:ℝ) / ((φ j : ℝ)+1)) atTop (𝓝 0) :=
      (show Tendsto (fun n : ℕ => (1:ℝ) / ((n : ℝ)+1)) atTop (𝓝 0) from
        tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
    simpa [Function.comp_def,u,hi,l] using ha.add hd
  intro p hp
  apply le_of_tendsto_of_tendsto ((eval_continuous p.1).continuousAt.tendsto.comp ht)
    ((eval_continuous p.2).continuousAt.tendsto.comp hu)
  refine Eventually.of_forall fun j => ?_
  have hh := List.all_eq_true.mp (mem_filter.mp (hz (φ j))).2.2 p hp
  have hle := of_decide_eq_true hh
  have hr := (Rat.cast_le.mpr hle :
    (evalQ (lo (φ j) (z (φ j))) p.1 : ℝ) ≤ evalQ (hi (φ j) (z (φ j))) p.2)
  rw [eval_cast,eval_cast] at hr
  exact hr

end QuantumRelaxation.Grid
