/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropySwap

/-!
# Dephasing and saturation of quantum entropy decay

## i. Overview

Diagonal rank-one jumps leave the population generator unchanged. Their exact
contribution to quantum dissipation is a nonnegative linear functional of
their rates. Any nontrivial cut gives a finite intensity threshold at which
the quantum optimum reaches the classical one.

## ii. Key results

- `increment` computes the extra entropy production of a faithful state.
- `monotone` compares sharp constants.
- `saturation` constructs the greatest population rate via a quantum optimum.

## iii. Table of contents

- A. Diagonal jumps
- B. Dissipation
- C. Finite saturation

## iv. References

Uses the entropy decomposition of PopulationReduction and the bound of EntropySwap.
-/

@[expose] public section
noncomputable section
open Finset ReversibleFlow ReversibleFlow.Overlap
namespace QuantumRelaxation.Dephasing

variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {q d : ι → ℝ} {r : ι → ι → ℝ} {m g : ℝ}

/-! ## A. Diagonal jumps -/

/-- Add dephasing jumps of intensity d in the site basis. -/
def add (r : ι → ι → ℝ) (d : ι → ℝ) (i j : ι) :=
  r i j + if i = j then d i else 0

lemma out (r : ι → ι → ℝ) (d : ι → ℝ) (i : ι) :
    outRate (add r d) i = outRate r i + d i := by
  simp [outRate,add,sum_add_distrib]

lemma entry (r : ι → ι → ℝ) (d p : ι → ℝ) (i : ι) :
    incoming (add r d) p i = incoming r p i + d i * p i := by
  simp [incoming,add,add_mul,ite_mul,sum_add_distrib]

lemma population (q : ι → ℝ) (r : ι → ι → ℝ) (d p : ι → ℝ) :
    classicalI q (add r d) p = classicalI q r p := by
  unfold classicalI
  refine sum_congr rfl fun i _ => ?_
  rw [out,entry]
  ring

lemma network (h : Network q r m g) (hd : ∀ i, 0 ≤ d i) :
    Network q (add r d) m g := by
  refine ⟨h.mpos,h.gpos,h.floor,h.norm,?_,?_,?_,?_⟩
  · intro i j
    exact add_nonneg (h.rates i j) (ite_nonneg (hd i) le_rfl)
  · intro i j
    by_cases he : i = j
    · subst j
      rfl
    simp [add,he,Ne.symm he,h.balance i j]
  · intro x hx
    refine (h.gap x hx).trans_eq ?_
    unfold production
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      by_cases he : i = j <;> simp [add,he]
  · intro i
    change g ≤ outRate (add r d) i
    rw [out]
    exact le_add_of_le_of_nonneg (h.intensity i) (hd i)

lemma unchanged (q : ι → ℝ) (r : ι → ι → ℝ) (d : ι → ℝ) (s : ι → Bool) :
    Cut.crossing q (add r d) s = Cut.crossing q r s := by
  unfold Cut.crossing
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    by_cases he : i = j <;> simp [add,he]

/-! ## B. Dissipation -/

variable (e : OrthonormalBasis ι ℂ H)

lemma increment (ρ : Density ι H) (h : Network q r m g) (hd : ∀ i, 0 ≤ d i)
    (hp : ∀ i, 0 < ρ.p i) :
    dissipation e ρ q (add r d) = dissipation e ρ q r +
      ∑ i, d i * (forwardGap e ρ i + read e ρ i * reverseGap e ρ i) := by
  rw [production_split e ρ (network h hd) hp,production_split e ρ h hp,
    population,add_assoc,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [out,entry]
  ring

variable [Nontrivial ι]

lemma monotone (h : Network q r m g) (hd : ∀ i, 0 ≤ d i) :
    optimum e q r ≤ optimum e q (add r d) := by
  apply (sharp_constant e h.positive h.norm (network h hd).rates).2
  intro ρ hp
  rw [increment e ρ h hd hp]
  exact le_add_of_le_of_nonneg ((sharp_constant e h.positive h.norm h.rates).1 ρ hp)
    (sum_nonneg fun i _ => mul_nonneg (hd i) (add_nonneg (forward_nonneg e ρ i)
      (mul_nonneg (read_pos e ρ i) (reverse_nonneg e ρ hp i))))

/-! ## C. Finite saturation -/

/-- Add just the deficit in each row relative to a given threshold. -/
def deficit (r : ι → ι → ℝ) (a : ℝ) (i : ι) := max 0 (a - outRate r i)

lemma realize (h : Network q r m g) {a : ℝ} (ha : PopulationBound q r a) :
    a ≤ optimum e q (add r (deficit r a)) := by
  have hn := network h (d := deficit r a) (fun _ => le_max_left _ _)
  apply (sharp_constant e h.positive h.norm hn.rates).2
  apply lift_population e hn
  · intro p hp ht
    rw [population]
    exact ha p hp ht
  intro i
  rw [out,add_comm]
  exact sub_le_iff_le_add.mp (le_max_right _ _)

/-- A single cut supplies a threshold independent of the unknown classical optimum. -/
lemma saturation (h : Network q r m g) {s : ι → Bool} {P T : ℝ}
    (hs : ∑ i ∈ Cut.side s true, q i = P) (ht : ∑ i ∈ Cut.side s false, q i = T)
    (hp : 0 < P) (ht' : 0 < T) (hd : ∀ i, 0 ≤ d i)
    (hi : ∀ i, Cut.crossing q r s / (P*T) ≤ outRate r i + d i) :
    IsGreatest {a | PopulationBound q r a} (optimum e q (add r d)) := by
  have hn := network h hd
  have hh := sharp_constant e h.positive h.norm hn.rates
  constructor
  · intro p hpos h1
    rw [← population q r d p]
    exact diagonal_bound e hn hh.1 p hpos h1
  intro a ha
  have hn' := network h (d := deficit r a) (fun _ => le_max_left _ _)
  have hu := (realize e h ha).trans (Cut.any_cut e hn' hs ht hp ht')
  rw [unchanged] at hu
  apply hh.2
  apply lift_population e hn
  · intro p hpos h1
    rw [population]
    exact ha p hpos h1
  intro i
  rw [out]
  exact hu.trans (hi i)

end QuantumRelaxation.Dephasing
