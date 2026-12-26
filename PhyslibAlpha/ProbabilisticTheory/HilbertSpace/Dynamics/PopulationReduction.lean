/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.OptimalEntropy

/-!
# Exact reduction to populations under sufficient dephasing

Separate the measured entropy and two nonnegative conditional entropy terms.

## i. Overview

Each site pays its outgoing intensity times the forward conditional entropy
and its incoming flux times the reverse conditional entropy. This gives a
criterion for a classical bound to hold on the entire operator space.

## ii. Key results

- `production_split` gives the full decomposition.
- `population_exact` transfers optimality under an intensity threshold.

## iii. Table of contents

- A. Conditional entropy
- B. Production
- C. Transfer

## iv. References

The entropy normalization follows OptimalEntropy.
-/

@[expose] public section
noncomputable section

open Finset Real ReversibleFlow ReversibleFlow.Overlap
namespace QuantumRelaxation

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H) (ρ : Density ι H)
variable {q : ι → ℝ} {r : ι → ι → ℝ} {m g : ℝ}

/-! ## A. Conditional entropy -/

/-- Classical relative entropy. -/
def classicalD (q p : ι → ℝ) := ∑ i, p i * log (p i / q i)

/-- Forward Jensen gap for x log x. -/
def forwardGap (i : ι) := (∑ a, weights e ρ i a * (ρ.p a * log (ρ.p a))) -
  read e ρ i * log (read e ρ i)

/-- Reverse Jensen gap for log. -/
def reverseGap (i : ι) := log (read e ρ i) - ∑ a, weights e ρ i a * log (ρ.p a)

lemma forward_nonneg (i : ι) : 0 ≤ forwardGap e ρ i :=
  sub_nonneg.mpr (convexOn_mul_log.map_sum_le (p := ρ.p)
    (fun a _ => weights_nonneg e ρ i a) (rows e ρ i) (fun a _ => ρ.pos a))

lemma read_strict (hp : ∀ a, 0 < ρ.p a) (i : ι) : 0 < read e ρ i := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < weights e ρ i j := by
    by_contra! hh
    have h := sum_nonpos (s := univ) fun j _ => hh j
    rw [rows] at h
    norm_num at h
  exact (mul_pos hj (hp j)).trans_le (single_le_sum (f := fun a => weights e ρ i a * ρ.p a)
    (fun a _ => mul_nonneg (weights_nonneg e ρ i a) (hp a).le) (mem_univ j))

lemma reverse_nonneg (hp : ∀ a, 0 < ρ.p a) (i : ι) : 0 ≤ reverseGap e ρ i := by
  have h := read_strict e ρ hp i
  have hl (a) : weights e ρ i a * log (ρ.p a / read e ρ i) ≤
      weights e ρ i a * (ρ.p a / read e ρ i - 1) :=
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hp a) h))
      (weights_nonneg e ρ i a)
  have ht := sum_le_sum (s := univ) fun a _ => hl a
  simp only [log_div (hp _).ne' h.ne', mul_sub, sum_sub_distrib, ← sum_mul, rows,
    one_mul, mul_one, ← mul_div_assoc, ← sum_div] at ht
  rw [show (∑ a, weights e ρ i a * ρ.p a) = read e ρ i from rfl, div_self h.ne'] at ht
  unfold reverseGap
  linarith

lemma entropy_split (hq : ∀ i, 0 < q i) (hp : ∀ a, 0 < ρ.p a) :
    relative e ρ q = classicalD q (read e ρ) + ∑ i, forwardGap e ρ i := by
  simp only [relative, classicalD, forwardGap, log_div (read_strict e ρ hp _).ne' (hq _).ne',
    mul_sub,sum_sub_distrib]
  rw [sum_comm (f := fun i a => weights e ρ i a * (ρ.p a * log (ρ.p a)))]
  simp only [← sum_mul,cols,one_mul]
  ring

/-! ## B. Production -/

/-- Total jump intensity out of i including diagonal jumps. -/
def outRate (r : ι → ι → ℝ) (i : ι) := ∑ j, r i j

/-- Total jump intensity entering i weighted by the source populations. -/
def incoming (r : ι → ι → ℝ) (p : ι → ℝ) (i : ι) := ∑ j, r j i * p j

/-- Entropy production of the population process. -/
def classicalI (q : ι → ℝ) (r : ι → ι → ℝ) (p : ι → ℝ) :=
  ∑ i, (outRate r i * p i - incoming r p i) * log (p i / q i)

private lemma single_site (h : Network q r m g) (hp : ∀ a, 0 < ρ.p a) (i : ι) :
    -(∑ a, flux e ρ q r (i,a) * log (ratio ρ q (i,a))) =
      (outRate r i * read e ρ i - incoming r (read e ρ) i) * log (read e ρ i / q i) +
      (outRate r i * forwardGap e ρ i + incoming r (read e ρ) i * reverseGap e ρ i) := by
  let d := outRate r i
  let b := incoming r (read e ρ) i
  have hl (a) : flux e ρ q r (i,a) * log (ratio ρ q (i,a)) =
      b * (weights e ρ i a * log (ρ.p a)) -
      d * (weights e ρ i a * (ρ.p a * log (ρ.p a))) -
      (b * weights e ρ i a - d * (weights e ρ i a * ρ.p a)) * log (q i) := by
    rw [flux_formula e ρ h,ratio,log_div (hp _).ne' (h.positive i).ne']
    unfold d b outRate incoming
    ring
  simp only [hl,sum_sub_distrib,← sum_mul,← mul_sum,rows,mul_one,
    log_div (read_strict e ρ hp i).ne' (h.positive i).ne',forwardGap,reverseGap]
  unfold d b read
  ring

/-- Population production plus two conditional entropy contributions. -/
lemma production_split (h : Network q r m g) (hp : ∀ a, 0 < ρ.p a) :
    dissipation e ρ q r = classicalI q r (read e ρ) +
      ∑ i, (outRate r i * forwardGap e ρ i + incoming r (read e ρ) i * reverseGap e ρ i) := by
  unfold dissipation conductance
  rw [← neg_neg (production _ _ _), ← pairing _ (symmetry h.balance (weights e ρ)),
    Fintype.sum_prod_type, ← sum_neg_distrib, classicalI, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => single_site e ρ h hp i

/-! ## C. Transfer -/

/-- Classical inequality on faithful probability vectors. -/
def PopulationBound (q : ι → ℝ) (r : ι → ι → ℝ) (a : ℝ) :=
  ∀ p : ι → ℝ, (∀ i, 0 < p i) → ∑ i, p i = 1 → a * classicalD q p ≤ classicalI q r p

lemma diagonal_bound (h : Network q r m g) {a : ℝ} (ha : Admissible e q r a) :
    PopulationBound q r a := by
  classical
  intro p hp hn
  let τ : Density ι H := ⟨e,p,fun i => (hp i).le,hn⟩
  have hr : read e τ = p := funext (read_self τ)
  have hw (i j) : weights e τ i j = if i = j then 1 else 0 := by
    simp [weights,τ,orthonormal_iff_ite.mp e.orthonormal,apply_ite]
  have hf (i) : forwardGap e τ i = 0 := by simp [forwardGap,hr,hw,ite_mul,τ]
  have hb (i) : reverseGap e τ i = 0 := by simp [reverseGap,hr,hw,ite_mul,τ]
  have hl := ha τ hp
  rw [production_split e τ h hp,entropy_split e τ h.positive hp] at hl
  simpa only [hf,hb,hr,mul_zero,add_zero,sum_const_zero] using hl

/-- A classical rate up to the minimum intensity holds on all quantum states. -/
lemma lift_population (h : Network q r m g) {a : ℝ} (ha : PopulationBound q r a)
    (hi : ∀ i, a ≤ outRate r i) : Admissible e q r a := by
  intro τ hp
  have hn : ∑ i, read e τ i = 1 := by
    unfold read
    rw [sum_comm]
    simp only [← sum_mul,cols,one_mul,τ.norm]
  rw [entropy_split e τ h.positive hp,production_split e τ h hp,mul_add,mul_sum]
  refine add_le_add (ha _ (read_strict e τ hp) hn) (sum_le_sum fun i _ => ?_)
  have hj : 0 ≤ incoming r (read e τ) i :=
    sum_nonneg fun j _ => mul_nonneg (h.rates j i) (read_pos e τ j)
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (hi i) (forward_nonneg e τ i))
    (mul_nonneg hj (reverse_nonneg e τ hp i))

/-- Under the intensity threshold the classical sharp constant is exactly quantum sharp. -/
lemma population_exact [Nontrivial ι] (h : Network q r m g) {a : ℝ}
    (ha : IsGreatest {k | PopulationBound q r k} a) (hi : ∀ i, a ≤ outRate r i) :
    optimum e q r = a := by
  have hs := sharp_constant e h.positive h.norm h.rates
  exact le_antisymm (ha.2 (diagonal_bound e h hs.1)) (hs.2 (lift_population e h ha.1 hi))

end QuantumRelaxation
