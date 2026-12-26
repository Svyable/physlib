/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.Variational

/-!

# Reversible finite entropy production

## i. Overview

A symmetric nonnegative conductance is the stationary probability times
a transition rate satisfying detailed balance. The reversible flux is
the conductance-weighted difference of probability ratios. Its
instantaneous relative entropy derivative is the negative of the sum
of nonnegative pairwise dissipations.

## ii. Key results

* `CanonicalEnsemble.reversibleFlux_eq_rate`: actual detailed-balance rate formula.
* `CanonicalEnsemble.hasDerivAt_relativeEntropy_reversible`: exact dissipation identity.
* `CanonicalEnsemble.entropyProduction_eq_zero_iff`: equality on positive edges.
* `CanonicalEnsemble.entropyProduction_eq_zero_iff_eq`: unique equilibrium on connected support.

## iii. Table of contents

- A. Conductance and entropy production
- B. Exact instantaneous derivative
- C. Canonical ensemble interpretation

## iv. References

* J. Maas, Gradient flows of the entropy for finite Markov chains, 2011, arXiv:1102.5238.

-/

@[expose] public section

namespace CanonicalEnsemble

open Real Temperature MeasureTheory
open scoped BigOperators Temperature CanonicalEnsemble

variable {ι : Type} [Fintype ι]

/-! ## A. Conductance and entropy production -/

/-- The instantaneous incoming minus outgoing probability flux
in conductance coordinates. -/
noncomputable def reversibleFlux (p q : ι → ℝ) (w : ι → ι → ℝ) (i : ι) : ℝ :=
  ∑ j, w i j * (p j / q j - p i / q i)

/-- The nonnegative pairwise entropy production, with a factor of
one half because both orientations of an edge are counted. -/
noncomputable def entropyProduction (p q : ι → ℝ) (w : ι → ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, w i j * (p i / q i - p j / q j) *
    (Real.log (p i / q i) - Real.log (p j / q j))

/-- Detailed balance makes the conductance formulation exactly the
usual master equation at a single time. -/
lemma reversibleFlux_eq_rate (p q : ι → ℝ) (rate : ι → ι → ℝ)
    (hq : ∀ i, 0 < q i) (hbal : ∀ i j, q i * rate i j = q j * rate j i)
    (i : ι) :
    reversibleFlux p q (fun i j => q i * rate i j) i =
      ∑ j, (p j * rate j i - p i * rate i j) := by
  unfold reversibleFlux
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_sub]
  have ha : q i * rate i j * (p j / q j) = p j * rate j i := by
    rw [hbal i j]
    field_simp [(hq j).ne']
  have hb : q i * rate i j * (p i / q i) = p i * rate i j := by
    field_simp [(hq i).ne']
  rw [ha, hb]

/-- Symmetry gives exact conservation of total probability. -/
lemma sum_reversibleFlux_eq_zero (p q : ι → ℝ) (w : ι → ι → ℝ)
    (hs : ∀ i j, w i j = w j i) :
    ∑ i, reversibleFlux p q w i = 0 := by
  unfold reversibleFlux
  have hswap : (∑ i, ∑ j, w i j * (p j / q j - p i / q i)) =
      ∑ i, ∑ j, w i j * (p i / q i - p j / q j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [hs j i]
  have hn : (∑ i, ∑ j, w i j * (p i / q i - p j / q j)) =
      -(∑ i, ∑ j, w i j * (p j / q j - p i / q i)) := by
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  linarith

private lemma log_ratio_product_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (x-y)*(Real.log x-Real.log y) := by
  rcases le_total x y with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (Real.log_le_log hx h))
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.log_le_log hy h))

private lemma log_ratio_product_eq_zero_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x-y)*(Real.log x-Real.log y) = 0 ↔ x = y := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact sub_eq_zero.mp h
    · have hlog := sub_eq_zero.mp h
      rcases lt_trichotomy x y with hxy | he | hyx
      · exact False.elim (ne_of_lt (Real.log_lt_log hx hxy) hlog)
      · exact he
      · exact False.elim (ne_of_gt (Real.log_lt_log hy hyx) hlog)
  · rintro rfl
    simp

/-- Entropy production is nonnegative on positive distributions and
nonnegative conductances. -/
lemma entropyProduction_nonneg (p q : ι → ℝ) (w : ι → ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hw : ∀ i j, 0 ≤ w i j) :
    0 ≤ entropyProduction p q w := by
  unfold entropyProduction
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  rw [mul_assoc]
  exact mul_nonneg (hw i j)
    (log_ratio_product_nonneg (div_pos (hp i) (hq i)) (div_pos (hp j) (hq j)))

/-- Entropy production vanishes precisely when the probability ratios
agree across every edge of positive conductance. -/
lemma entropyProduction_eq_zero_iff (p q : ι → ℝ) (w : ι → ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hw : ∀ i j, 0 ≤ w i j) :
    entropyProduction p q w = 0 ↔
      ∀ i j, 0 < w i j → p i / q i = p j / q j := by
  let a : ι → ι → ℝ := fun i j => w i j * (p i / q i - p j / q j) *
    (Real.log (p i / q i) - Real.log (p j / q j))
  have ha (i j : ι) : 0 ≤ a i j := by
    dsimp [a]
    rw [mul_assoc]
    exact mul_nonneg (hw i j)
      (log_ratio_product_nonneg (div_pos (hp i) (hq i)) (div_pos (hp j) (hq j)))
  constructor
  · intro hz i j hij
    change (1 / 2 : ℝ) * (∑ i, ∑ j, a i j) = 0 at hz
    have htotal : (∑ i, ∑ j, a i j) = 0 := by linarith
    have hj : a i j ≤ ∑ u, a i u :=
      Finset.single_le_sum (fun u _ => ha i u) (Finset.mem_univ j)
    have hi : (∑ u, a i u) ≤ ∑ v, ∑ u, a v u :=
      Finset.single_le_sum (fun v _ => Finset.sum_nonneg (fun u _ => ha v u))
        (Finset.mem_univ i)
    have hz' : a i j = 0 := by linarith [ha i j]
    dsimp [a] at hz'
    rw [mul_assoc, mul_eq_zero] at hz'
    exact (log_ratio_product_eq_zero_iff (div_pos (hp i) (hq i))
      (div_pos (hp j) (hq j))).mp (hz'.resolve_left hij.ne')
  · intro h
    have hz : ∀ i j, a i j = 0 := by
      intro i j
      rcases (hw i j).eq_or_lt with he | ht
      · simp [a, ← he]
      · simp [a, h i j ht]
    change (1 / 2 : ℝ) * (∑ i, ∑ j, a i j) = 0
    simp [hz]

/-- Connected positive-conductance support leaves only one normalized
distribution with zero production. -/
lemma entropyProduction_eq_zero_iff_eq [Nonempty ι]
    (p q : ι → ℝ) (w : ι → ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hw : ∀ i j, 0 ≤ w i j)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1)
    (hc : ∀ i j, Relation.ReflTransGen (fun i j => 0 < w i j) i j) :
    entropyProduction p q w = 0 ↔ p = q := by
  rw [entropyProduction_eq_zero_iff p q w hp hq hw]
  constructor
  · intro h
    have hpath (i j : ι) : p i / q i = p j / q j := by
      induction hc i j with
      | refl => rfl
      | tail _ hab ih => exact ih.trans (h _ _ hab)
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let c := p i₀ / q i₀
    have hi (i : ι) : p i = c * q i :=
      (div_eq_iff (hq i).ne').mp (hpath i i₀)
    have hsum : (∑ i, p i) = c * ∑ i, q i := by
      simp_rw [hi, Finset.mul_sum]
    rw [hp1, hq1, mul_one] at hsum
    funext i
    rw [hi, ← hsum, one_mul]
  · intro h i j _
    rw [h, div_self (hq i).ne', div_self (hq j).ne']

/-! ## B. Exact instantaneous derivative -/

/-- The logarithmic flux pairing is minus entropy production, by
symmetrizing the two orientations of every edge. -/
lemma sum_reversibleFlux_mul_log_eq_neg_production (p q : ι → ℝ)
    (w : ι → ι → ℝ) (hs : ∀ i j, w i j = w j i) :
    ∑ i, reversibleFlux p q w i * Real.log (p i / q i) =
      -entropyProduction p q w := by
  let a : ι → ι → ℝ := fun i j =>
    w i j * (p j / q j - p i / q i) * Real.log (p i / q i)
  let b : ι → ι → ℝ := fun i j =>
    w i j * (p i / q i - p j / q j) * Real.log (p j / q j)
  have hswap : (∑ i, ∑ j, a i j) = ∑ i, ∑ j, b i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by dsimp [a, b]; rw [hs j i]
  have hpair : (∑ i, ∑ j, a i j) + (∑ i, ∑ j, b i j) =
      -(∑ i, ∑ j, w i j * (p i / q i - p j / q j) *
          (Real.log (p i / q i) - Real.log (p j / q j))) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by dsimp [a, b]; ring
  unfold reversibleFlux entropyProduction
  simp_rw [Finset.sum_mul]
  change (∑ i, ∑ j, a i j) = _
  linarith

/-- The affine curve through p with reversible velocity has an exact
relative entropy derivative at time zero. Only positive p and q are
used for the derivative of the logarithm; no semigroup is assumed. -/
lemma hasDerivAt_relativeEntropy_reversible (p q : ι → ℝ)
    (w : ι → ι → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hs : ∀ i j, w i j = w j i) :
    HasDerivAt (fun t : ℝ => ∑ i,
      (p i + t * reversibleFlux p q w i) *
        Real.log ((p i + t * reversibleFlux p q w i) / q i))
      (-entropyProduction p q w) 0 := by
  let v := reversibleFlux p q w
  have hd (i : ι) : HasDerivAt (fun t : ℝ =>
      (p i + t * v i) * Real.log ((p i + t * v i) / q i))
      (v i * Real.log (p i / q i) + v i) 0 := by
    have ha : HasDerivAt (fun t : ℝ => p i + t * v i) (v i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (p i)
    have hl : HasDerivAt (fun t : ℝ => Real.log ((p i + t * v i) / q i))
        (v i / p i) 0 := by
      have ht := (ha.div_const (q i)).log (by simp [(hp i).ne', (hq i).ne'])
      convert ht using 1
      simp only [zero_mul, add_zero]
      field_simp [(hp i).ne', (hq i).ne']
    convert ha.mul hl using 1
    simp only [zero_mul, add_zero]
    field_simp [(hp i).ne']
  have hsum : HasDerivAt (fun t : ℝ => ∑ i,
      (p i + t * v i) * Real.log ((p i + t * v i) / q i))
      (∑ i, (v i * Real.log (p i / q i) + v i)) 0 :=
    HasDerivAt.fun_sum fun i _ => hd i
  rw [Finset.sum_add_distrib, show (∑ i, v i) = 0 from
    sum_reversibleFlux_eq_zero p q w hs, add_zero,
    show (∑ i, v i * Real.log (p i / q i)) = -entropyProduction p q w from
      sum_reversibleFlux_mul_log_eq_neg_production p q w hs] at hsum
  exact hsum

/-! ## C. Canonical ensemble interpretation -/

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι]
  (kB : BoltzmannConstant) (𝓒 : CanonicalEnsemble ι) [𝓒.IsFinite]

/-- The logarithmic ratio expression equals the variational relative
entropy against the actual canonical q. -/
lemma canonicalRelativeEntropy_eq_sum_log_ratio (T : Temperature) (p : ι → ℝ)
    (hp : ∀ i, 0 < p i) :
    𝓒.canonicalRelativeEntropy kB T p =
      ∑ i, p i * Real.log (p i / 𝓒.probability kB T i) := by
  unfold canonicalRelativeEntropy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_div (hp i).ne' (probability_pos kB 𝓒 T i).ne']
  ring

end CanonicalEnsemble
