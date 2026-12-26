/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import QuantumInfo.Measurements.RadicalPairSensing

/-!
# Spin-selective loss and dephasing in a radical pair

Two reaction rates and pure dephasing determine the yield of a coherent two-state sector.

## i. Overview

The reduced singlet and zero-projection triplet have a real off-diagonal
Hamiltonian entry of half the angular frequency difference. Spin-selective
loss damps the off-diagonal element at half the sum of reaction rates.
Additional pure dephasing acts only on coherence. The real part of the
coherence decouples and starts at zero. Time extends to the real line for
differentiation, with physical evolution for nonnegative times.

## ii. Key results

- `Rates.exists_evolution` constructs a global solution by operator exponentiation.
- `Rates.energy_bound` proves exponential decay independently of the splitting.
- `Rates.yield_limit` computes the triplet yield from the time evolution.
- `Rates.coherent` recovers the equal-rate formula when extra dephasing vanishes.

## iii. Table of contents

- A. Spin-selective dynamics
- B. Decay
- C. Integrated yield

## iv. References

The reduced equations are explicit model assumptions. For context on spin-selective
loss see Haberkorn, "Density matrix description of spin-selective radical pair reactions"
(1976). The equal-rate comparison uses `QuantumInfo.Measurements.RadicalPair`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.RadicalPair

/-! ## A. Spin-selective dynamics -/

/-- Singlet and triplet recombination rates and extra pure dephasing rate. -/
structure Rates where
  s : ℝ
  t : ℝ
  γ : ℝ
  hs : 0 < s
  ht : 0 < t
  hγ : 0 ≤ γ

namespace Rates

open Filter

variable (r : Rates)

/-- Loss of coherence includes half the sum of the two population losses. -/
def damping : ℝ := (r.s + r.t) / 2 + r.γ

lemma damping_pos : 0 < r.damping :=
  add_pos_of_pos_of_nonneg (half_pos (add_pos r.hs r.ht)) r.hγ

/-- Singlet-born evolution at signed splitting `w`. The populations are `a,b`,
the imaginary singlet-triplet coherence is `y`, and `p` counts triplet product. -/
structure Evolution (w : ℝ) (a b y p : ℝ → ℝ) : Prop where
  init : a 0 = 1 ∧ b 0 = 0 ∧ y 0 = 0 ∧ p 0 = 0
  da : ∀ x, HasDerivAt a (-r.s * a x - w * y x) x
  db : ∀ x, HasDerivAt b (-r.t * b x + w * y x) x
  dy : ∀ x, HasDerivAt y (w / 2 * (a x - b x) - r.damping * y x) x
  dp : ∀ x, HasDerivAt p (r.t * b x) x

/-- Linear generator on the populations, coherence and product. -/
def generator (w : ℝ) : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ × ℝ) where
  toFun z := (-r.s * z.1 - w * z.2.2.1, -r.t * z.2.1 + w * z.2.2.1,
    w / 2 * (z.1 - z.2.1) - r.damping * z.2.2.1, r.t * z.2.1)
  map_add' u v := by ext <;> simp <;> ring
  map_smul' c u := by ext <;> simp <;> ring
  cont := by fun_prop

/-- The exponential of the generator supplies a global solution for every splitting. -/
lemma exists_evolution (w : ℝ) : ∃ a b y p, r.Evolution w a b y p := by
  let z : ℝ × ℝ × ℝ × ℝ := (1, 0, 0, 0)
  let f := fun x : ℝ ↦ NormedSpace.exp (x • r.generator w) z
  have h0 : f 0 = z := by simp [f]
  have hf (x) : HasDerivAt f (r.generator w (f x)) x := by
    have h := (hasDerivAt_exp_smul_const' (r.generator w) x).clm_apply (hasDerivAt_const x z)
    simpa only [map_zero, add_zero, mul_apply_eq_comp] using h
  have proj (L : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ) (x : ℝ) :
      HasDerivAt (fun u ↦ L (f u)) (L (r.generator w (f x))) x := by
    simpa only [zero_apply, zero_add] using
      (hasDerivAt_const x L).clm_apply (hf x)
  open ContinuousLinearMap in
    exact ⟨fun x ↦ (f x).1, fun x ↦ (f x).2.1, fun x ↦ (f x).2.2.1, fun x ↦ (f x).2.2.2,
      by simp [h0, z], proj (fst ℝ _ _), proj ((fst ℝ _ _).comp (snd ℝ _ _)),
      proj ((fst ℝ _ _).comp ((snd ℝ _ _).comp (snd ℝ _ _))),
      proj ((snd ℝ _ _).comp ((snd ℝ _ _).comp (snd ℝ _ _)))⟩

/-! ## B. Decay -/

variable {r} {w : ℝ} {a b y p : ℝ → ℝ}

/-- The mixing terms cancel in the squared norm. After exponential rescaling
the remaining derivative is nonpositive even for unequal rates. -/
lemma energy_bound (h : r.Evolution w a b y p) {x : ℝ} (hx : 0 ≤ x) :
    a x ^ 2 + b x ^ 2 + 2 * y x ^ 2 ≤ Real.exp (-(2 * min r.s r.t * x)) := by
  let m := min r.s r.t
  let f := fun u ↦ (a u ^ 2 + b u ^ 2 + 2 * y u ^ 2) * Real.exp (2 * m * u)
  have hd (u) : HasDerivAt f ((2 * (m - r.s) * a u ^ 2 + 2 * (m - r.t) * b u ^ 2 +
      4 * (m - r.damping) * y u ^ 2) * Real.exp (2 * m * u)) u := by
    have he := ((hasDerivAt_id' u).const_mul (2 * m)).exp
    have hq := (((h.da u).pow 2).add ((h.db u).pow 2)).add (((h.dy u).pow 2).const_mul 2)
    apply (hq.mul he).congr_deriv
    simp only [Pi.add_apply, Pi.pow_apply]
    ring
  have hs : m ≤ r.s := min_le_left _ _
  have ht : m ≤ r.t := min_le_right _ _
  have hy : m ≤ r.damping := by
    unfold damping
    linarith only [hs, ht, r.hγ]
  have hn (c z : ℝ) (hc : 0 ≤ c) {k : ℝ} (hk : m ≤ k) : c * (m - k) * z ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr hk))
      (sq_nonneg _)
  have hmono : Antitone f := antitone_of_hasDerivAt_nonpos hd fun u ↦
    mul_nonpos_of_nonpos_of_nonneg (add_nonpos
      (add_nonpos (hn 2 _ (by norm_num) hs) (hn 2 _ (by norm_num) ht))
      (hn 4 _ (by norm_num) hy)) (Real.exp_pos _).le
  have h0 : f 0 = 1 := by simp [f, h.init.1, h.init.2.1, h.init.2.2.1]
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  exact (hmono hx).trans_eq h0

/-- All three unrecombined components vanish without an endpoint hypothesis. -/
lemma decay (h : r.Evolution w a b y p) :
    Tendsto a atTop (nhds 0) ∧ Tendsto b atTop (nhds 0) ∧ Tendsto y atTop (nhds 0) := by
  have hm : 0 < 2 * min r.s r.t := mul_pos (by norm_num) (lt_min r.hs r.ht)
  have he : Tendsto (fun x ↦ Real.exp (-(2 * min r.s r.t * x))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hm)
  have aux (f : ℝ → ℝ) (hf : ∀ x, f x ^ 2 ≤ a x ^ 2 + b x ^ 2 + 2 * y x ^ 2) :
      Tendsto f atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hh := he.sqrt
    rw [Real.sqrt_zero] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.norm_eq_abs]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact (hf x).trans (energy_bound h hx))
  exact ⟨aux a (fun x ↦ by nlinarith [sq_nonneg (b x), sq_nonneg (y x)]),
    aux b (fun x ↦ by nlinarith [sq_nonneg (a x), sq_nonneg (y x)]),
    aux y (fun x ↦ by nlinarith [sq_nonneg (a x), sq_nonneg (b x), sq_nonneg (y x)])⟩

/-! ## C. Integrated yield -/

variable (r)

/-- Denominator of the triplet yield. -/
def scale (w : ℝ) : ℝ := 2 * r.s * r.t * r.damping + (r.s + r.t) * w ^ 2

lemma scale_pos (w : ℝ) : 0 < r.scale w :=
  add_pos_of_pos_of_nonneg (mul_pos (mul_pos (mul_pos (by norm_num) r.hs) r.ht) r.damping_pos)
    (mul_nonneg (add_pos r.hs r.ht).le (sq_nonneg _))

/-- Ultimate triplet product probability at signed splitting `w`. -/
def triplet (w : ℝ) : Prob :=
  ⟨r.t * w ^ 2 / r.scale w, div_nonneg (mul_nonneg r.ht.le (sq_nonneg _)) (r.scale_pos w).le,
    (div_le_one (r.scale_pos w)).mpr (by
      unfold scale
      linarith only [mul_nonneg r.hs.le (sq_nonneg w),
        mul_pos (mul_pos r.hs r.ht) r.damping_pos])⟩

variable {r}

/-- A conserved combination of populations, coherence and product determines
the remaining triplet yield at every finite time. -/
lemma balance (h : r.Evolution w a b y p) (x : ℝ) :
    r.scale w * p x + r.t * w ^ 2 * a x +
      (r.t * w ^ 2 + 2 * r.s * r.t * r.damping) * b x + 2 * r.s * r.t * w * y x =
      r.t * w ^ 2 := by
  let f := fun u ↦ r.scale w * p u + r.t * w ^ 2 * a u +
    (r.t * w ^ 2 + 2 * r.s * r.t * r.damping) * b u + 2 * r.s * r.t * w * y u
  have hf (u) : HasDerivAt f 0 u := by
    have hp := (h.dp u).const_mul (r.scale w)
    have ha := (h.da u).const_mul (r.t * w ^ 2)
    have hb := (h.db u).const_mul (r.t * w ^ 2 + 2 * r.s * r.t * r.damping)
    have hy := (h.dy u).const_mul (2 * r.s * r.t * w)
    apply (((hp.add ha).add hb).add hy).congr_deriv
    unfold scale
    ring
  have hc := is_const_of_deriv_eq_zero (fun u ↦ (hf u).differentiableAt)
    (fun u ↦ (hf u).deriv) x 0
  exact hc.trans (by simp [f, h.init.1, h.init.2.1, h.init.2.2.1, h.init.2.2.2])

/-- Every solution tends to the same triplet yield, with no assumption about
the endpoint or the integral of the coherence. -/
lemma yield_limit (h : r.Evolution w a b y p) :
    Tendsto p atTop (nhds (r.triplet w : ℝ)) := by
  obtain ⟨ha, hb, hy⟩ := decay h
  have u := (ha.const_mul (r.t * w ^ 2)).add
    (hb.const_mul (r.t * w ^ 2 + 2 * r.s * r.t * r.damping))
  have v := u.add (hy.const_mul (2 * r.s * r.t * w))
  have e := ((tendsto_const_nhds (x := r.t * w ^ 2)).sub v).div_const (r.scale w)
  simp only [mul_zero, add_zero, sub_zero] at e
  apply e.congr
  intro x
  rw [div_eq_iff (r.scale_pos w).ne']
  linarith only [balance h x]

/-- The coherent equal-rate limit agrees exactly with the earlier two-state model. -/
lemma coherent (q : RadicalPair) (w : ℝ) :
    (Rates.mk q.rate q.rate 0 q.positive q.positive le_rfl).triplet w = q.fraction w := by
  apply Subtype.ext
  simp only [triplet, fraction, scale, damping]
  rw [show 2 * q.rate * q.rate * ((q.rate + q.rate) / 2 + 0) + (q.rate + q.rate) * w ^ 2 =
    q.rate * (2 * (q.rate ^ 2 + w ^ 2)) by ring, mul_div_mul_left _ _ q.positive.ne']

end Rates

end GuessTrial.RadicalPair

end
