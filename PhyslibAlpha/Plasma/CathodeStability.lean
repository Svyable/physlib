/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.BoundaryReflection
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Stability of a reduced virtual cathode position model
The steady branch capacities define a restoring force for a damped position equation.

## i. Overview

Normalize the physical position by the gap and each side's capacity by the
equilibrium transmitted current. With fixed current ratios, the normalized
capacities are p²/x² and (1-p)²/(1-x)². Here p is the steady position.
The additional dynamical hypothesis is unit damping and acceleration driven by
left minus right capacity plus an external load. This is a reduced model.
No kinetic evolution or existence of global solutions is assumed in the steady theory.

## ii. Key results

* `target_eq` connects the equilibrium to the joined steady solution.
* `restoring` gives a nonlinear coercive bound.
* `decay` controls the position and velocity on the entire interval of a solution.

## iii. Table of contents

- A. Capacity imbalance
- B. Energy estimates
- C. Dynamics

## iv. References

The normalized capacities use the fixed-gap law of TwoStream.
-/

@[expose] public section
noncomputable section
namespace TwoStream.VirtualCathode.Stability
open Set Real

/-! ## A. Capacity imbalance -/

/-- Equilibrium distance from the left boundary in units of gap length. -/
def target (s : Shape) := (s.left.length s.l / s.q) / s.span

lemma interior (s : Shape) : target s ∈ Ioo (0:ℝ) 1 := by
  have h := div_pos (s.left.length_pos s.hl) (one_pos.trans_le s.hq)
  exact ⟨div_pos h s.span_pos, (div_lt_one s.span_pos).mpr
    (lt_add_of_pos_right _ (s.right.length_pos s.hu))⟩

variable {s : Shape} {k d : ℝ} {X a Y b : ℝ → ℝ}

lemma target_eq (h : Joined s k d X a Y b) : target s = X s.l / d := by
  rw [target, ← h.location.1, ← h.exact, mul_div_mul_left _ _ h.right.amplitude.ne']

/-- Right capacity minus left capacity, in units of the equilibrium current. -/
def imbalance (p x : ℝ) := ((1-p)/(1-x))^2 - (p/x)^2

/-- Recover the force from the actual fixed-gap current ceilings. -/
lemma capacities (h : Joined s k d X a Y b) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    k^2 * imbalance (target s) x =
      (s.right.length s.u / (d*(1-x)))^2 -
      (s.left.length s.l / (s.q*(d*x)))^2 := by
  have hd := h.location.2.2.1.trans h.location.2.2.2
  have hq := one_pos.trans_le s.hq
  have h1 := sub_pos.mpr hx.2
  have h0 := hx.1
  have l := (eq_div_iff hq.ne').mp h.location.1
  have r : s.right.length s.u = k*(d-X s.l) := by
    rw [← h.gap, add_sub_cancel_left, h.location.2.1]
  rw [imbalance, target_eq h, ← l, r]
  field_simp

/-- Potential chosen to vanish at the joined solution. -/
def potential (p x : ℝ) := p^2/x + (1-p)^2/(1-x) - 1

variable {x p v : ℝ}

lemma exactPotential (p : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    potential p x * (x*(1-x)) = (x-p)^2 := by
  have h1 := sub_pos.mpr hx.2
  have h0 := hx.1
  unfold potential
  field_simp
  ring

lemma coercive (p : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    4*(x-p)^2 ≤ potential p x := by
  have h := mul_pos hx.1 (sub_pos.mpr hx.2)
  have e := exactPotential p hx
  have hn := (mul_nonneg_iff_of_pos_right h).mp (e.symm ▸ sq_nonneg (x-p) :
    0 ≤ potential p x * (x*(1-x)))
  nlinarith [mul_nonneg hn (sq_nonneg (2*x-1))]

/-- The restoring force controls the potential even near either wall. -/
lemma restoring (hp : p ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    potential p x ≤ (x-p)*imbalance p x := by
  have h1 := sub_pos.mpr hx.2
  have h0 := hx.1
  have e : (x-p)*imbalance p x - potential p x =
      (x-p)^2 * (p/x^2 + (1-p)/(1-x)^2) := by
    unfold imbalance potential
    field_simp
    ring
  apply sub_nonneg.mp
  rw [e]
  exact mul_nonneg (sq_nonneg _) (add_nonneg
    (div_nonneg hp.1.le (sq_nonneg _)) (div_nonneg (sub_nonneg.mpr hp.2.le) (sq_nonneg _)))

lemma equilibrium (hp : p ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    imbalance p x = 0 ↔ x = p := by
  constructor
  · intro e
    have h := restoring hp hx
    rw [e, mul_zero] at h
    nlinarith [coercive p hx]
  · rintro rfl
    rw [imbalance, div_self (sub_pos.mpr hp.2).ne', div_self hp.1.ne', sub_self]

/-! ## B. Energy estimates -/

/-- Modified mechanical energy with a position-velocity cross term. -/
def energy (p x v : ℝ) := potential p x + v^2/4 + (v + (x-p))^2/4

lemma lower (p v : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    4*(x-p)^2 + v^2/4 ≤ energy p x v := by
  unfold energy
  linarith [coercive p hx, sq_nonneg (v+(x-p))]

lemma upper (p v : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    energy p x v ≤ 2*potential p x + v^2 := by
  unfold energy
  nlinarith [coercive p hx, sq_nonneg (v-(x-p)), sq_nonneg (x-p)]

lemma grad (p : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (potential p) (imbalance p x) x := by
  have h0 := hx.1
  have h1 := sub_pos.mpr hx.2
  have l := (hasDerivAt_const x (p^2)).div (hasDerivAt_id' x) h0.ne'
  have r := (hasDerivAt_const x ((1-p)^2)).div ((hasDerivAt_id' x).const_sub 1) h1.ne'
  unfold potential imbalance
  convert (l.fun_add r).sub_const 1 using 1
  rw [div_pow, div_pow]
  ring

/-! ## C. Dynamics -/

/-- A trajectory in normalized time with a bounded additive force.
The model is an additional hypothesis, independent of the static field law. -/
structure Motion (p T : ℝ) (q w f : ℝ → ℝ) : Prop where
  inside : ∀ t ∈ Icc 0 T, q t ∈ Ioo (0:ℝ) 1
  dq : ∀ t ∈ Icc 0 T, HasDerivAt q (w t) t
  dw : ∀ t ∈ Icc 0 T, HasDerivAt w (-w t - imbalance p (q t) + f t) t

variable {T : ℝ} {q w f : ℝ → ℝ}

lemma Motion.rate (h : Motion p T q w f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun u => energy p (q u) (w u))
      (-(w t)^2/2 - (q t-p)*imbalance p (q t)/2 + (w t+(q t-p)/2)*f t) t := by
  have dq := h.dq t ht
  have dw := h.dw t ht
  have g := (grad p (h.inside t ht)).comp t dq
  unfold energy
  convert (g.fun_add ((dw.pow 2).div_const 4)).fun_add
    (((dw.fun_add (dq.sub_const p)).pow 2).div_const 4) using 1
  · rfl
  · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring

/-- Differential inequality valid throughout the open gap. -/
lemma dissipation (hp : p ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) (v F : ℝ) :
    -v^2/2 - (x-p)*imbalance p x/2 + (v+(x-p)/2)*F + energy p x v / 3 ≤
      5/4*F^2 := by
  unfold energy
  nlinarith [restoring hp hx, coercive p hx, sq_nonneg (v-(x-p)),
    sq_nonneg (v-2*F), sq_nonneg (x-p-F), sq_nonneg (x-p)]

/-- Multiply by the exponential integrating factor and compare endpoint values. -/
lemma comparison {E D : ℝ → ℝ} {C : ℝ} (ht : 0 < T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt E (D t) t)
    (bound : ∀ t ∈ Icc 0 T, D t + E t/3 ≤ C/3) :
    E T ≤ C + (E 0-C) * exp (-(T/3)) := by
  let G := fun t => (E t-C) * exp (t/3)
  let R := fun t => D t * exp (t/3) + (E t-C) * (exp (t/3) * (1/3))
  have h (t : ℝ) (hmem : t ∈ Icc 0 T) : HasDerivAt G (R t) t :=
    ((hd t hmem).sub_const C).mul (((hasDerivAt_id' t).div_const 3).exp)
  obtain ⟨u, hu, he⟩ := exists_hasDerivAt_eq_slope G R ht
    (fun t hm => (h t hm).continuousAt.continuousWithinAt)
    (fun t hm => h t (Ioo_subset_Icc_self hm))
  have hn : R u ≤ 0 := by
    unfold R
    linarith [mul_le_mul_of_nonneg_right (bound u (Ioo_subset_Icc_self hu)) (exp_pos (u/3)).le]
  rw [he, sub_zero, div_nonpos_iff] at hn
  have e := hn.resolve_left (fun z => ht.not_ge z.2)
  have eq : G 0 = E 0 - C := by simp [G]
  rw [exp_neg, ← div_eq_mul_inv, ← sub_le_iff_le_add', le_div_iff₀ (exp_pos _)]
  exact (sub_nonpos.mp e.1).trans_eq eq

/-- Exponential attraction to a disturbance-dependent energy bound. -/
lemma Motion.robust (h : Motion p T q w f) (hp : p ∈ Ioo (0:ℝ) 1) (ht : 0 < T)
    {ε : ℝ} (load : ∀ t ∈ Icc 0 T, |f t| ≤ ε) :
    energy p (q T) (w T) ≤ 15/4*ε^2 +
      (energy p (q 0) (w 0) - 15/4*ε^2) * exp (-(T/3)) := by
  apply comparison (E := fun t => energy p (q t) (w t))
    (D := fun t => -(w t)^2/2 - (q t-p)*imbalance p (q t)/2 +
      (w t+(q t-p)/2)*f t) ht (fun _ hm => h.rate hm)
  intro t hm
  have e := pow_le_pow_left₀ (abs_nonneg _) (load t hm) 2
  rw [sq_abs] at e
  linarith [dissipation hp (h.inside t hm) (w t) (f t)]

/-- Unforced motion towards the position selected by the two branch capacities. -/
lemma decay (s : Shape) (ht : 0 < T) (h : Motion (target s) T q w (fun _ => 0)) :
    4*(q T-target s)^2 + (w T)^2/4 ≤
      energy (target s) (q 0) (w 0) * exp (-(T/3)) := by
  have r := h.robust (interior s) ht (ε := 0) (by simp)
  apply (lower _ _ (h.inside T ⟨ht.le, le_rfl⟩)).trans
  simpa using r

/-- A bounded energy level excludes contact with either boundary. -/
lemma clearance (p v : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    p^2 ≤ (energy p x v + 1)*x ∧
    (1-p)^2 ≤ (energy p x v + 1)*(1-x) := by
  have h1 := sub_pos.mpr hx.2
  have h0 := hx.1
  have e : p^2/x + (1-p)^2/(1-x) ≤ energy p x v + 1 := by
    unfold energy potential
    linarith [sq_nonneg v, sq_nonneg (v+(x-p))]
  exact ⟨(div_le_iff₀ h0).mp ((le_add_of_nonneg_right
    (div_nonneg (sq_nonneg _) h1.le)).trans e), (div_le_iff₀ h1).mp
    ((le_add_of_nonneg_left (div_nonneg (sq_nonneg _) h0.le)).trans e)⟩

end TwoStream.VirtualCathode.Stability
