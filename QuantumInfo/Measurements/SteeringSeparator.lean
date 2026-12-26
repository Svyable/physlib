/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.SteeringNoiseWitness

/-!
# Integer separation witnesses for response patterns

A finite certificate forces the occurrence of at least one pattern from a specified list.

## i. Overview

A score is affine in each response bias. Round a bias to zero or to its
signed endpoint, whichever increases the score. An integer check on the
27 resulting nodes bounds every score above the target unless the original
label has an allowed pattern. At each zero coordinate we test both adjacent signs.

## ii. Key results

- `Steering.endpoint_gain` rounds a bias while keeping its sign or erasing it.
- `Steering.separator_sound` transfers the finite checks to continuous responses.

## iii. Table of contents

- A. Scores and nodes
- B. Finite tests
- C. Continuous responses

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace Steering

/-! ## A. Scores and nodes -/

/-- Three Bloch coefficients and an offset for one setting. -/
structure ProbeRow where
  x : ℤ
  y : ℤ
  z : ℤ
  b : ℤ

/-- Three rows giving a score for each hidden label. -/
structure Separator where
  r : ProbeRow
  s : ProbeRow
  t : ProbeRow

/-- Value against a normalized hidden state in Bloch coordinates. -/
def rowGain (a : ProbeRow) (x y z : ℝ) : ℝ := a.x * x + a.y * y + a.z * z - a.b

/-- Score at one label with response biases `r,s,t`. -/
def localGain (D : Separator) (r s t x y z : ℝ) : ℝ :=
  r * rowGain D.r x y z + s * rowGain D.s x y z + t * rowGain D.t x y z

/-- Binary sign pattern of a label, assigning ties to the negative side. -/
def patternId (r s t : ℝ) : ℕ :=
  (if 0 < r then 4 else 0) + (if 0 < s then 2 else 0) + (if 0 < t then 1 else 0)

/-- The three possible rounded values. -/
def tip (i : Fin 3) : ℤ := (i.val : ℤ) - 1

lemma endpoint_gain {r : ℝ} (hr : r ^ 2 ≤ 1) (a : ℝ) :
    ∃ i, r * a ≤ (tip i : ℝ) * a ∧ (tip i ≠ 0 → (0 < r ↔ 0 < tip i)) := by
  have hl : -1 ≤ r := by linarith [sq_nonneg (r + 1)]
  have hu : r ≤ 1 := by linarith [sq_nonneg (r - 1)]
  rcases le_or_gt (r * a) 0 with h | h
  · exact ⟨1, by norm_num [tip]; exact h⟩
  rcases (mul_pos_iff.mp h) with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · refine ⟨2, ?_, ?_⟩
    · simpa [tip] using mul_le_mul_of_nonneg_right hu hq.le
    · norm_num [tip, hp]
  · refine ⟨0, ?_, ?_⟩
    · simpa [tip] using mul_le_mul_of_nonpos_right hl hq.le
    · norm_num [tip, not_lt.mpr hp.le]

/-! ## B. Finite tests -/

/-- Integer linear combination of all rows at a ternary response node. -/
def atTips (D : Separator) (i j k : Fin 3) (f : ProbeRow → ℤ) : ℤ :=
  tip i * f D.r + tip j * f D.s + tip k * f D.t

/-- The Euclidean ball bound for the score, with its sign checked before squaring. -/
def nodeSafe (D : Separator) (i j k : Fin 3) : Prop :=
  0 ≤ 100005 + atTips D i j k ProbeRow.b ∧
    (atTips D i j k ProbeRow.x) ^ 2 + (atTips D i j k ProbeRow.y) ^ 2 +
      (atTips D i j k ProbeRow.z) ^ 2 ≤ (100005 + atTips D i j k ProbeRow.b) ^ 2

set_option synthInstance.maxSize 4096 in
/-- Check all sign completions of a node, including ties in any subset of coordinates. -/
def allowedSigns (L : List ℕ) (i j k : Fin 3) : Bool :=
  decide (∀ a b c : Fin 2, (tip i ≠ 0 → (a = 1 ↔ 0 < tip i)) →
    (tip j ≠ 0 → (b = 1 ↔ 0 < tip j)) → (tip k ≠ 0 → (c = 1 ↔ 0 < tip k)) →
    ((if a = 1 then 4 else 0) + (if b = 1 then 2 else 0) + (if c = 1 then 1 else 0) : ℕ) ∈ L)

/-- A node over budget forces all patterns compatible with its nonzero entries. -/
def Separates (D : Separator) (L : List ℕ) : Prop :=
  ∀ i j k : Fin 3, nodeSafe D i j k ∨ allowedSigns L i j k = true

lemma ball_score {x y z a b c w : ℝ} (h : x^2 + y^2 + z^2 ≤ 1) (hw : 0 ≤ w)
    (he : a^2 + b^2 + c^2 ≤ w^2) : a*x + b*y + c*z ≤ w := by
  have hs : (a*x + b*y + c*z)^2 ≤ w^2 := by
    calc
      _ ≤ (a^2 + b^2 + c^2) * (x^2 + y^2 + z^2) := by
        linarith only [sq_nonneg (a*y-b*x), sq_nonneg (a*z-c*x), sq_nonneg (b*z-c*y)]
      _ ≤ a^2 + b^2 + c^2 := mul_le_of_le_one_right (by positivity) h
      _ ≤ _ := he
  exact (le_abs_self _).trans ((sq_le_sq.mp hs).trans_eq (abs_of_nonneg hw))

lemma node_score {D : Separator} {i j k : Fin 3} (hs : nodeSafe D i j k)
    {x y z : ℝ} (hb : x^2 + y^2 + z^2 ≤ 1) :
    localGain D (tip i) (tip j) (tip k) x y z ≤ 100005 := by
  have hw : (0 : ℝ) ≤ 100005 + (atTips D i j k ProbeRow.b : ℝ) := by exact_mod_cast hs.1
  have he : (atTips D i j k ProbeRow.x : ℝ)^2 + (atTips D i j k ProbeRow.y : ℝ)^2 +
      (atTips D i j k ProbeRow.z : ℝ)^2 ≤ (100005 + (atTips D i j k ProbeRow.b : ℝ))^2 := by
    exact_mod_cast hs.2
  have h := ball_score hb hw he
  unfold localGain rowGain
  unfold atTips at h
  push_cast at h
  linarith only [h]

/-! ## C. Continuous responses -/

set_option synthInstance.maxSize 4096 in
lemma separator_sound {D : Separator} {L : List ℕ} (hs : Separates D L)
    {r s t x y z : ℝ} (hr : r ^ 2 ≤ 1) (hs' : s ^ 2 ≤ 1) (ht : t ^ 2 ≤ 1)
    (hb : x^2 + y^2 + z^2 ≤ 1) (hg : 100005 < localGain D r s t x y z) :
    patternId r s t ∈ L := by
  obtain ⟨i, hi, ei⟩ := endpoint_gain hr (rowGain D.r x y z)
  obtain ⟨j, hj, ej⟩ := endpoint_gain hs' (rowGain D.s x y z)
  obtain ⟨k, hk, ek⟩ := endpoint_gain ht (rowGain D.t x y z)
  rcases hs i j k with h | h
  · exact (hg.not_ge ((add_le_add (add_le_add hi hj) hk).trans (node_score h hb))).elim
  · let bit (a : ℝ) : Fin 2 := if 0 < a then 1 else 0
    have he (a : ℝ) : bit a = 1 ↔ 0 < a := by simp [bit]
    unfold allowedSigns at h
    have hh := of_decide_eq_true h (bit r) (bit s) (bit t)
      (fun hi => (he r).trans (ei hi)) (fun hj => (he s).trans (ej hj))
      (fun hk => (he t).trans (ek hk))
    simpa only [patternId, he] using hh

end Steering
