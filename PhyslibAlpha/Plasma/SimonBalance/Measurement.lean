/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Plasma.SimonBalance
import Mathlib.Tactic.Linarith

/-!

# Inferring wall response from an interval of radial losses

A finite upper bound on the wall response exists only when the measurement excludes saturation.

## i. Overview

Assume that ions have the larger free side loss and that both species have passive
responses. Write `D = i₀ - e₀` for the free imbalance. An experiment bounds the observed
ion excess at the side wall between `l` and `u`. For `0 ≤ l ≤ u < D`, inversion gives
the entire closed interval of compatible end responses. Every point in the interval has
a realization with nonnegative losses at both surfaces.

As the wall response increases, the measured gap approaches `D`. If the measurement
interval includes `D` and starts strictly below it, no finite upper bound on the
response follows. The proof constructs a compatible response above any proposed bound.

## ii. Key results

- `compatible_iff` gives exact uncertainty bounds below saturation.
- `unbounded_of_saturation` constructs arbitrarily large compatible responses.

## iii. Table of contents

- A. Measurements below saturation
- B. The saturation boundary

## iv. References

* Y. Raitses, Magnetically-enhanced Plasma Sources for Materials Processing Applications,
  [slide 20](https://gss.pppl.gov/2025/Lecture_Raitses_FIN.pdf#page=20), for the current path.
  [ref: raitses2025sources]
-/

@[expose] public section

namespace Plasma.SimonBalance

/-!

## A. Measurements below saturation

-/

/-- A passive end response admits nonnegative losses with a radial gap in the measured interval. -/
def Compatible (i₀ e₀ a b κ l u : ℝ) : Prop :=
  0 ≤ κ ∧ ∃ V L, SimonBalance i₀ e₀ a b κ V L ∧ 0 ≤ L.ionSide ∧ 0 ≤ L.electronSide ∧
    0 ≤ L.ionEnd ∧ 0 ≤ L.electronEnd ∧
    l ≤ L.ionSide - L.electronSide ∧ L.ionSide - L.electronSide ≤ u

variable {i₀ e₀ a b κ l u V : ℝ} {L : WallLoss}

/-- The lower measurement endpoint gives a lower bound on the end response. -/
lemma le_side_gap_iff (h : SimonBalance i₀ e₀ a b κ V L) (hd : 0 < a + b + κ)
    (hl : l < i₀ - e₀) :
    l ≤ L.ionSide - L.electronSide ↔ (a + b) * l / (i₀ - e₀ - l) ≤ κ := by
  rw [h.side_gap hd, le_div_iff₀ hd, div_le_iff₀ (sub_pos.mpr hl)]
  constructor <;> intro ht <;> linarith only [ht]

/-- The upper measurement endpoint gives a finite upper bound below the free imbalance. -/
lemma side_gap_le_iff (h : SimonBalance i₀ e₀ a b κ V L) (hd : 0 < a + b + κ)
    (hu : u < i₀ - e₀) :
    L.ionSide - L.electronSide ≤ u ↔ κ ≤ (a + b) * u / (i₀ - e₀ - u) := by
  rw [h.side_gap hd, div_le_iff₀ hd, le_div_iff₀ (sub_pos.mpr hu)]
  constructor <;> intro ht <;> linarith only [ht]

/-- The inferred interval is exact, including realizability at both endpoints. -/
lemma compatible_iff (he : 0 ≤ e₀) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a + b)
    (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u < i₀ - e₀) :
    Compatible i₀ e₀ a b κ l u ↔
      (a + b) * l / (i₀ - e₀ - l) ≤ κ ∧ κ ≤ (a + b) * u / (i₀ - e₀ - u) := by
  have hlt := hlu.trans_lt hu
  constructor
  · rintro ⟨hk, V, L, h, _, _, _, _, hlo, hhi⟩
    have hd := add_pos_of_pos_of_nonneg hs hk
    exact ⟨(h.le_side_gap_iff hd hlt).mp hlo, (h.side_gap_le_iff hd hu).mp hhi⟩
  · rintro ⟨hlo, hhi⟩
    have hk := (div_nonneg (mul_nonneg hs.le hl) (sub_nonneg.mpr hlt.le)).trans hlo
    have hd := add_pos_of_pos_of_nonneg hs hk
    obtain ⟨V, L, h, hi, hj, hp, hq⟩ := exists_nonneg (by linarith : 0 ≤ i₀) he ha hb hk hd
    exact ⟨hk, V, L, h, hi, hj, hp, hq, (h.le_side_gap_iff hd hlt).mpr hlo,
      (h.side_gap_le_iff hd hu).mpr hhi⟩

/-!

## B. The saturation boundary

-/

/-- No finite response attains the free imbalance when the side response is positive. -/
lemma side_gap_lt_free (h : SimonBalance i₀ e₀ a b κ V L) (hd : 0 < a + b + κ)
    (hs : 0 < a + b) (hi : e₀ < i₀) :
    L.ionSide - L.electronSide < i₀ - e₀ := by
  rw [h.side_gap hd, div_lt_iff₀ hd]
  linarith only [mul_pos hs (sub_pos.mpr hi)]

/-- An interval reaching saturation from below allows arbitrarily large end responses. -/
lemma unbounded_of_saturation (he : 0 ≤ e₀) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a + b)
    (hi : e₀ < i₀) (hl : l < i₀ - e₀) (hu : i₀ - e₀ ≤ u) (B : ℝ) :
    ∃ κ, B < κ ∧ Compatible i₀ e₀ a b κ l u := by
  let κ := max (max (B + 1) 0) ((a + b) * l / (i₀ - e₀ - l))
  have hk : 0 ≤ κ := (le_max_right _ _).trans (le_max_left _ _)
  have hd := add_pos_of_pos_of_nonneg hs hk
  obtain ⟨V, L, h, hi', hj, hp, hq⟩ := exists_nonneg (he.trans hi.le) he ha hb hk hd
  have hB : B + 1 ≤ κ := (le_max_left _ _).trans (le_max_left _ _)
  exact ⟨κ, by linarith, hk, V, L, h, hi', hj, hp, hq,
    (h.le_side_gap_iff hd hl).mpr (le_max_right _ _), (h.side_gap_lt_free hd hs hi).le.trans hu⟩

end Plasma.SimonBalance
