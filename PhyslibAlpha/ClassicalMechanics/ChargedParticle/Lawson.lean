/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module


public import PhyslibAlpha.ClassicalMechanics.ChargedParticle.ExportCeiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# A generalized Lawson criterion for net electrical export

At fixed density and temperature the funded operating points form an exact interval
in the density times confinement time product.

## i. Overview

Take a uniform plasma of fixed composition and volume. The input burn coefficients
refer to unit density. Heat capacity scales with density n, and deposited fusion
power and radiation scale with its square. The escape spectrum U, I is supplied
at the density under consideration. Its power is debited before current limitation.

Write W for stored energy per unit density and σ for fusion less radiation and
escape per density squared. The normalized allowance Q adds the deposited heater
power available at the electrical ceiling after reserving an export target X.
Both Q and σ have units of power per density squared. Here Q denotes an
allowance distinct from the conventional dimensionless fusion gain. W / Q
has units of density times time.

The exact test for exceeding X is σ ≤ W / (n τ) < Q. The lower confinement
threshold is open. When σ is positive, the fixed temperature would overheat
above W / σ in the absence of an extra heat sink. Equality there allows zero heating.

Use zero independent generation for a plasma-only comparison. The time τ covers
transport other than the explicit escape and radiation losses. For a sweep in n,
the current spectrum and the electrical allowance may themselves depend on n.

## ii. Key results

- `lawson_iff` tests export above any specified target.
- `positive_net_export_iff` specializes to plasma supply alone.
- `lawson_isGLB` proves sharpness by varying actual confinement times.

## iii. Table of contents

- A. Density scaling
- B. Confinement interval
- C. Positive export
- D. Greatest lower bound

## iv. References

* Dale M. Meade, Q, Break-even and the nτE Diagram for Transient Fusion Plasmas,
  [equation (2)](https://www.osti.gov/servlets/purl/4579#page=2).
  [ref: meade_transient_plasma] The converter and electrical criterion extend the balance.
-/

@[expose] public noncomputable section

namespace ClassicalMechanics.DirectConverter

/-!

## A. Density scaling

-/

/-- Scale the unit-density coefficients at fixed volume and composition. -/
def densityBurn (B : Burn) (n : ℝ) : Burn :=
  { B with
    capacity := n * B.capacity
    radiation := n ^ 2 * B.radiation
    fuel := n ^ 2 * B.fuel }

/-- Fusion less radiation and escape, divided by density squared. -/
def burnSurplus (B : Burn) (G n T : ℝ) : ℝ :=
  B.fuel * B.reactivity T - B.radiation * Real.sqrt T - G * T / n ^ 2

/-- Heat allowance per density squared after reserving X from generation Y. -/
def lawsonAllowance (B : Burn) (G n T Y X : ℝ) : ℝ :=
  burnSurplus B G n T + B.efficiency * (Y - X) / n ^ 2

variable (B : Burn) {n T dt : ℝ}

lemma cooling_density (G T : ℝ) (hn : 0 < n) :
    cooling (densityBurn B n) G T =
      n ^ 2 * (B.capacity * T / (n * B.confinement) - burnSurplus B G n T) := by
  have h : n ^ 2 * (B.capacity * T / (n * B.confinement)) =
      n * (B.capacity * T / B.confinement) := by
    rw [sq, mul_assoc, ← mul_div_assoc n, mul_div_mul_left _ _ hn.ne']
  rw [mul_sub, h, burnSurplus, mul_sub, mul_div_cancel₀ _ (pow_pos hn 2).ne']
  dsimp only [cooling, densityBurn]
  ring

/-!

## B. Confinement interval

-/

/-- An open lower threshold with an upper endpoint only for positive surplus.
The implication avoids dividing by a nonpositive surplus in the operating test. -/
def LawsonBand (W σ Q z : ℝ) : Prop := 0 < Q ∧ W / Q < z ∧ (0 < σ → z ≤ W / σ)

lemma lawson_band_iff {W σ Q z : ℝ} (hw : 0 < W) (hz : 0 < z) :
    LawsonBand W σ Q z ↔ σ ≤ W / z ∧ W / z < Q := by
  constructor
  · rintro ⟨hq, hl, hu⟩
    refine ⟨?_, (div_lt_iff₀' hz).mpr ((div_lt_iff₀ hq).mp hl)⟩
    by_cases hs : 0 < σ
    · exact (le_div_iff₀ hz).mpr ((le_div_iff₀' hs).mp (hu hs))
    · exact (not_lt.mp hs).trans (div_pos hw hz).le
  · rintro ⟨hs, hq⟩
    have hp := (div_pos hw hz).trans hq
    exact ⟨hp, (div_lt_iff₀ hp).mpr ((div_lt_iff₀' hz).mp hq),
      fun h => (le_div_iff₀' h).mpr ((le_div_iff₀ hz).mp hs)⟩

lemma cooling_lawson_iff (G Y X : ℝ) (hn : 0 < n) (hT : 0 < T)
    (hc : 0 < B.capacity) (hτ : 0 < B.confinement) :
    (0 ≤ cooling (densityBurn B n) G T ∧
      cooling (densityBurn B n) G T < B.efficiency * (Y - X)) ↔
    LawsonBand (B.capacity * T) (burnSurplus B G n T)
      (lawsonAllowance B G n T Y X) (n * B.confinement) := by
  have hn₂ := pow_pos hn 2
  rw [lawson_band_iff (mul_pos hc hT) (mul_pos hn hτ), cooling_density B G T hn,
    mul_nonneg_iff_of_pos_left hn₂, sub_nonneg, ← lt_div_iff₀' hn₂, sub_lt_iff_lt_add',
    lawsonAllowance]

variable {ι : Type*} [Fintype ι] (U I : ι → ℝ) (A : Plant) (k : ℕ) (J : ℝ)

/-- The export threshold already optimizes over real collector voltages, including
the case of a nonpositive net direct margin. -/
lemma lawson_iff (hI : ∀ i, 0 ≤ I i) (hn : 0 < n) (hT : 0 < T) (hc : 0 < B.capacity)
    (hτ : 0 < B.confinement) (he : 0 < B.efficiency) (hd : 0 < dt) (X : ℝ) :
    ExportsAbove U I A k J T (densityBurn B n) dt X ↔
    LawsonBand (B.capacity * T) (burnSurplus B (sourceGain U I) n T)
      (lawsonAllowance B (sourceGain U I) n T (generationLimit U I A k J T) X)
      (n * B.confinement) :=
  (export_above_iff U I A k J T (densityBurn B n) dt hI (mul_pos hn hc) hd he X).trans
    (cooling_lawson_iff B _ _ _ hn hT hc hτ)

/-!

## C. Positive export

-/

/-- Plant with independent electrical generation excluded. -/
def plasmaSupply (A : Plant) : Plant := { A with other := 0 }

/-- Sharp positive-export test in terms of the installed plant alone. -/
lemma positive_net_export_iff (hI : ∀ i, 0 ≤ I i) (hn : 0 < n) (hT : 0 < T)
    (hc : 0 < B.capacity) (hτ : 0 < B.confinement) (he : 0 < B.efficiency) (hd : 0 < dt) :
    ExportsAbove U I (plasmaSupply A) k J T (densityBurn B n) dt 0 ↔
    LawsonBand (B.capacity * T) (burnSurplus B (sourceGain U I) n T)
      (lawsonAllowance B (sourceGain U I) n T (generationLimit U I (plasmaSupply A) k J T) 0)
      (n * B.confinement) :=
  lawson_iff B U I (plasmaSupply A) k J hI hn hT hc hτ he hd 0

/-!

## D. Greatest lower bound

-/

/-- Feasible density-time products with n fixed and the residual confinement
time varied. Membership requires a real layout and an actual funded fixed point. -/
def exportProducts (n T dt X : ℝ) : Set ℝ :=
  {z | 0 < z ∧ ExportsAbove U I A k J T (densityBurn {B with confinement := z / n} n) dt X}

lemma exportProducts_eq (hI : ∀ i, 0 ≤ I i) (hn : 0 < n) (hT : 0 < T) (hc : 0 < B.capacity)
    (he : 0 < B.efficiency) (hd : 0 < dt) (X : ℝ) :
    exportProducts B U I A k J n T dt X =
    {z | LawsonBand (B.capacity * T) (burnSurplus B (sourceGain U I) n T)
      (lawsonAllowance B (sourceGain U I) n T (generationLimit U I A k J T) X) z} := by
  ext z
  simp only [exportProducts, Set.mem_ofPred_eq]
  by_cases hz : 0 < z
  · rw [and_iff_right hz, lawson_iff {B with confinement := z / n} U I A k J hI hn hT hc
      (div_pos hz hn) he hd X]
    dsimp only [burnSurplus, lawsonAllowance]
    rw [mul_div_cancel₀ _ hn.ne']
  · exact iff_of_false (fun h => hz h.1)
      (fun h => hz ((div_pos (mul_pos hc hT) h.1).trans h.2.1))

/-- Under the two necessary positivity conditions every larger proposed lower
bound excludes some feasible product. -/
lemma band_isGLB {W σ Q : ℝ} (hw : 0 < W) (hq : 0 < Q) (hs : σ < Q) :
    IsGLB {z | LawsonBand W σ Q z} (W / Q) := by
  refine ⟨fun _ hz => hz.2.1.le, ?_⟩
  intro b hb
  apply le_of_forall_gt_imp_ge_of_dense
  intro x hx
  by_cases hp : 0 < σ
  · have h := div_lt_div_of_pos_left hw hp hs
    exact (hb (show LawsonBand W σ Q (min x (W / σ)) from
      ⟨hq, lt_min hx h, fun _ => min_le_right _ _⟩)).trans (min_le_left _ _)
  · exact hb (show LawsonBand W σ Q x from ⟨hq, hx, fun h => (hp h).elim⟩)

/-- Some positive confinement time works exactly when the allowance is positive
and generation can exceed the target before heating. -/
lemma exportProducts_nonempty_iff (hI : ∀ i, 0 ≤ I i) (hn : 0 < n) (hT : 0 < T)
    (hc : 0 < B.capacity) (he : 0 < B.efficiency) (hd : 0 < dt) (X : ℝ) :
    (exportProducts B U I A k J n T dt X).Nonempty ↔
      0 < lawsonAllowance B (sourceGain U I) n T (generationLimit U I A k J T) X ∧
      X < generationLimit U I A k J T := by
  rw [exportProducts_eq B U I A k J hI hn hT hc he hd X]
  let W := B.capacity * T
  let σ := burnSurplus B (sourceGain U I) n T
  let Q := lawsonAllowance B (sourceGain U I) n T (generationLimit U I A k J T) X
  have hw : 0 < W := mul_pos hc hT
  have hv : σ < Q ↔ X < generationLimit U I A k J T := by
    dsimp only [Q, lawsonAllowance, σ]
    rw [lt_add_iff_pos_right, div_pos_iff_of_pos_right (pow_pos hn 2),
      mul_pos_iff_of_pos_left he, sub_pos]
  constructor
  · rintro ⟨z, hz⟩
    have hz' := (div_pos hw hz.1).trans hz.2.1
    obtain ⟨hl, hu⟩ := (lawson_band_iff hw hz').mp hz
    exact ⟨hz.1, hv.mp (hl.trans_lt hu)⟩
  · rintro ⟨hq, hy⟩
    by_cases hp : 0 < σ
    · exact ⟨W / σ, hq, div_lt_div_of_pos_left hw hp (hv.mpr hy), fun _ => le_rfl⟩
    · exact ⟨W / Q + 1, hq, lt_add_one _, fun h => (hp h).elim⟩

/-- Sharp lower threshold for the feasible products of the coupled system. -/
lemma lawson_isGLB (hI : ∀ i, 0 ≤ I i) (hn : 0 < n) (hT : 0 < T) (hc : 0 < B.capacity)
    (he : 0 < B.efficiency) (hd : 0 < dt) (X : ℝ)
    (hq : 0 < lawsonAllowance B (sourceGain U I) n T (generationLimit U I A k J T) X)
    (hy : X < generationLimit U I A k J T) :
    IsGLB (exportProducts B U I A k J n T dt X)
      (B.capacity * T / lawsonAllowance B (sourceGain U I) n T
        (generationLimit U I A k J T) X) := by
  rw [exportProducts_eq B U I A k J hI hn hT hc he hd X]
  exact band_isGLB (mul_pos hc hT) hq
    (lt_add_of_pos_right _ (div_pos (mul_pos he (sub_pos.mpr hy)) (pow_pos hn 2)))

end ClassicalMechanics.DirectConverter
