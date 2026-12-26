/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.VacuumEvolution

/-!
# Bel–Robinson superenergy and radiation

The vacuum curl equations imply local conservation of the superenergy current.

## i. Overview

The density is the sum of the squared block entries. The flux is twice the sum
of the cross products of corresponding rows. This is the time projection of the
Bel–Robinson tensor in a fixed inertial frame, with no matter or boundary term.

## ii. Key results

- `bel_conservation` derives a local conservation law from differential Bianchi.
- `bel_flux_gap` expresses the outgoing flux deficit as a sum of squares.
- `bel_radiation` realizes the limiting flux with both transverse polarizations.

## iii. Table of contents

- A. Current and product rule
- B. Conservation
- C. Radiation

## iv. References

* Direct derivation using the component conventions in the imported modules.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open scoped SpaceTime

local notation "τ" => (Sum.inl 0 : FrameIndex)
local notation "sp" => (Sum.inr : Fin 3 → FrameIndex)

/-!
## A. Current and product rule
-/

/-- The Bel–Robinson density in an orthonormal frame. -/
noncomputable def belDensity (E B : SpatialBlock) : ℝ :=
  ∑ i, ∑ j, (E i j * E i j + B i j * B i j)

/-- Directed superenergy flux along a coordinate axis. -/
noncomputable def belFlux (E B : SpatialBlock) (k : Fin 3) : ℝ :=
  ∑ i, 2 * (E i (k + 1) * B i (k + 2) - E i (k + 2) * B i (k + 1))

variable {E B : SpaceTime 3 → SpatialBlock} {x : SpaceTime 3}

/-- Entrywise differentiability at an event. -/
def BlockDiff (E : SpaceTime 3 → SpatialBlock) (x : SpaceTime 3) : Prop :=
  ∀ i j, DifferentiableAt ℝ (fun y => E y i j) x

private lemma dweight (he : BlockDiff E x) (hb : BlockDiff B x) (i j : Fin 3) :
    ∂_ τ (fun y => E y i j * E y i j + B y i j * B y i j) x =
      2 * (E x i j * ∂_ τ (fun y => E y i j) x + B x i j * ∂_ τ (fun y => B y i j) x) := by
  have ha : DifferentiableAt ℝ (fun y => E y i j * E y i j) x := (he i j).mul (he i j)
  have hc : DifferentiableAt ℝ (fun y => B y i j * B y i j) x := (hb i j).mul (hb i j)
  rw [SpaceTime.deriv_add_at τ ha hc,
    SpaceTime.deriv_mul_at τ (he i j) (he i j), SpaceTime.deriv_mul_at τ (hb i j) (hb i j)]
  ring

private lemma dflux (he : BlockDiff E x) (hb : BlockDiff B x) (i k : Fin 3) :
    ∂_ (sp k) (fun y => 2 * (E y i (k + 1) * B y i (k + 2) -
      E y i (k + 2) * B y i (k + 1))) x =
    2 * (∂_ (sp k) (fun y => E y i (k + 1)) x * B x i (k + 2) +
      E x i (k + 1) * ∂_ (sp k) (fun y => B y i (k + 2)) x -
      (∂_ (sp k) (fun y => E y i (k + 2)) x * B x i (k + 1) +
      E x i (k + 2) * ∂_ (sp k) (fun y => B y i (k + 1)) x)) := by
  have ha : DifferentiableAt ℝ (fun y => E y i (k + 1) * B y i (k + 2)) x :=
    (he i (k + 1)).mul (hb i (k + 2))
  have hc : DifferentiableAt ℝ (fun y => E y i (k + 2) * B y i (k + 1)) x :=
    (he i (k + 2)).mul (hb i (k + 1))
  have hd : DifferentiableAt ℝ (fun y => E y i (k + 1) * B y i (k + 2) -
      E y i (k + 2) * B y i (k + 1)) x := ha.sub hc
  rw [SpaceTime.deriv_const_mul_at _ _ hd, SpaceTime.deriv_sub_at _ ha hc,
    SpaceTime.deriv_mul_at _ (he i (k + 1)) (hb i (k + 2)),
    SpaceTime.deriv_mul_at _ (he i (k + 2)) (hb i (k + 1))]

/-!
## B. Conservation
-/

private lemma balance (he : BlockDiff E x) (hb : BlockDiff B x)
    (hc : ∀ i j, ∂_ τ (fun y => E y i j) x = rowCurl B x i j ∧
      ∂_ τ (fun y => B y i j) x = -rowCurl E x i j) :
    ∂_ τ (fun y => belDensity (E y) (B y)) x +
      ∑ k, ∂_ (sp k) (fun y => belFlux (E y) (B y) k) x = 0 := by
  have hw (i j : Fin 3) : DifferentiableAt ℝ
      (fun y => E y i j * E y i j + B y i j * B y i j) x :=
    ((he i j).mul (he i j)).add ((hb i j).mul (hb i j))
  have hf (k i : Fin 3) : DifferentiableAt ℝ (fun y => 2 *
      (E y i (k + 1) * B y i (k + 2) - E y i (k + 2) * B y i (k + 1))) x :=
    (((he i (k + 1)).mul (hb i (k + 2))).sub
      ((he i (k + 2)).mul (hb i (k + 1)))).const_mul 2
  have hd (i : Fin 3) : DifferentiableAt ℝ
      (fun y => ∑ j, (E y i j * E y i j + B y i j * B y i j)) x := by
    simp only [Fin.sum_univ_three]
    exact ((hw i 0).add (hw i 1)).add (hw i 2)
  have ht (i j : Fin 3) := (hc i j).1
  have hu (i j : Fin 3) := (hc i j).2
  unfold belDensity belFlux
  rw [SpaceTime.deriv_sum_at τ (fun i y => ∑ j,
    (E y i j * E y i j + B y i j * B y i j)) hd]
  have df (k : Fin 3) := SpaceTime.deriv_sum_at (sp k)
    (fun i y => 2 * (E y i (k + 1) * B y i (k + 2) -
      E y i (k + 2) * B y i (k + 1))) (hf k)
  simp only [df]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [SpaceTime.deriv_sum_at τ (fun j y => E y i j * E y i j + B y i j * B y i j) (hw i)]
  simp only [Fin.sum_univ_three, dweight he hb, dflux he hb, ht, hu, rowCurl]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  ring

/-- Local conservation from the cyclic identity and the vacuum contraction. -/
lemma bel_conservation {R : CurvatureField} (hs : ∀ y, VacuumFrame (R y))
    (h : FlatBianchi R x) (he : BlockDiff (fun y => frameElectric (R y)) x)
    (hb : BlockDiff (fun y => magneticBlock (R y)) x) :
    ∂_ τ (fun y => belDensity (frameElectric (R y)) (magneticBlock (R y))) x +
      ∑ k, ∂_ (sp k) (fun y => belFlux (frameElectric (R y)) (magneticBlock (R y)) k) x = 0 :=
  balance he hb (vacuum_evolution hs h)

/-!
## C. Radiation
-/

/-- Longitudinal components and mismatch of the transverse polarizations cost flux. -/
lemma bel_flux_gap (U V : SpatialBlock) (k : Fin 3) :
    belDensity U V - belFlux U V k =
      ∑ i, (U i k ^ 2 + V i k ^ 2 + (U i (k + 1) - V i (k + 2)) ^ 2 +
        (U i (k + 2) + V i (k + 1)) ^ 2) := by
  unfold belDensity belFlux
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_three]
  fin_cases k <;> norm_num <;> ring

/-- The two transverse polarizations of an outgoing wave along the third axis. -/
lemma bel_radiation (p q : ℝ) :
    let U : SpatialBlock := ![![p, q, 0], ![q, -p, 0], ![0, 0, 0]]
    let V : SpatialBlock := ![![-q, p, 0], ![p, q, 0], ![0, 0, 0]]
    belFlux U V 2 = belDensity U V ∧ belDensity U V = 4 * (p ^ 2 + q ^ 2) := by
  constructor <;> norm_num [belDensity, belFlux, Fin.sum_univ_three] <;> ring

end GeneralRelativity.Metrics.Linearized
