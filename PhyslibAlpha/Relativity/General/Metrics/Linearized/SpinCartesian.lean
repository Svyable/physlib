/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.SpinRecovery

/-!
# Cartesian form of the spin-two equations

The two complex spinor derivative identities imply both Cartesian field laws.

## i. Overview

The coordinate matrix has rows (1+i(t+z), ix+y) and (ix-y, 1+i(t-z)).
We transform the first partials as a covector into this basis. The Cartesian
matrix combines electric and magnetic parts as E+iB. Its real time equation
therefore gives curl B and its imaginary one gives minus curl E.

## ii. Key results

- `spinBlock_channels` matches the Cartesian matrix to the measured contrasts.
- `spinCartesian_laws` proves the curl and divergence identities in this basis.

## iii. Table of contents

- A. Cartesian components
- B. Transformation of first derivatives

## iv. References

* Direct derivation using the component conventions in the imported modules.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open scoped SpaceTime

/-!
## A. Cartesian components
-/

noncomputable section

open Complex

/-- The symmetric trace-free electric plus imaginary magnetic block in a spin frame. -/
def spinBlock (w : Fin 5 → ℂ) : Fin 3 → Fin 3 → ℂ :=
  ![![w 0 - 2 * w 2 + w 4, I * (w 0 - w 4), 2 * (w 3 - w 1)],
    ![I * (w 0 - w 4), -w 0 - 2 * w 2 - w 4, -2 * I * (w 1 + w 3)],
    ![2 * (w 3 - w 1), -2 * I * (w 1 + w 3), 4 * w 2]]

/-- The diagonal contrasts and shear entries coincide with the interpolation convention. -/
lemma spinBlock_channels (w : Fin 5 → ℂ) :
    let U := spinBlock w
    ![U 0 0 - U 2 2, U 1 1 - U 2 2, U 0 1, U 0 2, U 1 2] = spinContrasts w := by
  funext k
  fin_cases k <;> simp [spinBlock, spinContrasts] <;> ring

lemma spinBlock_trace (w : Fin 5 → ℂ) : ∑ i, spinBlock w i i = 0 := by
  simp [Fin.sum_univ_three, spinBlock]
  ring

/-!
## B. Transformation of first derivatives
-/

/-- Transform the four spin-coordinate partials into spatial Cartesian components. -/
def spinSpace (a b c d : Fin 5 → ℂ) (k : Fin 3) : Fin 3 → Fin 3 → ℂ :=
  spinBlock (fun j => ![I * (b j + c j), b j - c j, I * (a j - d j)] k)

/-- Transform the partials into the Cartesian time component. -/
def spinTime (a d : Fin 5 → ℂ) : Fin 3 → Fin 3 → ℂ :=
  spinBlock (fun j => I * (a j + d j))

set_option maxHeartbeats 1200000 in
private lemma cartesian (a b c d : Fin 5 → ℂ)
    (h : ∀ j : Fin 4, a j.castSucc = -c j.succ ∧ b j.castSucc = -d j.succ)
    (i j : Fin 3) :
    (∑ k, spinSpace a b c d k i k) = 0 ∧
    spinTime a d i j = -I * (spinSpace a b c d (j + 1) i (j + 2) -
      spinSpace a b c d (j + 2) i (j + 1)) := by
  have ha : a = ![-c 1, -c 2, -c 3, -c 4, a 4] := by
    funext l
    fin_cases l
    · exact (h 0).1
    · exact (h 1).1
    · exact (h 2).1
    · exact (h 3).1
    · rfl
  have hb : b = ![-d 1, -d 2, -d 3, -d 4, b 4] := by
    funext l
    fin_cases l
    · exact (h 0).2
    · exact (h 1).2
    · exact (h 2).2
    · exact (h 3).2
    · rfl
  rw [ha, hb]
  constructor
  · fin_cases i <;> apply Complex.ext <;>
      norm_num [Fin.sum_univ_three, spinSpace, spinBlock] <;> ring
  · fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [spinTime, spinSpace, spinBlock] <;> ring

/-- The spin-coordinate derivatives of a solution obey the Cartesian vacuum equations
after the indicated change of basis. -/
lemma spinCartesian_laws {F : SpinField} (hf : SpinVacuum F)
    (A B C D : ℂ) (hn : A * D - B * C ≠ 0) (i j : Fin 3) :
    let a := fun k => deriv (fun z => F z B C D k) A
    let b := fun k => deriv (fun z => F A z C D k) B
    let c := fun k => deriv (fun z => F A B z D k) C
    let d := fun k => deriv (fun z => F A B C z k) D
    (∑ k, spinSpace a b c d k i k) = 0 ∧
    spinTime a d i j = -I * (spinSpace a b c d (j + 1) i (j + 2) -
      spinSpace a b c d (j + 2) i (j + 1)) := by
  dsimp only
  refine cartesian _ _ _ _ ?_ i j
  intro k
  obtain ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := hf A B C D hn k
  simp only [hu.deriv, hu'.deriv, hv.deriv, hv'.deriv, neg_neg, and_self]

end

end GeneralRelativity.Metrics.Linearized
