/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.Relativity.General.Metrics.Linearized.VacuumFrame

/-!
# Regular spin-two wave packets

Polarized rational solutions satisfy the complex spin-two vacuum equations.

## i. Overview

The four entries form a shifted spin-coordinate matrix. Each derivative pair
acts on one column. Its determinant is nonzero on the translated real slice
used for observation. All component multiplicities are retained explicitly.

## ii. Key results

- `spinPacket_vacuum` proves the eight differential equations.

## iii. Table of contents

- A. Spin coordinates
- B. Differential cancellation

## iv. References

* Direct derivation using the component conventions in the imported modules.
-/

@[expose] public section

namespace GeneralRelativity.Metrics.Linearized

open scoped SpaceTime

/-!
## A. Spin coordinates
-/

noncomputable section

/-- A symmetric rank-four spinor in the complexified coordinates A,B,C,D. -/
abbrev SpinField := ℂ → ℂ → ℂ → ℂ → Fin 5 → ℂ

/-- Opposite partials, including existence of both derivatives. -/
def OppositePartials (f g : ℂ → ℂ) (u v : ℂ) : Prop :=
  ∃ d, HasDerivAt f d u ∧ HasDerivAt g (-d) v

/-- The two zero-rest-mass equations for each adjacent pair of spinor components
on the open chart where the complex coordinate matrix is invertible. -/
def SpinVacuum (F : SpinField) : Prop :=
  ∀ A B C D : ℂ, A * D - B * C ≠ 0 → ∀ j : Fin 4,
    OppositePartials (fun u => F u B C D j.castSucc) (fun v => F A B v D j.succ) A C ∧
    OppositePartials (fun u => F A u C D j.castSucc) (fun v => F A B C v j.succ) B D

/-- A polarized massless spin-two packet, singular only on the complex null cone. -/
def spinPacket (p q : ℂ) : SpinField :=
  fun A B C D j =>
    (A * p + B * q) ^ (4 - j.val) * (C * p + D * q) ^ j.val / (A * D - B * C) ^ 5

/-!
## B. Differential cancellation
-/

private lemma opposite_rule {f g h k : ℂ → ℂ} {u v p m n : ℂ}
    (hf : HasDerivAt f p u) (hg : HasDerivAt g p v)
    (hh : HasDerivAt h m u) (hk : HasDerivAt k n v)
    (he : k v = h u) (hn : h u ≠ 0) (hp : m * f u + n * g v = p * h u)
    (j : Fin 4) :
    OppositePartials (fun z => f z ^ (4 - j.val) * g v ^ j.val / h z ^ 5)
      (fun z => f u ^ (4 - j.succ.val) * g z ^ j.succ.val / k z ^ 5) u v := by
  have hl := ((hf.pow (4 - j.val)).mul_const (g v ^ j.val)).div (hh.pow 5) (pow_ne_zero _ hn)
  have hr := ((hg.pow j.succ.val).const_mul (f u ^ (4 - j.succ.val))).div (hk.pow 5)
    (pow_ne_zero 5 (he.symm ▸ hn : k v ≠ 0))
  refine ⟨_, hl, ?_⟩
  convert hr using 1
  rw [he]
  fin_cases j <;> norm_num <;> field_simp <;> grind

/-- Differentiation of the fourth powers cancels the fifth-power denominator. -/
lemma spinPacket_vacuum (p q : ℂ) : SpinVacuum (spinPacket p q) := by
  intro A B C D hn j
  have h (u : ℂ) := hasDerivAt_id' u
  have c (u v : ℂ) := hasDerivAt_const u v
  constructor
  · refine opposite_rule
      (((h A).mul_const p).add_const (B * q)) (((h C).mul_const p).add_const (D * q))
      (((h A).mul_const D).sub_const (B * C)) ((c C (A * D)).sub ((h C).const_mul B))
      rfl hn ?_ j
    ring
  · refine opposite_rule
      (((h B).mul_const q).const_add (A * p)) (((h D).mul_const q).const_add (C * p))
      ((c B (A * D)).sub ((h B).mul_const C)) (((h D).const_mul A).sub_const (B * C))
      rfl hn ?_ j
    simp only [Pi.sub_apply]
    ring

end

end GeneralRelativity.Metrics.Linearized
