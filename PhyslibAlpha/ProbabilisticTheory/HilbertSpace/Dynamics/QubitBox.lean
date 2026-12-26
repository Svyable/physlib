/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.CellPrecision
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropyProbe

/-!
# Open cost boxes for a uniform qubit

The four directed costs have two independent coordinates. A common
spectral penalty scales a line segment swept out by the eigenbasis.
Strict upper constraints see the whole limiting segment.
-/

@[expose] public section
open Finset Real
namespace QuantumRelaxation.Grid
open Qubit
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis (Fin 2) ℂ H)

/-- Every squared overlap in the unit interval is attainable. -/
lemma overlap_interval {w : ℝ} (hl : 0 ≤ w) (hu : w ≤ 1) :
    ∃ f : OrthonormalBasis (Fin 2) ℂ H, ‖inner ℂ (e 0) (f 0)‖ ^ 2 = w := by
  let a : ℂ := ↑(√w)
  let b : ℂ := ↑(√(1-w))
  have hz : a^2 + b^2 = 1 := by
    unfold a b
    norm_cast
    rw [Real.sq_sqrt hl,Real.sq_sqrt (sub_nonneg.mpr hu)]
    ring
  let v := fun i : Fin 2 => if i = 0 then a • e 0 + b • e 1 else b • e 0 - a • e 1
  have ha : (starRingEnd ℂ) a = a := by simp [a]
  have hb : (starRingEnd ℂ) b = b := by simp [b]
  have ho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [v,inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,
        inner_sub_left,inner_sub_right,orthonormal_iff_ite.mp e.orthonormal,ha,hb,
        Fin.zero_eta,Fin.mk_one,ite_true,ite_false,one_ne_zero,Fin.zero_ne_one] <;>
      first | ring1 | linear_combination hz
  have hsp := ho.linearIndependent.span_eq_top_of_card_eq_finrank
    (Module.finrank_eq_card_basis e.toBasis).symm
  refine ⟨OrthonormalBasis.mk ho hsp.ge,?_⟩
  rw [OrthonormalBasis.coe_mk]
  simp [v,inner_smul_right,inner_add_right,orthonormal_iff_ite.mp e.orthonormal]
  simp [a,Real.sq_sqrt hl]

set_option maxHeartbeats 800000 in
lemma directed_qubit (x : Trial e half) (u : ℝ)
    (h0 : x.val.p 0 = (1+u)/2) (h1 : x.val.p 1 = (1-u)/2) (i j : Fin 2) :
    let w := weights e x.val 0 0
    let d := 4*w*(1-w)
    cost x (i,j) = (if i = j then d else 2-d) * (u * odds u / (4 * binary u)) := by
  let ρ := x.val
  have h := rows e ρ 0
  have h' := rows e ρ 1
  have h'' := cols e ρ 0
  simp only [Fin.sum_univ_two] at h h' h''
  have hx : weights e ρ 0 1 = 1 - weights e ρ 0 0 := by linarith
  have hy : weights e ρ 1 0 = 1 - weights e ρ 0 0 := by linarith
  have hz : weights e ρ 1 1 = weights e ρ 0 0 := by linarith
  have hr (i j : Fin 2) : ratio ρ half (i,j) = if j = 0 then 1+u else 1-u := by
    fin_cases j <;> simp [ratio,half,ρ,h0,h1]
  intro w d
  unfold cost
  rw [binary_relative e x.val u h0 h1 x.property.1]
  change dissipation e ρ half _ / _ = _
  unfold d w
  unfold ρ at hx hy hz hr ⊢
  fin_cases i <;> fin_cases j <;>
    simp only [dissipation,ReversibleFlow.production,Fintype.sum_prod_type,Fin.sum_univ_two,
      hr,conductance,ReversibleFlow.Overlap.edge,half,hx,hy,hz,Fin.zero_eta,Fin.mk_one,
      Prod.mk.injEq,Fin.zero_ne_one,one_ne_zero,and_self,eq_self,ite_true,ite_false,
      false_and,and_false,sub_self,mul_zero,zero_mul,zero_add,add_zero,odds] <;> ring

/-- Rectangles in the two independent cost coordinates. -/
def Fits (D O : ℝ) := ∃ x : Trial e half, ∀ i j : Fin 2,
  cost x (i,j) < if i = j then D else O

lemma box_necessary {D O : ℝ} (h : Fits e D O) : 1 < O ∧ 2 < D + O := by
  obtain ⟨x,hx⟩ := h
  let ρ := x.val
  let u := ρ.p 0 - ρ.p 1
  have hn := ρ.norm
  rw [Fin.sum_univ_two] at hn
  have h0 : ρ.p 0 = (1+u)/2 := by unfold u; linarith
  have h1 : ρ.p 1 = (1-u)/2 := by unfold u; linarith
  have hp : ∀ i, 0 < ρ.p i := x.property.1
  have hd : 0 < relative e ρ half := x.property.2
  rw [binary_relative e ρ u h0 h1 hp] at hd
  have hu : u ≠ 0 := by intro he; simp [he,binary] at hd
  have hs := (tilted (by linarith [hp 0] : -1 < u) (by linarith [hp 1]) hu).2
  have hf : 1 < u * odds u / (4 * binary u) := (one_lt_div (by positivity)).mpr hs
  have ha := hx 0 0
  have hb := hx 0 1
  rw [directed_qubit e x u h0 h1] at ha hb
  simp only [ite_true,Fin.zero_ne_one,ite_false] at ha hb
  have hw : 1 ≤ 2 - 4 * weights e x.val 0 0 * (1 - weights e x.val 0 0) := by
    nlinarith [sq_nonneg (2 * weights e x.val 0 0 - 1)]
  exact ⟨lt_trans hf ((le_mul_of_one_le_left (by linarith : 0 ≤ u * odds u / (4 * binary u))
    hw).trans_lt hb),by linarith only [ha,hb,hf]⟩

end QuantumRelaxation.Grid
