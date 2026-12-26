/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.QubitBox

/-!
# Exact feasibility for uniform qubit cost cells

Choose an interior point on the limiting segment and leave enough
slack for a nonzero spectral bias. This gives an executable test
including equality on either supporting line.
-/

@[expose] public section
open Finset Real
namespace QuantumRelaxation.Grid
open Qubit
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis (Fin 2) ℂ H)

lemma box_sufficient {D O : ℝ} (hD : 0 < D) (hO : 1 < O) (hs : 2 < D + O) :
    Fits e D O := by
  have h : max 0 (2-O) < min 1 D := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    constructor <;> constructor <;> linarith
  obtain ⟨d,hd,hd'⟩ := exists_between h
  obtain ⟨hd0,hdo⟩ := max_lt_iff.mp hd
  obtain ⟨hd1,hdd⟩ := lt_min_iff.mp hd'
  let w := (1 - √(1-d))/2
  have hsq := Real.sq_sqrt (sub_nonneg.mpr hd1.le)
  have hw : 0 ≤ w := by unfold w; nlinarith
  have hw' : w ≤ 1 := by unfold w; linarith [Real.sqrt_nonneg (1-d)]
  have hwD : 4*w*(1-w) = d := by unfold w; linarith only [hsq]
  obtain ⟨f,hf⟩ := overlap_interval e hw hw'
  have hO' : 0 < O := by linarith
  have hh : 0 < min 1 (min ((D-d)/D) ((O-(2-d))/O)) :=
    lt_min one_pos (lt_min (div_pos (by linarith) hD) (div_pos (by linarith) hO'))
  obtain ⟨u,hu,hv⟩ := exists_between hh
  obtain ⟨hu1,hu'⟩ := lt_min_iff.mp hv
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hu'
  rw [lt_div_iff₀ hD] at h1
  rw [lt_div_iff₀ hO'] at h2
  let p := fun i : Fin 2 => if i = 0 then (1 + u) / 2 else (1 - u) / 2
  have hp (i) : 0 < p i := by unfold p; split <;> linarith
  have hn : ∑ i, p i = 1 := by simp [Fin.sum_univ_two,p]; ring
  let τ : Density (Fin 2) H := ⟨f,p,fun i => (hp i).le,hn⟩
  have h0 : τ.p 0 = (1 + u) / 2 := rfl
  have h1' : τ.p 1 = (1 - u) / 2 := by simp [τ,p]
  have hbin := (tilted (by linarith) hu1 hu.ne').1
  have he : 0 < relative e τ half := by rw [binary_relative e τ u h0 h1' hp]; exact hbin
  let x : Trial e half := ⟨τ,hp,he⟩
  have hwt : weights e x.val 0 0 = w := hf
  have aux (a b : ℝ) (ha : 0 ≤ a) (hb : a < b*(1-u)) :
      a * (u * odds u / (4 * binary u)) < b := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < 4 * binary u)]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1-u by linarith)
    linarith only [mul_le_mul_of_nonneg_left (binary_upper hu hu1) ha,
      mul_lt_mul_of_pos_right hb hbin]
  refine ⟨x,fun i j => ?_⟩
  rw [directed_qubit e x u h0 h1']
  simp only [hwt,hwD]
  split
  · exact aux d D hd0.le (by linarith)
  exact aux (2-d) O (by linarith) (by linarith)

def diagonalCap (z : Cell (Fin 2)) := min (z (0,0)) (z (1,1))
def exchangeCap (z : Cell (Fin 2)) := min (z (0,1)) (z (1,0))

def boxCheck (δ : ℚ) (z : Cell (Fin 2)) :=
  let D := δ * diagonalCap z + δ
  let O := δ * exchangeCap z + δ
  decide (1 < O ∧ 2 < D + O)

lemma qubit_symmetry (x : Trial e half) :
    cost x (0,0) = cost x (1,1) ∧ cost x (0,1) = cost x (1,0) := by
  let u := x.val.p 0 - x.val.p 1
  have hn := x.val.norm
  rw [Fin.sum_univ_two] at hn
  have h0 : x.val.p 0 = (1+u)/2 := by unfold u; linarith
  have h1 : x.val.p 1 = (1-u)/2 := by unfold u; linarith
  simp only [directed_qubit e x u h0 h1,ite_true,ite_false,Fin.zero_ne_one,
    one_ne_zero,and_self]

lemma boxCheck_iff {δ : ℚ} (hd : 0 < δ) (z : Cell (Fin 2)) :
    boxCheck δ z = true ↔ z ∈ feasible e Blindness.mass δ := by
  let D : ℝ := (δ : ℝ) * diagonalCap z + δ
  let O : ℝ := (δ : ℝ) * exchangeCap z + δ
  have hp : 0 < (δ : ℝ) := by exact_mod_cast hd
  have hh : boxCheck δ z = true ↔ 1 < O ∧ 2 < D + O := by
    simp only [boxCheck,decide_eq_true_eq,D,O]
    norm_cast
  rw [hh,feasible,Blindness.cast_mass,Set.mem_ofPred_eq]
  have hd' : D = min ((δ : ℝ)*z (0,0)+δ) ((δ : ℝ)*z (1,1)+δ) := by
    unfold D diagonalCap
    rw [Nat.cast_min]
    generalize (↑(z (0,0)) : ℝ) = v
    generalize (↑(z (1,1)) : ℝ) = t
    rcases le_total v t with h | h
    · rw [min_eq_left h,min_eq_left (add_le_add (mul_le_mul_of_nonneg_left h hp.le) le_rfl)]
    rw [min_eq_right h,min_eq_right (add_le_add (mul_le_mul_of_nonneg_left h hp.le) le_rfl)]
  have ho' : O = min ((δ : ℝ)*z (0,1)+δ) ((δ : ℝ)*z (1,0)+δ) := by
    unfold O exchangeCap
    rw [Nat.cast_min]
    generalize (↑(z (0,1)) : ℝ) = v
    generalize (↑(z (1,0)) : ℝ) = t
    rcases le_total v t with h | h
    · rw [min_eq_left h,min_eq_left (add_le_add (mul_le_mul_of_nonneg_left h hp.le) le_rfl)]
    rw [min_eq_right h,min_eq_right (add_le_add (mul_le_mul_of_nonneg_left h hp.le) le_rfl)]
  constructor
  · rintro ⟨h1,h2⟩
    obtain ⟨x,hx⟩ := box_sufficient e (show 0 < D by unfold D; positivity) h1 h2
    refine ⟨x,fun k => ?_⟩
    rcases k with ⟨i,j⟩
    have h := hx i j
    rw [hd',ho'] at h
    fin_cases i <;> fin_cases j <;> simp [lt_min_iff] at h ⊢ <;> tauto
  intro h
  obtain ⟨x,hx⟩ := h
  apply box_necessary e
  refine ⟨x,fun i j => ?_⟩
  obtain ⟨ha,hb⟩ := qubit_symmetry e x
  rw [hd',ho']
  have h00 := hx (0,0)
  have h01 := hx (0,1)
  have h10 := hx (1,0)
  have h11 := hx (1,1)
  fin_cases i <;> fin_cases j <;> simp [lt_min_iff,ha,hb] at h00 h01 h10 h11 ⊢ <;> tauto

end QuantumRelaxation.Grid
