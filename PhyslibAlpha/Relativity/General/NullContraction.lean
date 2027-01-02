/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Physlib.Relativity.MinkowskiMatrix
public import PhyslibAlpha.Relativity.General.Einstein.Basic
public import PhyslibAlpha.Relativity.General.Ricci.Basic
public import Mathlib.Tactic

/-!
# Nine null contractions determine the trace-free local tensor

A finite algebraic certificate for a symmetric covariant tensor in a fixed orthonormal
Lorentz frame, with signature (+---). The native Minkowski matrix supplies the metric.
No field evolution, conservation law or microscopic model of gravity is assumed.

Inspired by the null-contraction step in *Gravity from Entangled Spins*, Chapter 5,
section 5.8 (https://singlet.nightcitylabs.ai/gravity.html), and the classical
argument in Ted Jacobson, Phys. Rev. Lett. 75 (1995), 1260–1263,
https://doi.org/10.1103/PhysRevLett.75.1260.

AI-assisted formalization. The finite probe certificate is independent of that physical model.
-/

@[expose] public section

open Matrix BigOperators

namespace GeneralRelativity.NullContraction

/-- Native time and three spatial component indices. -/
abbrev Index := Fin 1 ⊕ Fin 3

/-- Time index of the orthonormal frame. -/
abbrev t : Index := Sum.inl 0
/-- First spatial index. -/
abbrev x : Index := Sum.inr 0
/-- Second spatial index. -/
abbrev y : Index := Sum.inr 1
/-- Third spatial index. -/
abbrev z : Index := Sum.inr 2

/-- Quadratic contraction of a covariant matrix with a contravariant vector. -/
noncomputable def contract (A : Matrix Index Index ℝ) (v : Index → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * v i * v j

/-- The native flat Lorentz metric contraction. -/
def IsNull (v : Index → ℝ) : Prop :=
  contract (minkowskiMatrix (d := 3)) v = 0

private noncomputable def vec (a b c : ℝ) : Index → ℝ :=
  Sum.elim (fun _ => 1) ![a, b, c]

/-- Six coordinate-axis future null vectors and three rational mixed direction probes. -/
noncomputable def probe : Fin 9 → Index → ℝ :=
  ![vec 1 0 0, vec (-1) 0 0, vec 0 1 0, vec 0 (-1) 0,
    vec 0 0 1, vec 0 0 (-1), vec (3/5) (4/5) 0,
    vec (3/5) 0 (4/5), vec 0 (3/5) (4/5)]

/-- The nine probes are future-directed and null. -/
theorem probe_future_null (k : Fin 9) : 0 < probe k t ∧ IsNull (probe k) := by
  fin_cases k
  all_goals norm_num [IsNull, contract, probe, vec, Fintype.sum_sum_type, Fin.sum_univ_succ,
    minkowskiMatrix.as_diagonal]

/-- Scalar multiples of the metric vanish under every native null contraction. -/
theorem contract_metric_multiple (c : ℝ) (v : Index → ℝ) :
    contract (c • minkowskiMatrix (d := 3)) v =
      c * contract (minkowskiMatrix (d := 3)) v := by
  simp [contract, Fintype.sum_sum_type, Fin.sum_univ_succ]; ring

/-- The difference of contractions is the contraction of the difference. -/
theorem contract_sub (A B : Matrix Index Index ℝ) (v : Index → ℝ) :
    contract (A - B) v = contract A v - contract B v := by
  simp [contract, Fintype.sum_sum_type, Fin.sum_univ_succ]; ring

/-- Nine vanishing contractions force a symmetric matrix to be a scalar metric multiple. -/
theorem kernel_nine {A : Matrix Index Index ℝ} (hsym : ∀ i j, A i j = A j i)
    (h : ∀ k, contract A (probe k) = 0) :
    A = A t t • minkowskiMatrix (d := 3) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  have h8 := h 8
  norm_num [contract, probe, vec, Fintype.sum_sum_type, Fin.sum_univ_succ,
    (hsym x t), (hsym y t), (hsym y x), (hsym z t), (hsym z x), (hsym z y)] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have d0 : A x x = -A t t := by linarith
  have u0 : A t x = 0 := by linarith
  have d1 : A y y = -A t t := by linarith
  have u1 : A t y = 0 := by linarith
  have d2 : A z z = -A t t := by linarith
  have u2 : A t z = 0 := by linarith
  have v0 : A x y = 0 := by linarith
  have v1 : A x z = 0 := by linarith
  have v2 : A y z = 0 := by linarith
  ext i j
  rcases i with i | i <;> rcases j with j | j
  all_goals fin_cases i <;> fin_cases j
  all_goals simp [minkowskiMatrix.as_diagonal, d0, d1, d2, u0, u1, u2, v0, v1, v2,
    (hsym x t), (hsym y t), (hsym y x), (hsym z t), (hsym z x), (hsym z y)]

/-- Agreement on the finite probes is exactly agreement modulo the native metric. -/
theorem nine_eq_iff {A B : Matrix Index Index ℝ}
    (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i) :
    (∀ k, contract A (probe k) = contract B (probe k)) ↔
    ∃ c : ℝ, A - B = c • minkowskiMatrix (d := 3) := by
  constructor
  · intro h
    refine ⟨(A - B) t t, kernel_nine ?_ ?_⟩
    · intro i j
      simp only [Matrix.sub_apply, hA i j, hB i j]
    · intro k
      rw [contract_sub, h k, sub_self]
  · rintro ⟨c, hc⟩ k
    have h : contract (A - B) (probe k) = 0 := by
      have hn : contract (minkowskiMatrix (d := 3)) (probe k) = 0 :=
        (probe_future_null k).2
      rw [hc, contract_metric_multiple, hn, mul_zero]
    rw [contract_sub] at h
    exact sub_eq_zero.mp h

/-- Nine contractions are equivalent to all null contractions for symmetric tensors. -/
theorem nine_eq_iff_all_null {A B : Matrix Index Index ℝ}
    (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i) :
    (∀ k, contract A (probe k) = contract B (probe k)) ↔
    ∀ v, IsNull v → contract A v = contract B v := by
  constructor
  · intro h v hv
    obtain ⟨c, hc⟩ := (nine_eq_iff hA hB).mp h
    have hz : contract (A - B) v = 0 := by
      have hn : contract (minkowskiMatrix (d := 3)) v = 0 := hv
      rw [hc, contract_metric_multiple, hn, mul_zero]
    rw [contract_sub] at hz
    exact sub_eq_zero.mp hz
  · intro h k
    exact h _ (probe_future_null k).2

/-- Metric trace in this fixed orthonormal Lorentz frame (the metric is self-inverse). -/
noncomputable def lorentzTrace (A : Matrix Index Index ℝ) : ℝ :=
  A t t - A x x - A y y - A z z

/-- The four-dimensional trace determines the coefficient of the otherwise invisible metric. -/
theorem trace_metric_multiple (c : ℝ) :
    lorentzTrace (c • minkowskiMatrix (d := 3)) = 4*c := by
  simp [lorentzTrace, minkowskiMatrix.as_diagonal]; ring

/-- Nine readings plus the Lorentz trace identify a symmetric covariant tensor exactly. -/
theorem nine_and_trace_eq {A B : Matrix Index Index ℝ}
    (hA : ∀ i j, A i j = A j i) (hB : ∀ i j, B i j = B j i)
    (h : ∀ k, contract A (probe k) = contract B (probe k))
    (ht : lorentzTrace A = lorentzTrace B) : A = B := by
  obtain ⟨c, hc⟩ := (nine_eq_iff hA hB).mp h
  have hz : lorentzTrace (A - B) = 0 := by
    simp only [lorentzTrace, Matrix.sub_apply] at ht ⊢
    linarith
  rw [hc, trace_metric_multiple] at hz
  have hzero : c = 0 := by linarith
  rw [hzero, zero_smul] at hc
  exact sub_eq_zero.mp hc

/-- Native curvature-tensor client: component identification gives tensor equality. -/
theorem einstein_eq_of_nine_and_trace (S T : EinsteinTensor 3)
    (h : ∀ k, contract S.comp (probe k) = contract T.comp (probe k))
    (ht : lorentzTrace S.comp = lorentzTrace T.comp) : S = T := by
  have he : (S.comp : Matrix Index Index ℝ) = T.comp :=
    nine_and_trace_eq S.comp_symm T.comp_symm h ht
  apply EinsteinTensor.ext_comp
  intro i j
  exact congrFun (congrFun he i) j

/-- If the nine Ricci/stress contraction equations hold, the residual is a metric multiple.
The coupling constant is arbitrary: no physical source equation is inferred from spin data. -/
theorem ricci_residual_metric (R : RicciTensor 3) (T : Matrix Index Index ℝ) (κ : ℝ)
    (hT : ∀ i j, T i j = T j i)
    (h : ∀ k, contract R.comp (probe k) = contract (κ • T) (probe k)) :
    ∃ c : ℝ, (R.comp : Matrix Index Index ℝ) - κ • T =
      c • minkowskiMatrix (d := 3) := by
  apply (nine_eq_iff R.comp_symm ?_).mp h
  intro i j
  change κ * T i j = κ * T j i
  rw [hT i j]

/-- The metric is a concrete nonzero ambiguity invisible to all null readings. -/
theorem metric_ambiguity :
    (minkowskiMatrix (d := 3) : Matrix Index Index ℝ) ≠ 0 ∧
    ∀ v, IsNull v → contract minkowskiMatrix v = contract 0 v := by
  constructor
  · intro h
    have hz := congrFun (congrFun h t) t
    norm_num [minkowskiMatrix.as_diagonal] at hz
  · intro v hv
    rw [show contract (0 : Matrix Index Index ℝ) v = 0 by simp [contract]]
    exact hv

/-- Reindex the native one-time/three-space index as four consecutive coordinates. -/
def coordinate (i : Index) : Fin 4 :=
  Sum.elim (fun _ => 0) Fin.succ i

/-- Reconstruct a symmetric tensor with time-time component zero and prescribed nine readings.
This right inverse proves all nine selected measurements are independent. -/
noncomputable def reconstruct (r : Fin 9 → ℝ) : Matrix Index Index ℝ :=
  let a := (r 0 + r 1) / 2
  let b := (r 2 + r 3) / 2
  let c := (r 4 + r 5) / 2
  let u := (r 0 - r 1) / 4
  let v := (r 2 - r 3) / 4
  let w := (r 4 - r 5) / 4
  let p := (25/24) * (r 6 - (6/5)*u - (8/5)*v - (9/25)*a - (16/25)*b)
  let q := (25/24) * (r 7 - (6/5)*u - (8/5)*w - (9/25)*a - (16/25)*c)
  let s := (25/24) * (r 8 - (6/5)*v - (8/5)*w - (9/25)*b - (16/25)*c)
  Matrix.of fun i j =>
    (![![0,u,v,w], ![u,a,p,q], ![v,p,b,s], ![w,q,s,c]] :
      Fin 4 → Fin 4 → ℝ) (coordinate i) (coordinate j)

/-- The reconstructed matrix is symmetric. -/
theorem reconstruct_symm (r : Fin 9 → ℝ) (i j : Index) :
    reconstruct r i j = reconstruct r j i := by
  rcases i with i | i <;> rcases j with j | j
  all_goals fin_cases i <;> fin_cases j <;> rfl

/-- Every prescribed vector of nine readings has a symmetric preimage. -/
theorem reconstruct_reading (r : Fin 9 → ℝ) (k : Fin 9) :
    contract (reconstruct r) (probe k) = r k := by
  fin_cases k
  all_goals norm_num [contract, reconstruct, coordinate, probe, vec,
    Fintype.sum_sum_type, Fin.sum_univ_succ]
  all_goals ring

/-- Omitting any selected probe permits a symmetric matrix which fools all remaining probes
but does not vanish at the omitted one. -/
theorem omitted_probe (k : Fin 9) :
    ∃ A : Matrix Index Index ℝ, (∀ i j, A i j = A j i) ∧
      contract A (probe k) = 1 ∧ ∀ j, j ≠ k → contract A (probe j) = 0 := by
  let r : Fin 9 → ℝ := fun j => if j = k then 1 else 0
  refine ⟨reconstruct r, reconstruct_symm r, ?_, ?_⟩
  · rw [reconstruct_reading]
    simp [r]
  · intro j hj
    rw [reconstruct_reading]
    simp [r, hj]

end GeneralRelativity.NullContraction
