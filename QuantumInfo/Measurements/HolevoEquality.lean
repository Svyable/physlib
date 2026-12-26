/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.StoppedHolevo

/-!
# Equality in the stopped memory bound

Orthogonal live modes can fill the entire information budget after loss.

## i. Overview

Each message has a distinct live mode and all messages share one
absorbing state. A balanced ensemble gives each surviving mode the
same unconditional weight. Survival itself may be message dependent.

An independent geometric continuation has zero report capacity and
an unbounded stopping time of finite mean. The construction isolates
the sharpness of the terminal terms. The classical rate coefficient
is treated separately in `UnboundedFeedbackCapacity`.

## ii. Key results

- `balanced` gives exact equality for unequal survival probabilities.
- `geometric_sharp` realizes equality with strictly unbounded length.
- `uniform_modes` attains the survival-weighted logarithm of dimension.

## iii. Table of contents

- A. Orthogonal live signals
- B. Equality without a deadline

## iv. References

The geometric continuation is defined in
`QuantumInfo.Measurements.UnboundedFeedbackCapacity`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.OpenSpin.Holevo

open Matrix Real BinaryChannel BinaryChannel.Feedback Filter
open scoped ComplexOrder Topology

/-! ## A. Orthogonal live signals -/

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Entropy of a diagonal block, independent of eigenvalue ordering. -/
lemma diagonal_entropy {p : D → ℝ}
    (h : PosSemidef (diagonal (fun i ↦ (p i : ℂ)))) :
    entropy _ h = ∑ i, negMulLog (p i) := by
  have he : (diagonal (fun i ↦ (p i : ℂ))).charpoly.roots =
      Finset.univ.val.map (fun i ↦ (p i : ℂ)) := by
    rw [charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [h.1.roots_charpoly_eq_eigenvalues] at he
  have hm := congrArg (fun s : Multiset ℂ ↦ (s.map (fun z ↦ negMulLog z.re)).sum) he
  simp only [Multiset.map_map] at hm
  exact hm

/-- Each surviving signal occupies its own orthogonal mode. All lost signals
occupy the same absorbing sector. -/
def modes (q : D → Prob) (i : D) : Memory D :=
  ⟨diagonal (fun j ↦ ((if j = i then (q i : ℝ) else 0 : ℝ) : ℂ)),
    posSemidef_diagonal_iff.mpr (fun j ↦ by
      split <;> simp [(q i).2.1]), by
    exact le_trans (le_of_eq (by simp [trace_diagonal])) (q i).2.2⟩

lemma modes_alive (q : D → Prob) (i : D) : alive (modes q i) = q i := by
  apply Subtype.ext
  simp [modes, alive, trace_diagonal]

lemma modes_entropy (q : D → Prob) (i : D) :
    entropy (modes q i).live (modes q i).positive = negMulLog (q i) := by
  change entropy (diagonal (fun j ↦ ((if j = i then (q i : ℝ) else 0 : ℝ) : ℂ))) _ = _
  rw [diagonal_entropy (p := fun j ↦ if j = i then (q i : ℝ) else 0) (modes q i).positive]
  simp [apply_ite negMulLog]

lemma modes_pool (q : D → Prob) (w : D → ℝ) :
    pool (modes q) w = diagonal (fun j ↦ ((w j * (q j : ℝ) : ℝ) : ℂ)) := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp [pool, modes, Matrix.sum_apply, Complex.real_smul, apply_ite Complex.ofReal]
  · simp [pool, modes, Matrix.sum_apply, diagonal_apply_ne _ h]

lemma modes_joint (q : D → Prob) (w : D → ℝ) (hw : ∀ i, 0 ≤ w i) :
    chi (modes q) w = flag (modes q) w + uncertainty (fun i ↦ w i * (q i : ℝ)) := by
  have he : entropy (pool (modes q) w) (pool_positive _ _ hw) =
      ∑ i, negMulLog (w i * (q i : ℝ)) := by
    generalize_proofs h
    revert h
    rw [modes_pool]
    exact fun h ↦ diagonal_entropy (p := fun i ↦ w i * (q i : ℝ)) h
  rw [split_chi _ _ hw, he]
  simp only [uncertainty, liveMass, modes_alive, modes_entropy, sub_self, mul_zero,
    Finset.sum_const_zero, sub_zero]

/-- The dimension bound is attained whenever the surviving masses are
balanced, even if the survival probabilities differ by message. -/
lemma balanced [Nonempty D] (q : D → Prob) (w : D → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, w i * (q i : ℝ) = liveMass (modes q) w / Fintype.card D) :
    chi (modes q) w = flag (modes q) w +
      liveMass (modes q) w * log (Fintype.card D) := by
  rw [modes_joint q w hw, uncertainty]
  have hm : ∑ i, w i * (q i : ℝ) = liveMass (modes q) w := by
    simp only [liveMass, modes_alive]
  rw [hm, Finset.sum_congr rfl (fun i _ ↦ congrArg negMulLog (h i)), flat_entropy]
  ring

/-! ## B. Equality without a deadline -/

variable {S : Type*} [Nonempty D]

omit [DecidableEq D] [Nonempty D] in
/-- A message-independent continuation preserves a homogeneous terminal
charge. The charge is evaluated only on actual stops. -/
lemma preserve (P : Protocol D S) (hp : ∀ s, ∃ p, ∀ i, P.channel s i = p)
    (s : S) (w : D → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hf : IntegrableLength P s w) (f : (D → ℝ) → ℝ) {C : ℝ}
    (hb : Bounded (fun _ : S ↦ f) C)
    (hs : ∀ c : ℝ, 0 ≤ c → f (fun i ↦ c * w i) = c * f w) :
    value P (fun _ ↦ f) s w = f w := by
  have h (n : ℕ) (t : S) (c : ℝ) (hc : 0 ≤ c) :
      paid P (fun _ ↦ f) n t (fun i ↦ c * w i) =
        paid P mass n t (fun i ↦ c * w i) * f w := by
    induction n generalizing c t with
    | zero =>
      rw [paid, paid]
      split <;> simp [mass, ← Finset.mul_sum, hn, hs c hc]
    | succ n ih =>
      rw [paid, paid]
      split
      · simp only [mass, ← Finset.mul_sum, hn, hs c hc, mul_one]
      · obtain ⟨p, hq⟩ := hp t
        have hh : hit (fun i ↦ c * w i) (P.channel t) = fun i ↦ (c * (p : ℝ)) * w i := by
          funext i
          rw [hit, hq, mul_right_comm]
        have hm : miss (fun i ↦ c * w i) (P.channel t) =
            fun i ↦ (c * (1 - (p : ℝ))) * w i := by
          funext i
          rw [miss, hq, mul_right_comm]
        rw [hh, hm, ih _ _ (mul_nonneg hc p.2.1),
          ih _ _ (mul_nonneg hc (sub_nonneg.mpr p.2.2)), add_mul]
  apply tendsto_nhds_unique (value_limit P _ hb s w hw)
  have ht := (mass_limit P s w hw hf).mul_const (f w)
  rw [mass, hn, one_mul] at ht
  exact ht.congr fun n ↦ by simpa using (h n s 1 zero_le_one).symm

/-- With an independent geometric clock there is no finite deadline.
Every balanced ensemble attains both the flag and live terms exactly. -/
lemma geometric_sharp (q : D → Prob) (w : D → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (h : ∀ i, w i * (q i : ℝ) = liveMass (modes q) w / Fintype.card D)
    (p : Prob) (hp : 0 < (p : ℝ)) (hp' : (p : ℝ) < 1) :
    let P := extended (M := D) p p p
    let s := some (Feedback.Tree.stop : Feedback.Tree D)
    IntegrableLength P s w ∧ NoDeadline P s w ∧
      joint P (fun _ ↦ modes q) s w =
        meanLength P s w * capacity p p + value P (fun _ ↦ flag (modes q)) s w +
          value P (fun _ ↦ liveMass (modes q)) s w * log (Fintype.card D) := by
  let P := extended (M := D) p p p
  let s := some (Feedback.Tree.stop : Feedback.Tree D)
  obtain ⟨hf, hu, _, hi⟩ := extended_limits p p p (.stop : Feedback.Tree D)
    (k := 0) rfl w hw hn (by rwa [mix_same]) (by rwa [mix_same])
  have hc (t : Option (Feedback.Tree D)) : ∃ r, ∀ i, P.channel t i = r := by
    obtain ⟨v, hv⟩ := extended_calibrated (M := D) p p p t
    exact ⟨p, fun i ↦ (congrFun hv i).trans (mix_same p _)⟩
  have H := preserve P hc s w hw hn hf
  let x := fun _ : Option (Feedback.Tree D) ↦ modes q
  have hf' := H (flag (modes q)) (flag_bound x) (fun c _ ↦ step_scale w _ c)
  have hl := H (liveMass (modes q)) (live_bound x) (by
    intro c _
    simp only [liveMass, Finset.mul_sum, mul_assoc])
  have he := H (chi (modes q)) (memory_bound x) (by
    intro c h₀
    rw [modes_joint q _ (fun i ↦ mul_nonneg h₀ (hw i)), modes_joint q w hw, flag,
      flag, step_scale, mul_add]
    simp only [mul_assoc, scale_uncertainty])
  refine ⟨hf, hu, ?_⟩
  change totalInfo P s w + value P (fun _ ↦ chi (modes q)) s w = _
  have hz : totalInfo P s w = 0 := by simpa [detect, information, Feedback.residual] using hi
  rw [hz, zero_add, he, (capacity_zero_iff p p).mpr rfl, mul_zero, zero_add, hf', hl]
  exact balanced q w hw h

/-- Uniform pure modes with common survival achieve the survival factor
for every dimension and every loss probability, including both endpoints. -/
lemma uniform_modes (q : Prob) :
    chi (modes (fun _ : D ↦ q)) (fun _ ↦ (Fintype.card D : ℝ)⁻¹) =
      (q : ℝ) * log (Fintype.card D) := by
  have hd : (Fintype.card D : ℝ) ≠ 0 := by positivity
  have he : liveMass (modes (fun _ : D ↦ q)) (fun _ ↦ (Fintype.card D : ℝ)⁻¹) = q := by
    simp only [liveMass, modes_alive, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel_left₀ hd]
  rw [balanced _ _ (fun _ ↦ by positivity) (fun _ ↦ by rw [he, div_eq_inv_mul]),
    he, flag]
  simp only [modes_alive, constant_step, zero_add]

end GuessTrial.OpenSpin.Holevo

end
