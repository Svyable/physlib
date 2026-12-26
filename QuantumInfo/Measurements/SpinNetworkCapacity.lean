/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.Measurements.FeedbackCapacity

/-!
# Feedback capacity of a coupled spin network

One active exchange bond gives a positive and attainable short-pulse channel capacity.

## i. Overview

Two configurations differ by a swap across the selected edge. Any other
bond missing at least one of the two spins has a spectator orthogonal to
the target. The direct matrix element therefore isolates the selected tensor.
Other bonds can still affect finite-time probabilities through indirect paths.

For each observation the network is prepared afresh in the same basis state.
The two inputs are a pulse of zero duration and a pulse of fixed positive
duration. The output is a binary test for the swapped configuration with
a calibrated readout. Feedback may choose or mix these inputs after each
observed history. The calculation assumes neither persistent quantum memory
nor any particular decoding algorithm.

## ii. Key results

- `isolate` removes all other bonds from the direct exchange element.
- `active_iff` characterizes its nonvanishing in terms of the tensor entries.
- `network_capacity` gives the attained maximum for every finite depth.

## iii. Table of contents

- A. Exchange in a coupled network
- B. Feedback with repeated preparation

## iv. References

The dynamics use `QuantumInfo.Measurements.SpinTransition`. The information
theorem uses `QuantumInfo.Measurements.FeedbackCapacity`.
-/

@[expose] public section
noncomputable section

namespace GuessTrial.SpinNetwork

open Matrix Complex Filter BinaryChannel
open scoped Topology

/-! ## A. Exchange in a coupled network -/

variable {σ E : Type*} [Fintype σ] [Fintype E]

/-- The selected bond is the only link joining its two endpoints. Other links
can meet either endpoint, in either orientation. -/
def UniqueLink (b : E → Bond σ) (e : E) : Prop :=
  ∀ f, f ≠ e →
    ((b e).left ≠ (b f).left ∧ (b e).left ≠ (b f).right) ∨
    ((b e).right ≠ (b f).left ∧ (b e).right ≠ (b f).right)

/-- The initial and final configurations exchange exactly the selected spins. -/
structure Swap (d : Bond σ) (u v : Config σ) : Prop where
  ul : u d.left = 0
  vl : v d.left = 1
  ur : u d.right = 1
  vr : v d.right = 0
  rest : ∀ k, k ≠ d.left → k ≠ d.right → u k = v k

variable {b : E → Bond σ} {e : E} {u v : Config σ}

omit [Fintype σ] [Fintype E] in
lemma other_zero (hb : UniqueLink b e) (hs : Swap (b e) u v) {f : E} (hf : f ≠ e) :
    link (b f) u v = 0 := by
  rw [link, of_apply]
  split
  · rename_i he
    rcases hb f hf with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · have h := he _ hl hr
      rw [hs.ul, hs.vl] at h
      exact (zero_ne_one h).elim
    · have h := he _ hl hr
      rw [hs.ur, hs.vr] at h
      exact (one_ne_zero h).elim
  · rfl

/-- A change at both ends isolates the direct interaction even when the rest
of the graph has arbitrary hyperfine and electron-electron tensors. -/
lemma isolate (z : σ → Fin 3 → ℝ) (hb : UniqueLink b e) (hs : Swap (b e) u v) :
    hamiltonian z b u v = hamiltonian z (fun _ : Unit ↦ b e) u v := by
  simp only [hamiltonian, Matrix.add_apply, Matrix.sum_apply, Fintype.sum_unique]
  congr 1
  exact Finset.sum_eq_single e (fun f _ hf ↦ other_zero hb hs hf)
    (fun hn ↦ (hn (Finset.mem_univ e)).elim)

/-- Exact criterion for a nonzero direct exchange element. A skew part of
the transverse tensor can keep exchange active when its transverse trace vanishes. -/
lemma active_iff (z : σ → Fin 3 → ℝ) (hb : UniqueLink b e) (hs : Swap (b e) u v) :
    hamiltonian z b u v ≠ 0 ↔ (b e).tensor 0 0 + (b e).tensor 1 1 ≠ 0 ∨
      (b e).tensor 0 1 ≠ (b e).tensor 1 0 := by
  rw [isolate z hb hs, exchange _ z hs.ul hs.vl hs.ur hs.vr hs.rest]
  norm_num [ne_eq, Complex.ext_iff, sub_eq_zero]
  tauto

omit [Fintype σ] in
/-- A pair of computational basis configurations exhibiting the swap exists
for every bond, with all spectators prepared up. -/
lemma exists_swap (d : Bond σ) : ∃ x y, Swap d x y := by
  classical
  refine ⟨fun i ↦ if i = d.right then 1 else 0, fun i ↦ if i = d.left then 1 else 0,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp [d.distinct]
  · simp
  · simp
  · simp [Ne.symm d.distinct]
  · intro i hi hj
    simp [hi, hj]

/-! ## B. Feedback with repeated preparation -/

/-- Achievable information at fixed depth over all finite message priors
and all adaptive choices between the two laws, including randomized choices. -/
def attainable (a c : Prob) (k : ℕ) : Set ℝ :=
  {x | ∃ (D : Type) (_ : Fintype D) (μ : ProbDistribution D) (t : Feedback.Tree D),
    Feedback.Depth t k ∧ Feedback.Within a c t ∧
      Feedback.information t (fun i ↦ (μ i : ℝ)) = x}

/-- The full adaptive optimum is attained at each finite depth. -/
lemma greatest (a c : Prob) (k : ℕ) :
    IsGreatest (attainable a c k) (k * capacity a c) := by
  constructor
  · obtain ⟨D, inst, μ, t, hd, _, hw, hi, _⟩ := Feedback.sharp a c k
    exact ⟨D, inst, μ, t, hd, hw, hi⟩
  · rintro _ ⟨D, inst, μ, t, hd, hw, rfl⟩
    cases isEmpty_or_nonempty D with
    | inl h => simpa using μ.normalized
    | inr h => exact Feedback.fixed_le t hd hw μ

variable [DecidableEq σ]

/-- Prepare `v` again before each pulse. Test for `u` with imperfect contrast. -/
def report (z : σ → Fin 3 → ℝ) (edges : E → Bond σ) (u v : Config σ)
    (dark bright : Prob) (t : ℝ) : Prob :=
  Receptor.mix (transition _ (hamiltonian_adjoint z edges) u v t) dark bright

/-- For every sufficiently short positive pulse, using either zero or this
duration gives strictly positive per-use capacity. Even feedback cannot beat
the stated maximum with independent preparation on each use. -/
lemma network_capacity (z : σ → Fin 3 → ℝ) (hb : UniqueLink b e) (hs : Swap (b e) u v)
    (ha : (b e).tensor 0 0 + (b e).tensor 1 1 ≠ 0 ∨ (b e).tensor 0 1 ≠ (b e).tensor 1 0)
    (dark bright : Prob) (hc : dark ≠ bright) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      let p := report z b u v dark bright
      0 < capacity (p 0) (p t) ∧ ∀ k : ℕ,
        IsGreatest (attainable (p 0) (p t) k) (k * capacity (p 0) (p t)) := by
  have huv : u ≠ v := by
    intro he
    have h := hs.ul
    rw [he, hs.vl] at h
    exact one_ne_zero h
  have he := (active_iff z hb hs).mpr ha
  filter_upwards [pulse_capacity (hamiltonian_adjoint z b) huv he dark bright hc] with t ht
  exact ⟨ht, greatest _ _⟩

end GuessTrial.SpinNetwork

end
