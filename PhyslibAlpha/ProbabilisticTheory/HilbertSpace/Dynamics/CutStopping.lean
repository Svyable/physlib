/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.EntropyBracket
public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.ProbeHeight

/-!
# Stopping outside a certified balanced-cut interval

A rational diagonal trial embeds in the exact quantum grid without changing
either functional. For a cut bracket the query is decided at one explicit
depth unless it belongs to the half-open uncertainty interval.
-/

@[expose] public section
open Finset
namespace QuantumRelaxation.Grid
variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H)
variable {q : ι → ℚ} {r : ι → ι → ℚ} {m g : ℝ}
local notation "Q" => (fun i => (q i : ℝ))
local notation "R" => (fun i j => (r i j : ℝ))

include e in
lemma diagonal_pass (h : Network Q R m g) (p : ι → ℚ)
    (hp : ∀ i, 0 < (p i : ℝ)) (hn : ∑ i, (p i : ℝ) = 1) (t : ℚ) :
    passes q r t ([],p) = true ↔
      t * classicalD Q (fun i => p i) ≤ classicalI Q R (fun i => p i) := by
  have hq (i) : 0 < q i := by exact_mod_cast h.positive i
  have hb (i j) : q i * r i j = q j * r j i := by exact_mod_cast h.balance i j
  rw [passes_iff e _ _ _ _ hq hb]
  let τ := state e ([],p)
  have hp' (i) : 0 < p i := by exact_mod_cast hp i
  have he : τ.p = fun i => (p i : ℝ) := by
    funext i
    simp [τ,state,positive,hp',hn]
  have hr : read e τ = fun i => (p i : ℝ) := (funext (read_self τ)).trans he
  have hw (i j) : weights e τ i j = if i = j then 1 else 0 := by
    simp [weights,τ,state,frame,orthonormal_iff_ite.mp e.orthonormal,apply_ite]
  have hf (i) : forwardGap e τ i = 0 := by simp [forwardGap,hr,hw,ite_mul,he]
  have hd (i) : reverseGap e τ i = 0 := by simp [reverseGap,hr,hw,ite_mul,he]
  rw [production_split e τ h (state_pos e _),entropy_split e τ h.positive (state_pos e _)]
  simp only [hf,hd,hr,mul_zero,add_zero,sum_const_zero]

include e in
lemma cut_cutoff (h : Network Q R m g) {s : ι → Bool} {a ε t : ℚ}
    (hc : (s,a) ∈ Cut.brackets q r ε)
    (ht : t ≤ 2*a ∨ 4 * Cut.flux q r s < t)
    {n : ℕ} (hn : probeHeight ([],Cut.trial q r s t) ≤ n) :
    level q r t n = true ↔ (t : ℝ) ≤ optimum e Q R := by
  have hq (i) : 0 < q i := by exact_mod_cast h.positive i
  have hb (i j) : q i * r i j = q j * r j i := by exact_mod_cast h.balance i j
  have hr (i j) : 0 ≤ r i j := by exact_mod_cast h.rates i j
  have hs : ∑ i, q i = 1 := by exact_mod_cast h.norm
  obtain ⟨hbal,hl,_,_⟩ := Cut.bounds e h hc
  constructor
  · intro hh
    rcases ht with hu | hu
    · exact le_trans (by exact_mod_cast hu : (t : ℝ) ≤ 2 * (a : ℝ)) hl
    obtain ⟨hp,he,hf⟩ := Cut.trial_spec h hbal hu
    rw [level,decide_eq_true_eq] at hh
    exact (hf.not_ge ((diagonal_pass e h _ hp he t).mp
      (hh _ (mem_at_height _ (by simp) hn)))).elim
  intro hu
  by_contra hf
  rw [Bool.not_eq_true] at hf
  exact hu.not_gt ((refutation_iff e q r hq hs hr hb t).mp ⟨n,hf⟩)

end QuantumRelaxation.Grid
