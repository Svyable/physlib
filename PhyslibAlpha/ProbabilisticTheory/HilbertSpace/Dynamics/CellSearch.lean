/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Dynamics.DirectedTest

/-!
# Enumeration of minimal quantum cost cells

Search the finite integer cube and rational grid at the same depth.
Upper faces are open so a witness persists under approximation.
A minimal feasible box is occupied in its own cell. The pruned
output eventually equals the exact antichain. No stabilization
modulus is assumed or extracted.
-/

@[expose] public section
open Finset Filter Topology
namespace QuantumRelaxation.Grid
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

def seen (q : ι → ℚ) (δ : ℚ) (n : ℕ) :=
  (Fintype.piFinset (fun _ : ι × ι => range (n+1))).filter fun z =>
    ∃ c ∈ tests ι n, belowCell q δ z c = true

def prune (s : Finset (Cell ι)) :=
  s.filter fun z => ∀ w ∈ s, w ≤ z → z ≤ w

def frontier (q : ι → ℚ) (δ : ℚ) (n : ℕ) := prune (seen q δ n)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (e : OrthonormalBasis ι ℂ H) (q : ι → ℚ) (δ : ℚ)
local notation "Q" => (fun i => (q i : ℝ))

def feasible : Set (Cell ι) :=
  {z | ∃ x : Trial e Q, ∀ k, cost x k < (δ : ℝ) * z k + δ}

def corners : Set (Cell ι) := {z | Minimal (· ∈ feasible e q δ) z}

omit [DecidableEq ι] [Nontrivial ι] in
lemma corners_finite : (corners e q δ).Finite := by
  have ha : IsAntichain (· ≤ ·) (corners e q δ) := by
    intro x hx y hy hne hxy
    exact hne (le_antisymm hxy (hy.2 hx.1 hxy))
  exact ha.finite_of_partiallyWellOrderedOn
    (Set.isPWO_of_wellQuasiOrderedLE (feasible e q δ))

omit [DecidableEq ι] [Nontrivial ι] in
lemma corner_below {z : Cell ι} (hz : z ∈ feasible e q δ) :
    ∃ w ∈ corners e q δ, w ≤ z := by
  obtain ⟨w,hw,hmin⟩ := (Set.isPWO_of_wellQuasiOrderedLE (feasible e q δ)).exists_le_minimal hz
  exact ⟨w,hmin,hw⟩

variable {q δ} (hq : ∀ i, 0 < q i) (hd : 0 < δ)
include hq hd

lemma seen_sound {n : ℕ} {z : Cell ι} (hz : z ∈ seen q δ n) :
    z ∈ feasible e q δ := by
  obtain ⟨c,_,hc⟩ := (mem_filter.mp hz).2
  obtain ⟨x,_,hx⟩ := (below_iff e q hq δ hd z c).mp hc
  exact ⟨x,hx⟩

lemma seen_complete {z : Cell ι} (hz : z ∈ feasible e q δ) :
    ∀ᶠ n in atTop, z ∈ seen q δ n := by
  obtain ⟨x,hz⟩ := hz
  have hp (i) : 0 < (q i : ℝ) := by exact_mod_cast hq i
  obtain ⟨c,hl,hx⟩ := approximate_state e x.val x.property.1
  let unit := fun (k : ι × ι) i j => if (i,j) = k then (1 : ℝ) else 0
  have he (z : Trial e Q) (k : ι × ι) : cost z k =
      dissipation e z.val Q (unit k) / relative e z.val Q := by
    unfold cost unit
    congr 2
    funext i j
    split <;> simp [*]
  have ht (k) : Tendsto (fun n => dissipation e (state e (c n)) Q (unit k) /
      relative e (state e (c n)) Q) atTop (𝓝 (cost x k)) := by
    rw [he]
    exact (dissipation_limit (e := e) (r := unit k) hx hp x.property.1).div (entropy_limit hx) x.property.2.ne'
  have ha := (entropy_limit (e := e) (q := Q) hx).eventually (lt_mem_nhds x.property.2)
  have hb := eventually_all.mpr fun k => (ht k).eventually (gt_mem_nhds (hz k))
  obtain ⟨m,hm,hb'⟩ := (ha.and hb).exists
  let y : Trial e Q := ⟨state e (c m),state_pos e _,hm⟩
  have hc : belowCell q δ z (c m) = true := by
    refine (below_iff e q hq δ hd _ _).mpr ⟨y,rfl,fun k => ?_⟩
    rw [he y]
    exact hb' k
  filter_upwards [exhausts (c m) (hl m),eventually_all.mpr
    (fun k => eventually_ge_atTop (z k))] with n hn hn'
  refine mem_filter.mpr ⟨?_,c m,hn,hc⟩
  simp only [Fintype.mem_piFinset,mem_range]
  exact fun k => Nat.lt_succ_of_le (hn' k)

lemma frontier_exact :
    ∀ᶠ n in atTop, (frontier q δ n : Set (Cell ι)) = corners e q δ := by
  letI := (corners_finite e q δ).fintype
  have hall := eventually_all.mpr fun z : ↥(corners e q δ) =>
    seen_complete e hq hd z.property.1
  filter_upwards [hall] with n h
  ext z
  change z ∈ prune (seen q δ n) ↔ _
  rw [prune,mem_filter]
  constructor
  · rintro ⟨hz,hm⟩
    obtain ⟨w,hw,hle⟩ := corner_below e q δ (seen_sound e hq hd hz)
    exact (le_antisymm hle (hm w (h ⟨w,hw⟩) hle)) ▸ hw
  intro hz
  exact ⟨h ⟨z,hz⟩,fun w hw hle => hz.2 (seen_sound e hq hd hw) hle⟩

end QuantumRelaxation.Grid
