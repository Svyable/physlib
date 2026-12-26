/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import QuantumInfo.ClassicalInfo.RetainedGuessing
public import QuantumInfo.Measurements.NoSignalling

/-!
# Calibrating remote guessing experiments

A local measurement cannot improve the expected rank of a uniformly chosen remote operation.

## i. Overview

Two laboratories share a fixed joint state. An input selects the first laboratory's
channel. The second laboratory applies a fixed channel and measures its own output.
It can rank all inputs using any function of the observed outcome.

The outcome need not itself be a guess. Even after discarding trials according to the
local outcome, every decoder performs at chance. A filter with access to the input
can behave differently, as shown by `DMChannel.uniform_match_filter`.

## ii. Key results

- `POVM.optimalGuessProb_remoteChannel` computes the best guessing probability.
- `POVM.rankScore_remoteChannel` calibrates any score on ranks.
- `POVM.retainedHitProb_remoteChannel` handles selection by local outcome.

## iii. Table of contents

- A. The observed channel
- B. Guessing and selection

## iv. References

* None.

-/

@[expose] public section

noncomputable section

namespace POVM

variable {A B C D I O : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype O]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  (E : POVM O D) (ρ : MState (A × C)) (L : I → CPTPMap A B) (N : CPTPMap C D)

/-! ## A. The observed channel -/

/-- The classical channel from a remote choice to the receiver's local measurement outcome. -/
def remoteChannel : DMChannel I O where
  symb_dist i := E.measure ((L i ⊗ᶜᵖ N) ρ).traceLeft

/-- All choices induce the same output law, even with an entangled initial state. -/
lemma remoteChannel_constant (i j : I) :
    (E.remoteChannel ρ L N).symb_dist i = (E.remoteChannel ρ L N).symb_dist j := by
  simp only [remoteChannel, measure_traceLeft_prod]

/-! ## B. Guessing and selection -/

variable [Fintype I] [Nonempty I]

/-- Even the best decoder has only the prior success probability. -/
lemma optimalGuessProb_remoteChannel :
    (E.remoteChannel ρ L N).optimalGuessProb = 1 / (Fintype.card I : ℝ) :=
  (DMChannel.optimalGuessProb_eq_iff _).mpr (E.remoteChannel_constant ρ L N)

/-- Any ranking based on the receiver's outcome has the uniform mean score. -/
lemma rankScore_remoteChannel {R : Type*} [Fintype R] (order : O → R ≃ I) (score : R → ℝ) :
    (E.remoteChannel ρ L N).rankScore order score = (∑ r, score r) / (Fintype.card I : ℝ) :=
  DMChannel.rankScore_eq_of_constant _ order score (E.remoteChannel_constant ρ L N)

/-- Local outcome selection alone cannot lift the conditional hit rate above chance. -/
lemma retainedHitProb_remoteChannel (w : O → Prob) (g : O → I)
    (hp : 0 < (E.remoteChannel ρ L N).retentionProb (fun _ => w)) :
    (E.remoteChannel ρ L N).retainedHitProb (fun _ => w) g /
      (E.remoteChannel ρ L N).retentionProb (fun _ => w) = 1 / (Fintype.card I : ℝ) :=
  DMChannel.retainedHitProb_div_eq _ (E.remoteChannel_constant ρ L N) w g hp

end POVM
