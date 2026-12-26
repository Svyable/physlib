# Svyable Physlib flagship programs

These are research priorities on [Svyable’s fork](https://github.com/Svyable/physlib).
The programs have equal standing. Each starts from an existing development and identifies
a question that would make its proofs useful in another model. Follow the linked pull
requests for current review and verification status. A fork draft does not imply upstream acceptance.

## Research programs

| Program | Current work on the fork | Next result to establish |
| --- | --- | --- |
| [Stellarator confinement and collisionless kinetic theory](PlasmaResearch.md) | [Field-line returns](https://github.com/Svyable/physlib/pull/25), [angular errors](https://github.com/Svyable/physlib/pull/34), [free streaming](https://github.com/Svyable/physlib/pull/89) | Relate a distribution transported by a return map to the particle inventory inside a chosen radial boundary. |
| Magnetohydrodynamics and plasma stability | [Shear waves](https://github.com/Svyable/physlib/pull/21), [pressure invariants](https://github.com/Svyable/physlib/pull/45), [instability thresholds](https://github.com/Svyable/physlib/pull/47) | Derive a segment energy balance with boundary flux and an explicit source for departures from ideal evolution. |
| Plasma boundaries and energy conversion | [Wall currents](https://github.com/Svyable/physlib/pull/75), [collector optimization](https://github.com/Svyable/physlib/pull/85), [recovery losses](https://github.com/Svyable/physlib/pull/87) | Turn an incident particle distribution into a bound on net delivered power including auxiliary loads. |
| Nonequilibrium thermodynamics and heat transport | [Entropy dissipation](https://github.com/Svyable/physlib/pull/59), [thermal relaxation](https://github.com/Svyable/physlib/pull/76), [connectivity](https://github.com/Svyable/physlib/pull/83) | Deduce decay to the conserved weighted mean directly from conductances and heat capacities. |
| Quantum dynamics and vacuum energetics | [Cyclic work](https://github.com/Svyable/physlib/pull/33), [moving cavity](https://github.com/Svyable/physlib/pull/69), [stress and work](https://github.com/Svyable/physlib/pull/84) | Identify sufficient regularity of a wall trajectory for convergence of total radiated energy. |
| Measurement and statistical evidence | [Quantum guessing](https://github.com/Svyable/physlib/pull/63), [adaptive stopping](https://github.com/Svyable/physlib/pull/88) | Derive a bound on false detections from the instrument model under uncertain calibration. |
| Wave reconstruction and interferometry | [Sparse arrays](https://github.com/Svyable/physlib/pull/73), [invisible wave superpositions](https://github.com/Svyable/physlib/pull/82) | Quantify how detector placement affects the error in recovering the observable part of a field. |
| Gravitation and tidal observables | [Gauge invariance](https://github.com/Svyable/physlib/pull/31), [vacuum tidal tensor](https://github.com/Svyable/physlib/pull/90) | Connect the tidal tensor to relative displacement of nearby freely falling observers. |
| Nonlinear synchronization | [Tree networks](https://github.com/Svyable/physlib/pull/23), [finite-time drift](https://github.com/Svyable/physlib/pull/81) | Characterize when cycle constraints prevent a capacity-feasible flow from representing locked phases. |

## How the confinement program connects to the others

A field line, a particle trajectory and a phase-space distribution are different objects.
The first shared result matches the angular maps of a stellarator model and periodic
free streaming at a chosen velocity. The next step is to track what leaves a region.

For a volume-preserving, invertible particle map and a chosen region, split the change
in particle number into mass entering minus mass leaving. This gives the plasma
boundary program a loss term to measure. Weighting crossings by energy gives the
collector program an input for its power budget. A wave perturbation can then be
tested against the angular error bound before drawing conclusions about radial motion.

## What counts as progress

- State the model, its inputs and the measured quantity. Keep the assumptions visible in Lean.
- Check the sharp or degenerate case, especially when extrapolating from a reduced model.
- Link the exact source revision, Lean build, axiom audit and independent kernel replay.
- Track human review and upstream acceptance separately from fork verification.
