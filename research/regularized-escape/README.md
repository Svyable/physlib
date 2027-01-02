# Regularized interaction and bounded finite-horizon motion

The theorem is an elementary rigorous counterpoint under a changed hypothesis, not a
refutation of the unregularized point-mass result. Motivated by OpenAI family 391,
[Paper I](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Sharp-phase-volume-thresholds-for-Newtonian-explosion-and-superhyperbolic-escape-December-29-2026/paper.pdf).

On a half-open interval [0,T), for a finite set of masses m_i>0 and normed real
coordinate space, assume total energy sum_i m_i ||v_i||²/2 + U = H, U ≥ L,
and the actual derivatives within the interval are v_i. Then each speed is
bounded by sqrt(2(H-L)/m_i); the native mean-value theorem gives
||x_i(t)-x_i(0)|| ≤ t sqrt(2(H-L)/m_i). One finite R controls every position and
every pair separation by 2R. This excludes positional escape under precisely
these premises, not acceleration blow-up or failure of ODE continuation.

Plummer softening eps>0, G≥0 and nonnegative masses gives the sharp pair floor
-Gm_i m_j/eps, attained at zero separation; a finite supplied pair set preserves
a constant total floor. The direct Plummer specialization still assumes energy
conservation and trajectory differentiability, not derived force dynamics.
Native Physlib NewtonianSystem.kineticEnergy speed client uses its actual particle
mass/velocity and kinetic-energy sum.

Dropping the floor: for v arbitrary positive use separation r=2/v². The point
potential -1/r cancels the scalar kinetic energy v²/2 despite unbounded speed.
These are instantaneous algebraic states; no claim of an explosion trajectory.
The one-mass constant-speed fixtures witness sharpness of the energy and
kinematic bounds.

Independent integer controls: 4,119,375 mass/speed/slack cases, 41,040 exact
Pythagorean-denominator softening floor comparisons, 201 point cancellation
boundary cases, no mismatches. No simulation or empirical finite-size validation.
Native warning-fatal Lean source and regression compilation, 19 named standard-only audits,
and two independent fresh kernel replays passed; classical energy and
Plummer regularization, not new physical priority. AI-assisted.

## Exact verification receipt

- [Native Physlib semantic source 15cf0c8deee1ae0b7eb5c72d544b9318f2c6dd9e](https://github.com/Svyable/physlib/commit/15cf0c8deee1ae0b7eb5c72d544b9318f2c6dd9e), based on `c998a537b81322e35af78a2465f0e9de2b4d6252`.
- Production Git blob `ee0856e4bf6543b3b088885c96f06a8ca13ecad3`; regression Git blob `81d1cf35baee80f1211908b2e3f5ad3314ffe8f2`.
- [Independent native verifier a7b507ae36828ec979189d2fa858c46454460870](https://github.com/Svyable/ComputeLib/commit/a7b507ae36828ec979189d2fa858c46454460870), exact [run 53332504086, job 165166090836](https://github.com/Svyable/ComputeLib/actions/runs/53332504086/job/165166090836): 7455 native build jobs, warning-fatal production and regression, all 19 named standard axioms, both fresh independent kernel replays. Every job step concluded success.
- Native toolchain Lean 4.37.1, Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, exact manifest Git blob `c796a9b2ee7a8ffc3917e0a1de9b719374a10240`. Actual native kinetic-energy donor `6042702c08195f5b74cf52cccd6e0b418d700729`.

The ordinary fork integration must preserve these proof bytes; this focused receipt does not certify the entire PhyslibAlpha umbrella or upstream repository.
