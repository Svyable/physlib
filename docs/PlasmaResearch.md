# Stellarator confinement and collisionless kinetic theory

[All Svyable Physlib flagship programs](FlagshipPrograms.md)

**Central question.** Which properties of the magnetic geometry actually constrain
particle loss? The first task is to connect a section map to an ensemble of particles.
The long-term target is a bound on the mass escaping a specified region over a
specified time. Each step must distinguish angular recurrence from radial confinement.

## From a section map to a distribution

| Stage | Starting point | What to check |
| --- | --- | --- |
| Magnetic geometry | [#25](https://github.com/Svyable/physlib/pull/25) and [#34](https://github.com/Svyable/physlib/pull/34) | Determine the ideal advance and the minimum error allowing a return. |
| Collisionless transport | [#89](https://github.com/Svyable/physlib/pull/89) | Preserve phase volume and particle number. Determine when sampled invariance forces angular uniformity. |
| Particle inventory | Next proof | For an invertible measure-preserving step, split the change of inventory into entering and leaving mass. Check a periodic domain and an absorbing boundary separately. |
| Charged trajectories | Next model | Replace constant angular velocity with Lorentz characteristics. Prove the phase-volume assumption and quantify any reduction to a guiding centre. |
| Confinement | Long-term test | Add a radial coordinate and a physical loss boundary. Derive a finite-time escape estimate with explicit dependence on orbit error. |

[Lean source at 9912245](https://github.com/Svyable/physlib/blob/9912245e47f4a50569e156be9d0b429a3de6a3eb/PhyslibAlpha/Plasma/FreeStreaming.lean)
· [Pinned build, axiom audit, regression tests and independent replay](https://github.com/Svyable/physlib/actions/runs/51895058939)

### Why continuity in velocity matters

In [periodic free streaming](https://github.com/Svyable/physlib/blob/research/stellarator-collisionless-streaming/PhyslibAlpha/Plasma/FreeStreaming.lean),
a particle at velocity $v$ advances $tv$ turns in time $t$. For $t\ne0$, choose
$v=4\alpha/t$ to reproduce the angular map of the figure eight. An irrational tilt
forces a continuous invariant to be uniform on that slice. If a distribution is
fixed after one nonzero interval at all velocities, continuity in velocity extends
the conclusion to periodic slices and the stationary slice at zero.

For a counterexample without velocity continuity, put a nonconstant angular profile
at zero velocity and set every other slice to zero. The profile never moves.
This is a pointwise counterexample. Its support has zero Lebesgue velocity measure,
but it can carry mass under a velocity measure with an atom at zero.

The free-streaming result concerns a prescribed one-dimensional flow. The magnetic
force, self-consistent fields and radial escape require additional dynamics.

## Why start with the stellarator?

The [Princeton Plasma Physics Laboratory history](https://www.pppl.gov/about/history) dates
Project Matterhorn to 1951 and declassification of magnetic fusion research to 1958.
[Greg Hammett's archive slide](https://w3.pppl.gov/~hammett/refs/2013/Spitzer_100th_Hammett_2013.pdf#page=6)
shows the cancellation stamp on Lyman Spitzer's proposal. Spitzer's public paper
[The Stellarator Concept](https://doi.org/10.1063/1.1705883) describes the rotational
transform. The two-reflection model comes from [Braams and Stott, box 2.4, printed p. 48](https://library.psfc.mit.edu/catalog/online_pubs/conference%20proceedings/fusion%20energy%20conferences/Nuclear%20Fusion%20%28IOP%29%20half%20a%20century.pdf#page=63).

This record establishes the history of the device. The deductions below use public
mathematics. There is no claim that these particular lemmas were classified.

## Geometry and wave models

### A field line crossing the same section repeatedly

[Stellarator source](https://github.com/Svyable/physlib/blob/research/stellarator-transform/PhyslibAlpha/Plasma/Stellarator.lean)
· [fork review and checks](https://github.com/Svyable/physlib/pull/25)

Measure angles in turns. At a fixed nonzero radius, reflection in an axis at angle
$\beta$ sends $\theta$ to $2\beta-\theta$ modulo one. Composing bends at $-\alpha$
and $+\alpha$ advances the angle by $4\alpha$. Reversing the order reverses the sign.

For reduced tilt $p/q$, the first positive return takes $q/\gcd(q,4)$ circuits.
At tilt $1/12$ this is three circuits. At irrational tilt the two-sided advances
are dense. A continuous real-valued scalar preserved by one circuit is therefore
constant around the circle. This last step needs continuity. The indicator of one
dense orbit is invariant but need not be constant.

The model assumes fixed radius and prescribed bend maps. It cannot establish the
existence of nested magnetic surfaces or confinement of particles. Modern measurements
of [Wendelstein 7-X magnetic surfaces](https://www.ipp.mpg.de/4141626/w7x_nature)
illustrate why a theory of deviations from the ideal section map is useful.

### How much map error permits a return?

[Error theorem](https://github.com/Svyable/physlib/blob/research/stellarator-return-error/PhyslibAlpha/Plasma/Stellarator.lean)
· [follow-up to the ideal model](https://github.com/Svyable/physlib/pull/34)

Allow any circle map whose output at every angle differs from the ideal output by
at most $\varepsilon$ turns in shortest circle distance. For positive $n$, the
least such tolerance allowing a return after $n$ circuits is

$\varepsilon_{\min}=\frac{\operatorname{dist}(4n\alpha,\mathbb Z)}{n}.$

Each circuit adds at most one more error because a rotation preserves distances.
Conversely, distribute a shortest signed correction over all $n$ steps. The corrected
rotation now closes. At $\alpha=1/12$ and $n=2$, the ideal mismatch is $1/3$ turn,
so $1/6$ turn per step suffices and any smaller uniform bound rules out that return.

This is an existence test over possible maps. It does not guarantee a return for
a given perturbed map, or require $n$ to be the first return. A measurement error
in one observation is different from an error bound on the entire map.

### A wave propagating along a uniform magnetic field

[Shear wave source](https://github.com/Svyable/physlib/blob/research/shear-alfven-transport/PhyslibAlpha/FluidDynamics/ShearAlfven.lean)
· [fork review and checks](https://github.com/Svyable/physlib/pull/21)

For one transverse polarization, use velocity units for the magnetic perturbation $b$.
The input equations are $u_t=a b_x$ and $b_t=a u_x$ with constant Alfvén speed $a$.
For sign $\sigma=\pm1$, the combination $u-\sigma b$ at $(t,x)$ is determined
by its initial value at $x-\sigma a t$. This gives the energy at an event from
two initial samples. In the convention $E=(u^2+b^2)/2$ and $F=-aub$,

$$aE-\sigma F=\frac{a}{2}(u+\sigma b)^2.$$

The right side is twice the speed times the energy of the opposite component.
For $a>0$, saturation is equivalent to the absence of that component. At $a=0$
both sides vanish for all states. See [Fitzpatrick on MHD waves](https://farside.ph.utexas.edu/teaching/plasma/Plasmahtml/node107.html)
and [Chandran on the sign convention](https://www.bu.edu/csp/pss2012/Chandran.pdf#page=53).

## Further work with the other programs

These are proposed results. Links to fork PRs identify work in progress. The
[upstream module index](https://github.com/leanprover-community/physlib/blob/2fd49f9c6e67515d2f5cb3c760a4374ffb4fd429/PhyslibAlpha.lean)
and open contributions were checked for overlap. [Upstream #2507](https://github.com/leanprover-community/physlib/pull/2507)
proposes species and characteristic plasma scales.

| Priority | Physical question | First proof and limits |
| --- | --- | --- |
| 1 | Which apparent returns survive variable error budgets? | Extend [#34](https://github.com/Svyable/physlib/pull/34) to a sequence of maps with step-dependent tolerances. Then separate the initial and final measurement errors from the physical map errors. |
| 2 | Does the wave energy in a segment change only through its ends? | Integrate the two translated squared amplitudes in [#21](https://github.com/Svyable/physlib/pull/21). Prove the flux difference at the endpoints is the derivative of the segment energy. Test a standing wave and a single moving pulse. |
| 3 | Does collisionless transport conserve particle number? | Begin with compactly supported smooth phase densities. Integrate the Vlasov equation in velocity, prove cancellation of the Lorentz force term, and target the existing fluid continuity equation. Explicitly keep the boundary flux on bounded spatial domains. |
| 4 | When does local flux transport yield conservation over a moving surface? | Supply the differentiated flow map and differentiation under the integral for [#14](https://github.com/Svyable/physlib/pull/14). Distinguish a zero integral from pointwise vanishing of the nonideal source. |
| 5 | How robust is a magnetic mirror threshold? | Combine the guiding-centre estimates in [#19](https://github.com/Svyable/physlib/pull/19) with the loss cone criterion in [#11](https://github.com/Svyable/physlib/pull/11). Bound the uncertainty band from moment drift. A first zero alone gives no finite arrival time. |
| 6 | What pressure anisotropy destroys restoring tension? | Derive the mode equation used in [#17](https://github.com/Svyable/physlib/pull/17) from a specified anisotropic fluid closure and connect its isotropic limit to the shear wave. Keep finite-gyroradius corrections outside that claim. |

### Upstream definitions worth reusing

- [Velocity moments](https://github.com/leanprover-community/physlib/blob/master/PhyslibAlpha/KineticTheory/VelocityDistribution/Moments.lean)
  supply the pressure tensor, energy density and energy flux.
- [Fluid continuity](https://github.com/leanprover-community/physlib/blob/master/Physlib/FluidDynamics/FluidFlow/Continuity.lean)
  supplies the target statement for the zeroth velocity moment.
- [Material derivatives](https://github.com/leanprover-community/physlib/blob/master/PhyslibAlpha/FluidDynamics/FluidFlow/MaterialDerivative.lean)
  supply product and chain rules along a flow.
- [Charged particle dynamics](https://github.com/leanprover-community/physlib/blob/master/PhyslibAlpha/ClassicalMechanics/ChargedParticle/EquationOfMotion.lean)
  supply the single-particle law needed to relate the kinetic and trajectory descriptions.
