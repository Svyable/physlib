# Independent activated escape

## Abstract (Alpha)

For independent first-order escape channels with fixed barriers and attempt frequencies,
the hazard is the sum of Arrhenius rates. Piecewise constant intervals accumulate hazards
additively and their survival factors multiply. The sum of rates is convex in inverse
temperature, and strictly convex if an active channel has a nonzero barrier. At fixed
duration-weighted inverse temperature these results give an exact survival certificate.

## Content (Alpha)

The total rate uses the Arrhenius expression {1} with independent channels as in the
original screening model. {2} The rate and survival are finite real expressions. [1] Multiplication of
survival factors agrees with exponentiating minus the cumulative hazard. [2]
The total rate is convex, [3] hence Jensen gives a constant-inverse-temperature
schedule with at least as much survival as any duration-weighted schedule. [4]
With a genuine activated channel and distinct inverse temperatures on positive-duration
intervals, that improvement is strict. [5] The zero-barrier boundary has equality
for every schedule. [6] The inverse temperature follows the native Physlib
temperature convention; [7] averaging temperature itself instead is invalid, as an
exact positive-barrier counterexample shows. [8]

## Lean References

1. Physlib/StatisticalMechanics/ActivatedEscape/Basic.lean — `escapeRate`, `survival`,
   `scheduleSurvival`
2. Physlib/StatisticalMechanics/ActivatedEscape/Basic.lean — `scheduleSurvival_eq_exp`
3. Physlib/StatisticalMechanics/ActivatedEscape/Basic.lean — `escapeRate_convex`,
   `escapeRate_strictConvex`
4. Physlib/StatisticalMechanics/ActivatedEscape/Basic.lean — `scheduleSurvival_le_constant`
5. Physlib/StatisticalMechanics/ActivatedEscape/Basic.lean — `scheduleSurvival_lt_constant`
6. Physlib/StatisticalMechanics/ActivatedEscape/Basic.lean — `scheduleSurvival_zero_barriers_eq_constant`
7. Physlib/StatisticalMechanics/ActivatedEscape/Basic.lean — `escapeRateAtTemperature_eq`
8. Physlib/StatisticalMechanics/ActivatedEscape/Basic.lean — `temperature_average_counterexample`

## References

1. IUPAC Gold Book, Arrhenius equation, https://doi.org/10.1351/goldbook.A00446.
2. Original screening motivation: Svyable/super-materials, retention.py,
  commit dbdde33eb2f9d6db9fa0aa79ab98bed58a4a9c42.
