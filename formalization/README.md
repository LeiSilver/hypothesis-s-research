# What the Lean files prove

The standalone files import Lean core. The tables below identify the result each one checks in the [manuscript](../output/pdf/hypothesis_s_paper.pdf). The full proofs of Theorems 12.48–12.50 are in the manuscript. The Hardy-space operator and the two limits in Theorem 12.2 remain outside the formalization.

## Critical prime rows and cofactor correlations (Propositions 12.65–12.83)

| Step | Lean statement and scope |
| --- | --- |
| Type I and Type II | Independent screened rows with both weights, and the full Vaughan tail with the sharp product cutoff. [InverseCompletion.lean](analysis/InverseCompletion.lean) · [InverseBox.lean](analysis/InverseBox.lean) · [VaughanInverse.lean](analysis/VaughanInverse.lean) |
| Ordinary primes | `critical_prime_inverse` proves the $O(N^{.982})$ logarithmically weighted sum for $q\mid N$, $q\ge N^{.92}$ and integer endpoints up to $2N^{1.001}$. The same module checks the exponent in the manuscript's alternative Poisson bound. [PrimeInverse.lean](analysis/PrimeInverse.lean) |
| Frequencies modulo $N$ | `critical_prime_frequency` reduces each frequency to its conductor. `critical_tested_prime_frequency` permits any nonnegative dilation of the energy test. For even $N$, `stretched_tested_prime_frequency` extends the tested sum to $2N^{1.002}$ when $(h,N)\le N^{.018}$, at cost $O(N^{.983})$. [PrimeFrequency.lean](analysis/PrimeFrequency.lean) |
| Physical class sum | `energy_prime_grid_of_range` bounds the difference for each cofactor divisor by $O(N^{-1/2000})$ after normalization. `energy_prime_grid_absolute` retains the absolute $O(X^{999})$ bound up to cofactor divisor $X^2$, where $X=N^{.001}$. [PrimeGrid.lean](analysis/PrimeGrid.lean) |
| Rough cofactor and original cutoff | `even_rough_prime_grid` and `even_original_mark_band` check the even-modulus interval, both floors, the cutoff gain and the original least-prime-factor condition. The general-modulus endpoint $2N^{1.001}$ remains in `critical_original_mark_band`. For the surviving primes, `even_tail_cofactor_bound` proves $t<N^{.999}$ and `opposite_tail_marks_disjoint` rules out a contribution to both signed classes. [RoughPrimeGrid.lean](analysis/RoughPrimeGrid.lean) |
| Signed cofactor | `critical_divisor_band_sum` bounds the sum of absolute errors over prescribed divisors with independently chosen tests and classes when $DF\le N^{1/1000}$. `even_signed_original_mark_band` includes $t>D$, the least-prime-factor screen and the actual truncated Möbius divisor sum for every original $D$. [RoughPrimeGrid.lean](analysis/RoughPrimeGrid.lean) |
| Shared marks | `critical_shared_mark` identifies the common multiple and its signed unit class. `critical_unshared_row` proves uniqueness outside multiples of the input, and `mixed_labels_fit_critical` checks the actual small-input range. `critical_coprime_residue_unique` gives uniqueness of the signed input and cofactor for congruent primes across different heights after the coprimality restriction. [SharedPrimeMark.lean](analysis/SharedPrimeMark.lean) |
| Divisible cofactor rows | `critical_mangoldt_tail` controls the absolute prime-power error on actual pairs in one unit class. `signed_mangoldt_tail` verifies the original Möbius weight and energy test. `shared_signed_complement` proves the productwise identity, including the strict cofactor cutoff. [SharedMarkComplement.lean](analysis/SharedMarkComplement.lean) |
| Cancellation across small inputs | `critical_shared_prime_at_height` keeps the gain from $1/\sqrt W$ for prescribed divisors up to $X^{1.98}$. `critical_shared_prime_cancellation` gives the uniform bound. `mixed_shared_critical_packets` sums absolute errors across inputs and half-dyadic heights. `mixed_prime_base_filter` identifies the surviving coprime cofactors. [SharedMarkCancellation.lean](analysis/SharedMarkCancellation.lean) |
| Prime counts in fixed blocks | `surviving_band_by_cofactor` transposes the original surviving band. `critical_signed_block_table` bounds the two-class approximation error, and `mixed_block_table_packets` sums it over small inputs and critical heights. [CriticalPrimeBlocks.lean](analysis/CriticalPrimeBlocks.lean) |
| Power-free cofactors | `critical_power_free_tail` estimates the signed row with an exact power-free sieve. `marked_squarefree_product` checks that the underlying product is squarefree. `critical_power_free_blocks` permits squarefree or cubefree cofactors throughout the critical range, and `mixed_power_free_packets` bounds the total error by $O(N^{-.00044})$. [PowerFreePrimeTail.lean](analysis/PowerFreePrimeTail.lean) |
| Packet variance | `packet_profile_duality` constructs a maximizing energy test. `power_table_product_grid` computes its squared table norm on the common product grid. `critical_signed_packet_variance` and `mixed_packet_variances` bound the discrepancy for the original signed tails. [PacketVariance.lean](analysis/PacketVariance.lean) |
| Weighted counts in product intervals | `product_cell_freezing` bounds the sampling error on any subset of a physical row. `signed_product_cell_variance` controls the original packet norm and the number of intervals. `mixed_product_cell_packets` checks the logarithmic resolution and summed error over the full critical family at $D=1$. [ProductCellVariance.lean](analysis/ProductCellVariance.lean) |
| Positive rough counts at every critical height | `critical_prime_cutoff_stability` controls the Möbius cutoff. `critical_common_input_row` and `mixed_input_screen_packets` remove products with a small prime factor up to the full input limit. `input_screen_product_factors` and `input_screen_mark_separation` check which products and prime residues can survive. `mixed_input_screen_cell_norms` compares the original energy norms to the screened cell variances. [CriticalRoughTail.lean](analysis/CriticalRoughTail.lean) |
| Cofactor correlations in the screened variance | `screened_profile_by_cofactor` regroups the product-cell profile exactly. `projected_same_cofactor_energy` bounds the squared cofactor slices with the projected weight envelope, and `projected_same_cofactor_packets` sums the square roots of their integrals over half-dyadic heights. `critical_large_gcd_pairs` checks the full-range power saving for the absolute contribution of pairs with gcd above $\lceil N^{0.002}\rceil$. [CofactorVariance.lean](analysis/CofactorVariance.lean) |
| Coprime pairs in the original signed packets | `critical_divisor_square_energy` bounds divisor-row squares weighted by the divisor count. `critical_tested_gcd_form` handles every bounded function of the gcd. `mixed_coprime_packet_norms` verifies the sum of norm errors at every large even modulus for the original Möbius cutoffs and test positions. [CoprimePacket.lean](analysis/CoprimePacket.lean) |
| Short relations between prime marks | `mixed_base_filtered_packet_norms` verifies the summed error for the common maximal cutoff and the simultaneous coprimality restrictions. `primitive_packet_mark_separation` and `mixed_disjoint_mark_multiples` verify the exact relation and the excluded multiplier range on the surviving records. `primitive_mark_additive_orders` bounds both reduced denominators of their scaled sums and differences. [CoprimePacket.lean](analysis/CoprimePacket.lean) · [Integer ratio proof](analysis/SharedPrimeMark.lean) |
| Conditions chosen by each right cofactor | The module verifies the estimate for bounded divisor weights, the sum of absolute discrepancies over right cofactors, the comparison with the original critical norms and the fixed-width diagonal exclusion. [ConditionalCofactor.lean](analysis/ConditionalCofactor.lean) |
| Height cutoff and sparse pairs | `critical_filtered_cutoff_comparison` bounds the change of the signed linear sum. `height_cutoff_mark_cap` bounds the surviving right primes. `sparse_cofactor_record_mass` sums absolute weights before any cancellation. `mixed_sparse_cofactor_packets` compares the remaining pair norms with the original ones at all critical heights. [SparseCofactorPairs.lean](analysis/SparseCofactorPairs.lean) |
| Additive twists at a fixed modulus | `mixed_mark_twist_mean` places each energy supremum inside the twist average. `twist_exception_fraction` gives the exceptional proportion. `mixed_zero_mark_twist` compares the untwisted norm with the original critical norm. [AdditiveTwistPacket.lean](analysis/AdditiveTwistPacket.lean) |
| Untwisted long products | `critical_long_product_variation` bounds the sum of absolute row errors. `mixed_long_product_norm` compares the original critical norms across all heights with the long-product norms of Proposition 12.80. [CriticalLongProduct.lean](analysis/CriticalLongProduct.lean) |
| Large prime powers in the full product | `critical_large_power_products` counts discarded integers in each unit class. `long_product_prime_factor` proves primality and coprimality of the surviving factor. `mixed_power_screen_norm` compares the original norms with the screened norms of Proposition 12.81, taking each energy supremum before summing. [LongProductPowers.lean](analysis/LongProductPowers.lean) |
| Cancellation on a wider prime interval | [PrimeFrequency.lean](analysis/PrimeFrequency.lean) lifts to a larger even modulus. [PrimeGrid.lean](analysis/PrimeGrid.lean) counts the primes affected by the twelve shifts. [RoughPrimeGrid.lean](analysis/RoughPrimeGrid.lean) proves the signed estimate for every subinterval, and [WidePrimeBand.lean](analysis/WidePrimeBand.lean) checks the summed norm comparison in Proposition 12.82 with independently chosen upper endpoints. |
| Cofactor support in Fourier inversion | Proposition 12.83 extends the preceding comparison to $2N^{1.014}$. The Type I estimate in [InverseCompletion.lean](analysis/InverseCompletion.lean) uses the fourth power before bounding the conductor. [PrimeFrequency.lean](analysis/PrimeFrequency.lean) proves the tested estimate for the longer interval. [PrimeGrid.lean](analysis/PrimeGrid.lean) uses a different shift length on each subinterval. The signed and norm statements above include the extended endpoint. |

[CofactorRows.lean](analysis/CofactorRows.lean) uses mathlib to prove both estimates of Proposition 12.51. `packet_mark_discrepancy` gives the weighted bound for arbitrary pairs of residues and `fourth_power_mark_band` proves the normalized bound at $W=N^4$ with the stated ranges of $R$ and $Z$. The same file verifies enumeration of each residue class and vanishing of every omitted sample.

Proposition 12.52 is `weighted_grid_energy_band` in [MixedPrimeBand.lean](analysis/MixedPrimeBand.lean). For $Q\le NX^b$, $b\ge1/2$, it retains the sum of $\sqrt e$ over the chosen sieve indices. The specializations `variable_height_energy_band` and `fourth_power_energy_band` give the earlier bounds. The Fourier estimate is `prime_row_energy` in [PrimeSpacing.lean](analysis/PrimeSpacing.lean).

Corollary 12.53 is `extended_rough_prime_packet` in [RoughPrimePacket.lean](analysis/RoughPrimePacket.lean). It bounds the difference between the two integer counts, including coprimality and prime weights, for every $X\ge N^{1/1500}$. The proof uses `weighted_rough_prime_packet` and $\sum_{e\mid M}\sqrt e\le2M$. The declarations `extended_mixed_cutoff_gain` and `extended_cutoff_gain` compare the real endpoints with Theorem 12.50 and the narrower band respectively. The stronger error on that narrower band is `high_rough_prime_packet`.

Proposition 12.54 is in [SquarefreePacket.lean](analysis/SquarefreePacket.lean). `squarefree_marked_packet` and `critical_squarefree_packet_limit` bound the total weight discarded in one unit class when the samples must be squarefree. `truncated_squarefree_marked_packet` expands the squarefree count in square-divisibility rows and bounds the omitted tail. `critical_squarefree_row_comparison` proves the normalized two-class estimate. The declaration `critical_squarefree_cutoff_rate` gives the power bound at the cutoff from Theorem 12.50.

Proposition 12.55 is `resieved_marked_packet` in [CutSieve.lean](analysis/CutSieve.lean). It compares the weighted count in one unit class with the signed sum of divisibility rows. The subset index in Lean represents its squarefree product of primes. `cutoff_mask_boundary` bounds the pointwise error and `rough_cutoff_packet` sums its absolute value over the class. The critical height interval and floor in the choice of $y$ are verified by `critical_roughness_parameters`.

Proposition 12.56 is `critical_dyadic_roughness_packet` in the same module. Its statement uses the Möbius sum over the actual divisors of the sieve product and includes the divisor cutoff, the normalized error for arbitrary complex sample weights, and the bound on the length of the prime factor list with multiplicity. The underlying estimate for arbitrary dyadic sieve parameters is `dyadic_roughness_packet`.

Proposition 12.57 is in [SemiprimePacket.lean](analysis/SemiprimePacket.lean). `critical_prime_cofactor_mass` bounds the sum of absolute weights in one unit class for any set of cofactors. `critical_semiprime_band_union` bounds a finite union of prime cofactor intervals by the sum of reciprocal distances of their indices to $0$ and $\lfloor\log_2 N\rfloor$. Both results use `prime_count_on_grid`, which bounds the prime count on the actual progression by a quadratic sieve.

Proposition 12.58 is `critical_semiprime_positive_density` in [SemiprimeDensity.lean](analysis/SemiprimeDensity.lean). It verifies the shared choice of product interval, the class proportion and the normalized lower bound for every modulus in the stated range.

### The prime discrepancy at critical height

| Proposition | Lean declarations | Estimate proved |
| --- | --- | --- |
| [12.59](analysis/SignedCofactor.lean) | `critical_long_mark_prefix`, `critical_long_mark_energy` | Removes short divisors of the prime-marked factor, first on prefixes and then for tests with first-derivative energy at most one. |
| [12.60](analysis/VaughanPacket.lean) | `critical_vaughan_prefix`, `critical_vaughan_energy`, `critical_rough_vaughan_energy` | Expands the mark with independent cutoffs and bounds the error at the stated dyadic parameters and real endpoints. |
| [12.61](analysis/VaughanPacket.lean) | `product_band_energy`, `critical_long_product_energy` | Bounds the contribution from $qb\le K$ and compares the remaining sum with the ordinary-prime mark. |
| [12.62](analysis/PrimeProduct.lean) | `critical_product_power_loss`, `critical_prime_product_energy`, `prime_product_coprime` | Bounds the absolute weight of deleted products in each unit class and the tested error. The surviving marked prime occurs once. |
| [12.63](analysis/RoughComposite.lean) | `critical_composite_complement`, `critical_squarefree_composite_complement`, `critical_composite_factor_count` | Bounds the sum of absolute errors over cofactor rows. For two fixed classes and rough cofactors it suffices to count squarefree products. Each has at most $64\,000\,004J$ prime factors and, for $q>1$ and composite $n$, at least three distinct prime factors. |
| [12.64](analysis/RoughComposite.lean) | `critical_composite_many_factors`, `critical_many_factor_rows`, `critical_factor_cutoff_parameter`, `critical_composite_tail_error` | Bounds the total weight of products above the factor-count threshold in each unit class, including every cofactor representation, and verifies the growing parameter and the two-class error after testing. |

## Checking the modules

With Elan and Python 3 installed, prepare the pinned mathlib dependencies once. From `formalization/analysis`, run

```sh
lake exe cache get Mathlib.Analysis.Complex.Basic Mathlib.Analysis.Calculus.Deriv.Comp Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.Analysis.Calculus.MeanValue Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar Mathlib.Algebra.Order.Chebyshev Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic Mathlib.MeasureTheory.Measure.Lebesgue.Basic Mathlib.NumberTheory.ArithmeticFunction.Moebius Mathlib.NumberTheory.Chebyshev Mathlib.Analysis.PSeries Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics Mathlib.Data.Int.CardIntervalMod Mathlib.NumberTheory.Harmonic.Bounds
```

From the repository root, run `python formalization/check.py`. Elan selects the version in [lean-toolchain](../lean-toolchain). The checker treats warnings as errors and reads the axiom report for every public theorem. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Individual core files can be checked directly, for example with `lean -DwarningAsError=true formalization/LeastPrimeSplit.lean`.

## Congruence lines, finite grids and arithmetic cutoffs

| Module and example declaration | Use in the paper |
| --- | --- |
| [MacroscopicLines.lean](MacroscopicLines.lean)<br>`half_cell_sum_not_multiple` | Checks the isolation of the two line types in an open half-modulus cell in Theorem 3.2. |
| [CriticalCollar.lean](CriticalCollar.lean)<br>`reflection_discriminant` | Verifies the discriminant identity, vertex exclusion and separation inequalities for the line geometry in §9.3. The sieve estimates and the operator comparison are proved analytically in that section. |
| [CenteredProduct.lean](CenteredProduct.lean)<br>`centered_product_collar` | Checks the boundary collar for shifting the product test in Theorem 9.4. |
| [CriticalPrefix.lean](CriticalPrefix.lean)<br>`rectangle_eq_four_prefixes` | Verifies the four-prefix identity and the dyadic index counts in §9.4. |
| [ResidueBlocks.lean](ResidueBlocks.lean)<br>`residue_count_in_blocks` | Checks the two-residue count bound through the incomplete period used in Theorem 9.5. |
| [ProgressionLocalDensity.lean](ProgressionLocalDensity.lean)<br>`progression_exponent_step` | Checks the exponent changes and compatibility cases in the local progression densities of Theorem 9.9. |
| [DyadicIntervalBoundary.lean](DyadicIntervalBoundary.lean)<br>`maximal_block_has_boundary` | Checks the endpoint assignment and uniqueness at each scale used in Lemma 9.12. |
| [SquarefreeFactors.lean](SquarefreeFactors.lean)<br>`square_of_common_divisor_dvd_product` | Checks that the factors of a squarefree value are squarefree and share no nontrivial common divisor in Eq. 9.19. |
| [TruncatedInclusionExclusion.lean](TruncatedInclusionExclusion.lean)<br>`rough_indicator_brackets` | Gives the error bound by the next binomial coefficient in Eq. 9.24 and the odd lower and even upper bounds for the roughness indicator in Theorem 12.45. |
| [CriticalFourierWindow.lean](CriticalFourierWindow.lean)<br>`line_inside_window` | Checks that the clipping retains every point on a signed line and that discrete frequency sampling detects exact line membership in Eq. 9.30. |

## Zeros and conductors

| Module and example declaration | Use in the paper |
| --- | --- |
| [ConductorMoments.lean](ConductorMoments.lean)<br>`weighted_moment_eq_tail_increments` | Checks the finite tail-increment identity for rational weights and the product support bound used in the proof of Theorem 10.8. |
| [ConductorInclusionExclusion.lean](ConductorInclusionExclusion.lean)<br>`signedSubsetSum_product` | Checks the signed subset identity, the uniqueness of the local loss, and the lattice bound for the moving threshold in Theorem 10.9. |
| [ZeroGapBins.lean](ZeroGapBins.lean)<br>`bin_dist_le_scaled_gap` | Checks the bin-index range for short gaps and the elementary quadratic bound for summation at a fixed bin offset in Theorem 10.10. |
| [ZeroConcentration.lean](ZeroConcentration.lean)<br>`selected_count_le_probe_mass` | Checks the finite lower bound from nonnegative weights and its transfer through a signed error in Theorem 10.11. |
| [PrimorialModel.lean](PrimorialModel.lean)<br>`twice_trapezoidal_sum_endpoints` | Checks the discrete trapezoidal endpoint identity used in the proof of Theorem 10.13. |
| [DivisorGrid.lean](DivisorGrid.lean)<br>`shift_bound_above_divisor_cutoff` | Checks the finite shift cutoff and the right-endpoint grid index for rational samples in Theorem 10.15. |
| [PairHeightSymmetry.lean](PairHeightSymmetry.lean)<br>`finitePairSum_transpose` | Checks the interchange of the two zero-label sums and the height symmetrization used in Eq. 10.47. |
| [EulerOrthogonality.lean](EulerOrthogonality.lean)<br>`residual_modulus_square_bound` | Checks the size of the residual modulus and the diagonal residue identity used in Eq. 10.59. |

## Averages and fixed-modulus criteria

| Module and example declaration | Use in the paper |
| --- | --- |
| [DivisorMoment.lean](DivisorMoment.lean)<br>`divisor_allocation_sums_to_exponent` | Checks the prime-exponent injection for the divisor moment in Lemma 11.5. |

## Progression profiles and divisor identities

| Module and example declaration | Use in the paper |
| --- | --- |
| [CriticalArithmetic.lean](CriticalArithmetic.lean)<br>`difference_branch_iff` | Verifies the two congruence branches and the reduced proper-power threshold in Theorem 13.2. |
| [PrefixPersistence.lean](PrefixPersistence.lean)<br>`peak_times_length_le_twice_sum` | Checks the finite sum version of the large-prefix estimate used in Theorem 13.4. |
| [ProductGridCell.lean](ProductGridCell.lean)<br>`product_grid_cell_collar` | Checks the product variation in a cell meeting the cap boundary in Theorem 13.6. |
| [TypeIIDeterminant.lean](TypeIIDeterminant.lean)<br>`common_divisor_of_affine_values` | Checks the common-divisor test and the transfer through an invertible slope in Theorem 13.8. |
| [AdditiveDenominator.lean](AdditiveDenominator.lean)<br>`additive_denominator_cross_product` | Checks the reduced-fraction identity and the cofactor cutoff in the frequency grid of Theorem 13.10. |
| [AdditivePairOrder.lean](AdditivePairOrder.lean)<br>`common_denominator_bound` | Checks the common-divisor bound for reduced denominators and the permutation of residues used in Theorem 13.11. |
| [PeriodicModulus.lean](PeriodicModulus.lean)<br>`periodic_modulus_factorization` | Checks the factorization of the modulus and the congruence used to hold the periodic weight constant in Theorem 13.12. |
| [ReducedSlopeModulus.lean](ReducedSlopeModulus.lean)<br>`slope_reduced_denominator` | Checks the effective denominator of $bN/q$ and the cofactor divisibility in Theorem 13.14. It also checks that $r=q/(q,N)$ divides every $m$ such that $q\mid Nm$, the divisor grouping used in Theorem 13.15. The same file checks the divisor constraint and conductor bound used in the coefficient grouping of Theorem 13.16, and the circular spacing numerator in Theorem 13.17. |
| [SignedProgressionLocal.lean](SignedProgressionLocal.lean)<br>`signed_progression_root` | Checks the local root and slope conditions used in Eq. 13.17 and the reflection of slope residues in Theorem 13.13. |
| [FareyArcPartition.lean](FareyArcPartition.lean)<br>`overlapping_arcs_determinant_one` | Checks the determinant-one overlap criterion for integer $K$, the denominator bound for an intermediate fraction, and the neighbor congruences used in Proposition 13.19. |
| [ShortTypeIResidues.lean](ShortTypeIResidues.lean)<br>`short_divisor_residue_injective` | Checks the short-divisor residue injection and the combined screening period in Theorem 13.22. |
| [ComplementaryPoisson.lean](ComplementaryPoisson.lean)<br>`completion_gcd_dvd_screen_multiple` | Checks the common-divisor bound, reduction to a unit multiplier, inverse residue, and determinant divisibility in Theorem 13.23. |
| [FlatArcCancellation.lean](FlatArcCancellation.lean)<br>`reciprocity_numerator_divisible_each` | Checks the reciprocity divisibilities and the reflection of the two slope weights used in Theorem 13.24. |
| [ClippedArcCancellation.lean](ClippedArcCancellation.lean)<br>`clipped_inverse_branch_identity` | Checks the branch identity, reflected congruence, and inverse displacement used in Theorem 13.25. |
| [ComplementaryDivisor.lean](ComplementaryDivisor.lean)<br>`complementary_divisor_cutoff` | Proves the strict cutoff on natural numbers and recovers one integer sign given the product and square-one hypotheses in Eq. 13.25. |
| [DoubleCompletion.lean](DoubleCompletion.lean)<br>`cleared_double_completion_phase` | Checks the cleared phase identity and the congruence used to change a branch representative in Theorem 13.26. |
| [DoubleZeroReconstruction.lean](DoubleZeroReconstruction.lean)<br>`reconstructed_divisor_condition` | Verifies the reduced divisibility condition and the divisor regrouping in Theorem 13.27. |
| [TransitionPeriod.lean](TransitionPeriod.lean)<br>`transition_period_exponent` | Checks the prime-power exponent bound, the scaled inverse congruences and the reflected progression identity used in Theorem 13.29. |
| [InverseMobius.lean](InverseMobius.lean)<br>`inverse_sum_gives_hyperbola` | Checks the modular and factorization identities for the inverse-sum energy bound and the screen congruence used in Theorem 13.31, Theorem 13.32. |
| [LeastPrimeSplit.lean](LeastPrimeSplit.lean)<br>`divisor_split_at_prime` | Checks the disjoint splitting of divisors at the extracted prime. It also checks the logarithm multiplicities in the five- and six-prime weights and the product inequality used for the factor count in Proposition 13.35, Proposition 13.36. The pair weights are encoded by integer lists. The manuscript applies the multiplicities to logarithms. |
| [ConductorPairSampling.lean](ConductorPairSampling.lean)<br>`sampling_factor_dvd_conductor_cofactor` | Checks the cofactor bound and the simultaneous divisibility and quotient identities in Eq. 13.69. |
