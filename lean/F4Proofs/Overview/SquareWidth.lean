import F4Proofs.Width.Width724
import F4Proofs.Width.Width300
import F4Proofs.Width.OuterDegrees
import F4Proofs.Width.DegreeBands
import F4Proofs.Mirror.CurvatureCertificate
import F4Proofs.Closure.ExceptionalSteps
import F4Proofs.Width.PeakRate
import F4Proofs.Finite.Checks.AlertWitness
import F4Proofs.Closure.SmoothClosure
import F4Proofs.Finite.Checks.AlertGap
import F4Proofs.Finite.Checks.M4bCell
import F4Proofs.Affine.AffineReturnBounds

open F4Support.SquareMQ

#print axioms standard_iff_rank_windows
#print axioms minimal_rank_window
#print axioms divisor_rank_le
#print axioms square_reflection
#print axioms square_envelope_two
#print axioms reach_last_power
#print axioms width_through_252
#print axioms width_through_300
#print axioms width_of_divisor_check
#print axioms cutoff_of_long_span
#print axioms width_of_relevant_prefix_checks
#print axioms width_eight_twenty_fifths
#print axioms width_nine_twenty_fifths
#print axioms codimension_of_long_span
#print axioms width_of_long_prefix_checks
#print axioms width_of_exponent_pair_checks
#print axioms exponent_pair_row_724
#print axioms width_724
#print axioms no_divisor_row_724
#print axioms width_through_251
#print axioms width_252_outside_middle
#print axioms scalar_obstruction_252
#print axioms width_outer_degrees
#print axioms width_of_exceptional_cells
#print axioms threshold_rise
#print axioms squareMQWidth_of_defect
#print axioms witnessEnvelope_step
#print axioms reach_witnessEnvelope
#print axioms squareMQWidth_of_mirror_and_ranks
#print axioms smoothHeight_order_difference
#print axioms mirrorRoots_exist
#print axioms firstRoot_cutoff
#print axioms smoothHeight_peak
#print axioms smoothMirror_floor
#print axioms smoothMirror_endpoint
#print axioms actual_mirror_samples
#print axioms squareMQWidth_of_smooth_row_bounds
#print axioms mirror_span_regimes
#print axioms mirror_order_parameters
#print axioms krawtchoukFactor_recurrence
#print axioms smoothHeight_first_root_ratio
#print axioms mirrorRoots_sum
#print axioms logGammaSlope_deriv_lower
#print axioms logGammaSlope_hasDerivAt_series
#print axioms smoothHeight_order_one_curvature
#print axioms smoothHeight_endpoint_curvature
#print axioms smoothHeight_right_curvature
#print axioms mirrorLogHeight_curvature
#print axioms mirrorDisplacement_at_peak
#print axioms mirrorPairComparison_of_third_deriv
#print axioms mirrorDisplacement_strictConvex_of_pair_comparison
#print axioms squareMQWidth_of_pair_comparisons
#print axioms mirrorLogHeight_third
#print axioms mirrorLogHeight_third_strictAnti
#print axioms smoothHeight_negative_left_curvature
#print axioms inflectionMargin_strictAnti
#print axioms left_pole_bound_of_zero_test
#print axioms squareMQWidth_of_curvature_zero_and_ranks
#print axioms gammaPowerSum_three_difference_bounds
#print axioms rootPowerSum_cube_bounds
#print axioms curvature_zero_location
#print axioms curvatureRadicalBounds_of_regime
#print axioms inflectionMargin_at_curvature_zero
#print axioms mirrorDisplacement_strictConvex
#print axioms squareMQWidth_of_exceptional_ranks
#print axioms mirrorGap_of_check
#print axioms remainingBoundaryAlerts_chords
#print axioms exceptionalRanks_of_recorded_scan
#print axioms squareMQWidth_of_scan_and_large_ranks
#print axioms smoothHeight_deriv_strictLogConcave
#print axioms smoothHeight_inflection_of_span
#print axioms normalizedHeightSlope_strictMono
#print axioms configTwo_keep_cross_mul
#print axioms configTwo_keep_cell
#print axioms configTwo_height_budget
#print axioms configTwoCertificate_of_dec_cell
#print axioms DecCell.sound
#print axioms mirror_unit_le_right_drop
#print axioms configTwo_inc_peak
#print axioms configTwo_inc_keep
#print axioms configOne_keep_of_steps
#print axioms configTwoCertificate_small_order
#print axioms high_order_span_bounds
#print axioms configTwo_excluded_high_order
#print axioms exceptionalRanks_large
#print axioms checkedPacked_513_4999
#print axioms width_all
#print axioms squareMQWidth
#print axioms roundColumns_subset_reachable
#print axioms roundColumns_width
#print axioms width_gap_dimensions
#print axioms width_through_512
#print axioms width_of_long_rank_check
#print axioms width_through_500
#print axioms width_of_finite_rank_check
#print axioms squareMQWidth_of_remaining_checks
#print axioms width_large
#print axioms peakReachability_isBigO
#print axioms squareMQWidth_of_finite_scan
#print axioms exceptionalRanks_large_of_middle
#print axioms squareMQWidth_of_scan_and_middle
#print axioms configTwoCertificate_inc_large
#print axioms DecCell.Covered.select
#print axioms growth_crossing_ratio
#print axioms smoothPeak_lower_half
#print axioms configTwo_index_drop
#print axioms clippedRankRatio_lt_past_cutoff
#print axioms crossing_of_growth_budget
#print axioms prefixRatio_lt_of_growth
#print axioms exceptionalRanks_of_rankScan
#print axioms rankScan_complete_through_100
#print axioms exceptionalRanks_through_100
#print axioms exceptional_step_orders
#print axioms unrankPrefix_spec
#print axioms boundary_witness_after_drop
#print axioms boundary_path_excluded_of_check
#print axioms t10_of_span
#print axioms checkT10At_sound
#print axioms config_two_blocked
#print axioms boundary_generator_excluded_of_rank_ratios
#print axioms boundary_path_excluded_of_t10
#print axioms boundary_pair_96
#print axioms remainingBoundaryAlerts_gap
#print axioms boundary_path_excluded
#print axioms boundary_pairs_724
#print axioms unique_boundary_witness
#print axioms preserve_prefix_witness
#print axioms tail_boundary_witness
#print axioms peakReachability_rate
#print axioms lower_count
#print axioms hilbertRow_correct
#print axioms small_peak_coverage
#print axioms nine_peak_inequalities

#print axioms curvature_brackets

#print axioms Over.square_exists
#print axioms Over.ambient
#print axioms Over.degree_bound
#print axioms Over.vanishing
#print axioms Over.peak_bounds
#print axioms Over.one_extra_bound
