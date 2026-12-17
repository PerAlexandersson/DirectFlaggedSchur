import Challenge
import DirectFlaggedSchur
import DirectFlaggedSchur.SwitchKernel
import DirectFlaggedSchur.CornerWeights
import DirectFlaggedSchur.InnerRow
import DirectFlaggedSchur.OuterRow
import DirectFlaggedSchur.LeftCut
import DirectFlaggedSchur.RightCut
import DirectFlaggedSchur.MixedCut
import DirectFlaggedSchur.PartialPullback
import DirectFlaggedSchur.UnionFillings
import DirectFlaggedSchur.ShortComparison
import DirectFlaggedSchur.ColumnFillings
import DirectFlaggedSchur.IncidencePos
import DirectFlaggedSchur.StripMaximum
import DirectFlaggedSchur.StripHeights
import DirectFlaggedSchur.StripCorners
import DirectFlaggedSchur.SortStrict
import DirectFlaggedSchur.SortScore
import DirectFlaggedSchur.SortContent
import DirectFlaggedSchur.PlaceColumns
import DirectFlaggedSchur.RankUp
import DirectFlaggedSchur.RankDown
import DirectFlaggedSchur.ExtremeColumn
import DirectFlaggedSchur.CellColumns
import DirectFlaggedSchur.PlacementMono
import DirectFlaggedSchur.RightCapacity
import DirectFlaggedSchur.RowCost
import DirectFlaggedSchur.DiagramRows
import DirectFlaggedSchur.LastContent
import DirectFlaggedSchur.LastEquiv
import DirectFlaggedSchur.LastFill
import DirectFlaggedSchur.LastWeight
import DirectFlaggedSchur.PrefixInterval
import DirectFlaggedSchur.ReservationEntry
import DirectFlaggedSchur.ReservationPrefix
import DirectFlaggedSchur.RowEquiv
import DirectFlaggedSchur.SingleFill
import DirectFlaggedSchur.DoubleLetter
import DirectFlaggedSchur.StripLetter
import DirectFlaggedSchur.OneBlocks
import DirectFlaggedSchur.TwoExcess
import Lean.Util.CollectAxioms

-- The standalone challenge and the proved statement must agree definitionally.
example : FlaggedChallenge.statement = FlaggedSkewSchur.WeakFlagTheorem := rfl

open Lean in
run_cmd do
  let env ← getEnv
  -- Exclude the old proof from the whole imported environment, including indirect imports.
  for mod in env.header.moduleNames do
    for root in [`BarkelingIntegration, `FlaggedSkewSchur, `SkewSchurLorentzianCombinatorial,
        `LorentzianPolynomials] do
      if root.isPrefixOf mod then
        throwError "Unexpected module {mod}"
  if env.contains `FlaggedSkewSchur.weakFlagTheorem_manuscript then
    throwError "The padded proof is present in the environment"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``FlaggedSkewSchur.strip_capacity, ``FlaggedSkewSchur.flagged_coeffs_nonneg,
      ``FlaggedSkewSchur.normalization_of_direct_slices, ``FlaggedSkewSchur.rowCost_eq_zero_iff,
      ``FlaggedSkewSchur.flaggedTableaux_filter, ``FlaggedSkewSchur.tableauCost_eq_zero_iff,
      ``FlaggedSkewSchur.tendsto_directPolynomial_coeff,
      ``FlaggedSkewSchur.mem_support_iff_tableau, ``FlaggedSkewSchur.sort_rows_lt,
      ``FlaggedSkewSchur.card_rowCols, ``FlaggedSkewSchur.rowBag_rank,
      ``FlaggedSkewSchur.read_rowBag, ``FlaggedSkewSchur.tableau_columns,
      ``FlaggedSkewSchur.columnContent_eq, ``FlaggedSkewSchur.columnContent_apply,
      ``FlaggedSkewSchur.symmetric_exchange, ``FlaggedSkewSchur.flagged_symmetric_exchange,
      ``FlaggedSkewSchur.column_exchange, ``FlaggedSkewSchur.family_exchange,
      ``FlaggedSkewSchur.mem_support_iff_columns, ``FlaggedSkewSchur.flagged_support_exchange,
      ``FlaggedSkewSchur.weakFlagTheorem_of_weighted_slices,
      ``FlaggedSkewSchur.skew_diagram, ``FlaggedSkewSchur.cellRows_equiv,
      ``FlaggedSkewSchur.multiplicity_cellRows, ``FlaggedSkewSchur.prod_diagram,
      ``FlaggedSkewSchur.admissible_rowFactor, ``FlaggedSkewSchur.rowPenalty_split,
      ``FlaggedSkewSchur.directWeight_cellRows, ``FlaggedSkewSchur.ordinary_coeff,
      ``FlaggedSkewSchur.directPolynomial_coeff_fillingSum,
      ``FlaggedSkewSchur.direct_slices_of_marked, ``FlaggedSkewSchur.weakFlagTheorem_of_marked,
      ``FlaggedSkewSchur.lastEquiv, ``FlaggedSkewSchur.semistandard_joinLast_iff,
      ``FlaggedSkewSchur.multiplicity_joinLast_iff, ``FlaggedSkewSchur.fillWeight_joinLast,
      ``FlaggedSkewSchur.fillingSum_last, ``FlaggedSkewSchur.sum_prefix_interval,
      ``FlaggedSkewSchur.innerWeight_cut, ``FlaggedSkewSchur.reservedSum_last,
      ``FlaggedSkewSchur.markedEntry_eq_reserved, ``FlaggedSkewSchur.booked_prefix,
      ``FlaggedSkewSchur.prefix_size, ``FlaggedSkewSchur.markedEntry_cut,
      ``FlaggedSkewSchur.cutEntry_eq_zero_of_card, ``FlaggedSkewSchur.markedMatrix_last,
      ``FlaggedSkewSchur.retained_between, ``FlaggedSkewSchur.Semistandard.fits,
      ``FlaggedSkewSchur.Fits.mono, ``FlaggedSkewSchur.right_capacity,
      ``FlaggedSkewSchur.cutEntry_eq_zero_of_not_retained,
      ``FlaggedSkewSchur.markedMatrix_retained,
      ``FlaggedSkewSchur.exists_tall_outer, ``FlaggedSkewSchur.exists_tall_inner,
      ``FlaggedSkewSchur.Retained.erase, ``FlaggedSkewSchur.Retained.insert,
      ``FlaggedSkewSchur.lower_neighbor, ``FlaggedSkewSchur.upper_neighbor,
      ``FlaggedSkewSchur.markedMatrix_cutRank, ``FlaggedSkewSchur.cutRank_nonempty,
      ``FlaggedSkewSchur.shared_column,
      ``FlaggedSkewSchur.StrictColumns.sort_rows, ``FlaggedSkewSchur.sortPair_perm,
      ``FlaggedSkewSchur.multiplicity_perm, ``FlaggedSkewSchur.StrictColumns.content_of_mem,
      ``FlaggedSkewSchur.StrictColumns.col_le_iff, ``FlaggedSkewSchur.StrictColumns.eq_of_col,
      ``FlaggedSkewSchur.Semistandard.strictColumns,
      ``FlaggedSkewSchur.StrictColumns.sortPair, ``FlaggedSkewSchur.multiplicity_sortPair,
      ``FlaggedSkewSchur.score_lt_of_inversion, ``FlaggedSkewSchur.Fits.exists_strict,
      ``FlaggedSkewSchur.Fits.exists_semistandard, ``FlaggedSkewSchur.fillingSum_pos_iff_fits,
      ``FlaggedSkewSchur.top_strip, ``FlaggedSkewSchur.top_mass,
      ``FlaggedSkewSchur.bottom_mass_pos,
      ``FlaggedSkewSchur.initial_strip,
      ``FlaggedSkewSchur.constant_of_exchange, ``FlaggedSkewSchur.strip_height,
      ``FlaggedSkewSchur.strip_erase,
      ``FlaggedSkewSchur.strip_erase_fits_or_tight, ``FlaggedSkewSchur.outer_of_omitted,
      ``FlaggedSkewSchur.inner_of_selected, ``FlaggedSkewSchur.selected_injective,
      ``FlaggedSkewSchur.top_exchange, ``FlaggedSkewSchur.top_connected,
      ``FlaggedSkewSchur.rankSwitch_apply_of_two,
      ``FlaggedSkewSchur.rankSwitch_eq_refl_of_unique, ``FlaggedSkewSchur.edge_switch,
      ``FlaggedSkewSchur.cutWeight_pos, ``FlaggedSkewSchur.markedBound_of_cut,
      ``FlaggedSkewSchur.tight_of_not_topConnected, ``FlaggedSkewSchur.TopConnected.cutConnected,
      ``FlaggedSkewSchur.Tight.placement_counts, ``FlaggedSkewSchur.counts_of_not_cutConnected,
      ``FlaggedSkewSchur.tight_content, ``FlaggedSkewSchur.shortest_vacancy,
      ``FlaggedSkewSchur.Tight.no_extra, ``FlaggedSkewSchur.greedy_room,
      ``FlaggedSkewSchur.greedy_counts, ``FlaggedSkewSchur.top_connected_of_extra,
      ``FlaggedSkewSchur.strip_erase_fits_or_last_tight,
      ``FlaggedSkewSchur.colMap_apply, ``FlaggedSkewSchur.col_admissible,
      ``FlaggedSkewSchur.compress_columns, ``FlaggedSkewSchur.newlyExposed_colCorner,
      ``FlaggedSkewSchur.fillingSum_colMap, ``FlaggedSkewSchur.markedMatrix_colMap,
      ``FlaggedSkewSchur.markedBound_filter_columns,
      ``FlaggedSkewSchur.Semistandard.column_placement, ``FlaggedSkewSchur.MarkedBound.colMap,
      ``FlaggedSkewSchur.height_filter_columns, ``FlaggedSkewSchur.Tight.short_sum,
      ``FlaggedSkewSchur.Tight.sum_tallContent, ``FlaggedSkewSchur.Tight.split_counts,
      ``FlaggedSkewSchur.Tight.tall_degree, ``FlaggedSkewSchur.tight_filling,
      ``FlaggedSkewSchur.tall_below_of_le, ``FlaggedSkewSchur.tall_above_of_le,
      ``FlaggedSkewSchur.semistandard_union_iff, ``FlaggedSkewSchur.fillWeight_union,
      ``FlaggedSkewSchur.split_counts, ``FlaggedSkewSchur.fillingSum_split,
      ``FlaggedSkewSchur.marked_support, ``FlaggedSkewSchur.split_repeat,
      ``FlaggedSkewSchur.reverse_cauchy_schwarz_of_partial_pullback,
      ``FlaggedSkewSchur.Extreme.of_tall, ``FlaggedSkewSchur.tallCornerEquiv,
      ``FlaggedSkewSchur.HasLetters.le_height,
      ``FlaggedSkewSchur.newlyExposed_of_tall_letters,
      ``FlaggedSkewSchur.newlyExposed_tallCorner_of_mem,
      ``FlaggedSkewSchur.mem_newlyExposed_of_tallCorner,
      ``FlaggedSkewSchur.tight_tallContent, ``FlaggedSkewSchur.restoreRequest,
      ``FlaggedSkewSchur.markedMatrix_delete, ``FlaggedSkewSchur.short_factor_pos,
      ``FlaggedSkewSchur.markedMatrix_split, ``FlaggedSkewSchur.markedBound_of_tight,
      ``FlaggedSkewSchur.weightedMarked_of_localCut, ``FlaggedSkewSchur.weakFlagTheorem_of_localCut,
      ``FlaggedSkewSchur.cutEntry_left, ``FlaggedSkewSchur.cutEntry_right,
      ``FlaggedSkewSchur.cutEntry_mixed, ``FlaggedSkewSchur.cut_blocks,
      ``FlaggedSkewSchur.cut_quadratic, ``FlaggedSkewSchur.localBlock_of_side,
      ``FlaggedSkewSchur.outerRow, ``FlaggedSkewSchur.innerRow,
      ``FlaggedSkewSchur.CornerRow.diagonal, ``FlaggedSkewSchur.CornerRow.offDiagonal,
      ``FlaggedSkewSchur.outer_twice_le, ``FlaggedSkewSchur.inner_twice_diag,
      ``FlaggedSkewSchur.leftLocalBlock, ``FlaggedSkewSchur.rightLocalBlock,
      ``FlaggedSkewSchur.localCutComparison, ``FlaggedSkewSchur.weightedMarked,
      ``FlaggedSkewSchur.fits_of_marked_ne_zero, ``FlaggedSkewSchur.markedBound_of_tall,
      ``FlaggedSkewSchur.top_subsingleton_of_full, ``FlaggedSkewSchur.markedBound_of_greedy,
      ``FlaggedSkewSchur.markedBound_of_connected_cut, ``FlaggedSkewSchur.localCutComparison_all,
      ``FlaggedSkewSchur.weakFlagTheorem_direct,
      ``FlaggedSkewSchur.cutFactor_erase_newlyExposed_le,
      ``FlaggedSkewSchur.twice_onLeft_outer, ``FlaggedSkewSchur.twice_onRight_inner,
      ``FlaggedSkewSchur.stepCell_inner, ``FlaggedSkewSchur.stepCell_outer,
      ``FlaggedSkewSchur.vacancy, ``FlaggedSkewSchur.exists_potential,
      ``FlaggedSkewSchur.switch_potential,
      ``FlaggedSkewSchur.strip_obstruction, ``FlaggedSkewSchur.strip_obstruction_tight,
      ``FlaggedSkewSchur.reverse_cauchy_schwarz_sub_outer_products,
      ``FlaggedSkewSchur.reverse_cauchy_schwarz_two_special,
      ``FlaggedSkewSchur.Before.flip, ``FlaggedSkewSchur.Skew.erase_extreme,
      ``FlaggedSkewSchur.Extreme.of_pair,
      ``FlaggedSkewSchur.Strip.erase, ``FlaggedSkewSchur.strip_domino,
      ``FlaggedSkewSchur.Strip.swap_erase, ``FlaggedSkewSchur.paired_seconds,
      ``FlaggedSkewSchur.oneBound_of_columns, ``FlaggedSkewSchur.oneBound_of_crowded,
      ``FlaggedSkewSchur.oneBound_of_strip, ``FlaggedSkewSchur.oneBound_of_pair,
      ``FlaggedSkewSchur.oneBound_of_excess_two, ``FlaggedSkewSchur.oneBound_of_excess_gt_two,
      ``FlaggedSkewSchur.oneBound_of_skew,
      ``FlaggedSkewSchur.markedMatrix_isSymm, ``FlaggedSkewSchur.fillingSum_single,
      ``FlaggedSkewSchur.markedMatrix_single, ``FlaggedSkewSchur.markedBound_single,
      ``FlaggedSkewSchur.fillWeight_pos, ``FlaggedSkewSchur.fillingSum_pos_iff,
      ``FlaggedSkewSchur.sum_multiplicity, ``FlaggedSkewSchur.MarkedBound.letters,
      ``FlaggedSkewSchur.reverse_cauchy_schwarz_symmetrized,
      ``FlaggedSkewSchur.LocalBlock.shift, ``FlaggedSkewSchur.switch_excess,
      ``FlaggedSkewSchur.slope_transfer, ``FlaggedSkewSchur.balance_slopes,
      ``FlaggedSkewSchur.cut_labels_at, ``FlaggedSkewSchur.switch_table,
      ``FlaggedSkewSchur.labelChange_apply,
      ``FlaggedSkewSchur.vertex_labels, ``FlaggedSkewSchur.cutConnected_of_top,
      ``FlaggedSkewSchur.cut_labels, ``FlaggedSkewSchur.cut_balance,
      ``FlaggedSkewSchur.single_chain_square, ``FlaggedSkewSchur.switch_cycle,
      ``FlaggedSkewSchur.switch_walk, ``FlaggedSkewSchur.switch_identity,
      ``FlaggedSkewSchur.switch_split_excess,
      ``FlaggedSkewSchur.cut_expansion,
      ``FlaggedSkewSchur.cut_remainder, ``FlaggedSkewSchur.vertex_minimum,
      ``FlaggedSkewSchur.vertex_nonpos, ``FlaggedSkewSchur.extended_square,
      ``FlaggedSkewSchur.restricted_square,
      ``FlaggedSkewSchur.hasAtMostOnePositiveEigenvalue_of_quadratic_bound,
      ``FlaggedSkewSchur.reverse_cauchy_schwarz_of_dominated_pullback,
      ``FlaggedSkewSchur.LocalBlock.of_dominated_pullback,
      ``FlaggedSkewSchur.normalization_of_exchange_and_slices] do
    let axioms ← collectAxioms decl
    let unexpected := axioms.filter fun a => !(allowed.contains a)
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {decl} {unexpected}"
    logInfo m!"{decl} uses {axioms}"
