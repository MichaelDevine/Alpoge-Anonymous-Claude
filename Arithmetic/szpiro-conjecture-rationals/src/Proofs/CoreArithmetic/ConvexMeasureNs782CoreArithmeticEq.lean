module

public import Proofs.CoreArithmetic.ConvexMeasureNs782CoreArithmeticExists
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoreArithmeticLePart2
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoprimeAbsLt
public import Proofs.CombinatoricsGraph.ConvexMeasureNs782AbsProdLe
public import Proofs.CombinatoricsGraph.ConvexMeasureNs782CombinatoricsGraphLePart3
public import Proofs.CoreArithmetic.ConvexMeasureNs782LinearRecurrenceEq
public import Proofs.CombinatoricsGraph.ConvexMeasureNs782CombinatoricsGraphLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs782ContMeasurableEq
public import Proofs.ConvexMeasure.ConvexMeasureNs782AbsLe2176
public import Proofs.CombinatoricsGraph.ConvexMeasureNs782CombinatoricsGraphFinite
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoreArithmeticDvd
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoreArithmeticSubset
public import Proofs.CombinatoricsGraph.ConvexMeasureNs782CombinatoricsGraphLt
public import Proofs.CombinatoricsGraph.ConvexMeasureNs782CombinatoricsGraph278
public import Proofs.CoreArithmetic.ConvexMeasureNs782CombinatoricsGraphLe
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoreArithmeticLe
public import Proofs.ConvexMeasure.ConvexMeasureNs782AbsIff28
public import Proofs.ZetaLSeries.ConvexMeasureNs782LseriesSum
public import Proofs.CombinatoricsGraph.ConvexMeasureNs782CombinatoricsGraphLe
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoreArithmeticLePart3
public import Proofs.CoreArithmetic.ConvexMeasureNs782SumProdEq
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoreArithmeticIff
public import Proofs.ConvexMeasure.ConvexMeasureNs782ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs782NcardAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs782ConvexMeasure564
public import Proofs.ZetaLSeries.ConvexMeasureNs782ZetaLseries12
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoprimeLt8
public import Proofs.CombinatoricsGraph.ConvexMeasureNs782CoprimeLt8

public section

namespace Corollaries.ConvexMeasureNs782

open AbcStatement

theorem core_arithmetic_eq_lem_408 : IsCoreArithmeticEqPred480 :=
  core_arithmetic_prop_lem_1394 core_arithmetic_eq_lem_6534 core_arithmetic_eq_lem_552
    core_arithmetic_eq_lem_12374 core_arithmetic_lt_lem_494 combinatorics_graph_eq_lem_5310 card_prod_mem_lem_60
    combinatorics_graph_eq_lem_5280 core_arithmetic_eq_lem_3748

theorem core_arithmetic_eq_lem_23696 : IsCoreArithmeticEqPred1240 :=
  core_arithmetic_prop_lem_3212 core_arithmetic_eq_lem_408 card_prod_mem_lem_60 combinatorics_graph_eq_lem_4114
    combinatorics_graph_subset_lem_12 combinatorics_graph_lt_lem_268

theorem core_arithmetic_eq_lem_22482 : IsCoreArithmeticEqPred2594 :=
  core_arithmetic_prop_lem_418 core_arithmetic_eq_lem_408 core_arithmetic_eq_lem_23696
    core_arithmetic_le_lem_6672 core_arithmetic_lt_lem_274

theorem core_arithmetic_eq_lem_14996 : IsCoreArithmeticEqPred2094 :=
  core_arithmetic_prop_lem_3794 core_arithmetic_eq_lem_408 convex_measure_eq_lem_5140
    convex_measure_lt_lem_6 abs_le_lem_1248 convex_measure_eq_lem_5992 core_arithmetic_eq_lem_5272
    convex_measure_eq_lem_2306 core_arithmetic_eq_lem_8218 sum_eq_lem_486
    convex_measure_eq_lem_5500 core_arithmetic_lt_lem_864 combinatorics_graph_eq_lem_3638

theorem core_arithmetic_eq_lem_5972 : IsCoreArithmeticEqPred2708 :=
  core_arithmetic_eq_lem_19846 core_arithmetic_eq_lem_408

theorem core_arithmetic_eq_lem_10538 : IsCoreArithmeticEqPred1574 :=
  core_arithmetic_eq_lem_8068 core_arithmetic_eq_lem_23696

theorem core_arithmetic_eq_lem_24280 : IsCoreArithmeticEqPred2924 := core_arithmetic_eq_lem_16396 core_arithmetic_eq_lem_22482

theorem core_arithmetic_eq_lem_16634 : IsCoreArithmeticEqPred1050 := core_arithmetic_eq_lem_4890 core_arithmetic_eq_lem_14996

theorem computable_exists_lem_10 : IsComputableEqPred80 := core_arithmetic_eq_lem_5720

theorem computable_exists_lem_28 (hA : IsComputableExistsPred136)
    (hC : ∃ C : ℕ → ℕ, Computable C ∧ IsCoprimeCardLePred C) :
    (∃ D, Computable D ∧ IsCardLePred90 D) ∧ (∃ D, Computable D ∧ IsCardNeZeroPred18 D) ∧
      (∃ D, Computable D ∧ IsCardNeZeroPred22 D) ∧ (∃ D, Computable D ∧ IsCardAbsIffPred4 D) := by
  obtain ⟨K, hK, hK'⟩ := hA
  obtain ⟨C, hC, hC'⟩ := hC
  obtain ⟨h₁, h₂, h₃, h₄⟩ := computable_exists_lem_10 K C hK hC
  exact ⟨⟨_, h₁, core_arithmetic_eq_lem_408 K C hK' hC'⟩,
    ⟨_, h₂, core_arithmetic_eq_lem_23696 K C hK' hC'⟩, ⟨_, h₃, core_arithmetic_eq_lem_22482 K C hK' hC'⟩,
    ⟨_, h₄, core_arithmetic_eq_lem_14996 K C hK' hC'⟩⟩

theorem core_arithmetic_eq_lem_6414 (h : IsCardExistsPred86) : IsAbelianHeightsExistsPred226 := fun ε hε =>
  let ⟨_, hC⟩ := h ε hε
  ⟨_, combinatorics_graph_prop_of_card_lem_14 hε hC⟩

theorem core_arithmetic_eq_lem_7572 (C : ℕ → ℕ) (h : IsCardLePred90 C) :
    IsFinPlaceLogHeightDiscrNeZeroPred fun n => max (C n) 2 := fun n => by
  simpa using combinatorics_graph_prop_of_card_lem_14 (by positivity) (h n)

theorem core_arithmetic_eq_lem_16636 (h : IsCardExistsPred42) : IsAbelianHeightsExistsPred226 := fun ε hε =>
  let ⟨_, hC⟩ := h ε hε
  ⟨_, combinatorics_graph_prop_of_card_lem_10 hC⟩

theorem core_arithmetic_iff_lem_770 (hC : IsMvpolyPolyPrimeExistsPred8) : IsCardExistsPred86 ↔ IsAbelianHeightsExistsPred226 :=
  ⟨core_arithmetic_eq_lem_6414, fun hA => core_arithmetic_eq_lem_5972 hA hC⟩

theorem core_arithmetic_iff_lem_618 (hC : IsMvpolyPolyPrimeExistsPred8) : IsCardExistsPred42 ↔ IsAbelianHeightsExistsPred226 :=
  ⟨core_arithmetic_eq_lem_16636, fun hA => core_arithmetic_eq_lem_24280 hA hC⟩

theorem core_arithmetic_le_lem_5646 {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    0 < convexMeasureDef_480 σ ∧ convexMeasureDef_480 σ ≤ 1 :=
  ⟨(convex_measure_eq_lem_5140 σ hσ).2.1, (convex_measure_eq_lem_5140 σ hσ).2.2.1⟩

theorem core_arithmetic_eq_lem_16838 : IsNcardAbsLePred :=
  convex_measure_eq_lem_5500 convex_measure_eq_lem_5140 convex_measure_lt_lem_6
    (convex_measure_eq_lem_2306 abs_le_lem_1248 convex_measure_eq_lem_5992 core_arithmetic_eq_lem_5272)
    core_arithmetic_eq_lem_5272 core_arithmetic_eq_lem_8218 sum_eq_lem_486

theorem core_arithmetic_eq_lem_9432 : IsCardNeZeroPred12 := combinatorics_graph_eq_lem_4114 card_prod_mem_lem_60

end Corollaries.ConvexMeasureNs782
