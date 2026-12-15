import Proofs.CombinatoricsGraph.ConvexMeasureNs2232CombinatoricsGraphLe
import Proofs.CoreArithmetic.PolynomialRingsNs1904CoreArithmeticLt
import Proofs.CoreArithmetic.CoreArithmeticNs2522WittSubspaceEq

namespace Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232

open Arithmetic2.V.EffectiveForm Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.CoreArithmeticNs58 Arithmetic2.AbelianHeights.PolynomialRingsNs1904 CoreArithmeticNs2522

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : CoreArithmeticNs3170 H)
include h

theorem core_arithmetic_le_lem_762 (hx : x ≤ H^[n] b) :
    CombinatoricsGraphNs334.abelianHeightsDef_650 x ≤ H^[n + 12] b := by
  unfold CombinatoricsGraphNs334.abelianHeightsDef_650
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
    | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_5086 (hx : x ≤ H^[n] b) :
    CombinatoricsGraphNs334.abelianHeightsDef_52 x ≤ H^[n + 18] b := by
  unfold CombinatoricsGraphNs334.abelianHeightsDef_52
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_762 h
    | apply h.log_le_lem_14 | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_2160 (hx : x ≤ H^[n] b) :
    CombinatoricsGraphNs334.abelianHeightsDef_400 x ≤ H^[n + 74] b := by
  unfold CombinatoricsGraphNs334.abelianHeightsDef_400
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_762 h
    | apply core_arithmetic_le_lem_5086 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_4050 (hx : x ≤ H^[n] b) :
    CombinatoricsGraphNs334.abelianHeightsDef_44 x ≤ H^[n + 97] b := by
  unfold CombinatoricsGraphNs334.abelianHeightsDef_44
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply core_arithmetic_le_lem_5086 h | apply core_arithmetic_le_lem_2160 h | apply h.log_le_lem_14
    | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_4080 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    CombinatoricsGraphNs334.coreArithmeticDef_1312 x y z u ≤ H^[n + 12] b := by
  unfold CombinatoricsGraphNs334.coreArithmeticDef_1312
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
    | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_6376 (hx : x ≤ H^[n] b) :
    witt_subspace_eq_lem_694 x ≤ H^[n + 6] b := by
  unfold witt_subspace_eq_lem_694
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
    | apply combinatorics_graph_le_lem_12

theorem core_arithmetic_le_lem_630 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    infPlaceAbsInfPlaceDef x y ≤ H^[n + 86] b := by
  unfold infPlaceAbsInfPlaceDef
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_6376 h | apply h.log_le_lem_14
    | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem | apply h.core_arithmetic_le_lem_62

theorem core_arithmetic_le_lem_908 (hx : x ≤ H^[n] b) :
    abelianHeightsDef_282 x ≤ H^[n + 9] b := by
  unfold abelianHeightsDef_282
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
    | apply combinatorics_graph_le_lem_12

theorem core_arithmetic_le_lem_2004 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    coreArithmeticDef_2536 x y z ≤ H^[n + 210] b := by
  unfold coreArithmeticDef_2536
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_4050 h
    | apply core_arithmetic_le_lem_4080 h | apply core_arithmetic_le_lem_630 h | apply core_arithmetic_le_lem_908 h | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_2338 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_1530 x ≤ H^[n + 8] b := by
  unfold coreArithmeticDef_1530
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
    | apply h.artin_galois_le_of_nat_deg_lem | apply h.core_arithmetic_le_lem_62

theorem core_arithmetic_le_lem_970 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_2564 x ≤ H^[n + 44] b := by
  unfold coreArithmeticDef_2564
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_2338 h
    | apply core_arithmetic_le_lem_6376 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem | apply h.core_arithmetic_le_lem_62

theorem core_arithmetic_le_lem_5006 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    coreArithmeticDef_270 x y ≤ H^[n + 63] b := by
  unfold coreArithmeticDef_270
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_970 h
    | apply core_arithmetic_le_lem_6376 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem | apply h.core_arithmetic_le_lem_62

theorem core_arithmetic_le_lem_1628 (hx : x ≤ H^[n] b) :
    combinatoricsGraphDef_674 x ≤ H^[n + 5] b := by
  unfold combinatoricsGraphDef_674
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
    | apply combinatorics_graph_le_lem_12

theorem core_arithmetic_le_lem_3358 (hx : x ≤ H^[n] b) :
    combinatoricsGraphDef_428 x ≤ H^[n + 26] b := by
  unfold combinatoricsGraphDef_428
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_1628 h | apply h.log_le_lem_14
    | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem | apply h.core_arithmetic_le_lem_62

theorem core_arithmetic_le_lem_3922 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    combinatoricsGraphDef_54 x y ≤ H^[n + 43] b := by
  unfold combinatoricsGraphDef_54
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_3358 h | apply h.log_le_lem_14
    | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_406 (hx : x ≤ H^[n] b) :
    combinatoricsGraphDef_442 x ≤ H^[n + 16] b := by
  unfold combinatoricsGraphDef_442
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
    | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_3584 (hx : x ≤ H^[n] b) :
    combinatoricsGraphDef_658 x ≤ H^[n + 63] b := by
  unfold combinatoricsGraphDef_658
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_3922 h
    | apply core_arithmetic_le_lem_406 h | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_6468 (hx : x ≤ H^[n] b) :
    computableDef_18 x ≤ H^[n + 68] b := by
  unfold computableDef_18
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_3584 h | apply h.log_le_lem_14
    | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_1782 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_2010 x ≤ H^[n + 202] b := by
  unfold coreArithmeticDef_2010
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_6468 h
    | apply core_arithmetic_le_lem_3584 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_396 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    IsLogAbsLePred x y ≤ H^[n + 49] b := by
  unfold IsLogAbsLePred
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_406 h | apply h.log_le_lem_14
    | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_3582 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    polynomialRingsDef_1200 x y ≤ H^[n + 16] b := by
  unfold polynomialRingsDef_1200
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem
    | apply h.core_arithmetic_le_lem_62

theorem core_arithmetic_le_lem_5530 (hx : x ≤ H^[n] b) :
    finrankDef_26 x ≤ H^[n + 5] b := by
  unfold finrankDef_26
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
    | apply combinatorics_graph_le_lem_12

theorem core_arithmetic_le_lem_2152 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (core_arithmetic_eq_lem_15176 : v ≤ H^[n] b) :
    polynomialRingsDef_522 x y z u v ≤ H^[n + 33] b := by
  unfold polynomialRingsDef_522
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_3582 h | apply core_arithmetic_le_lem_5530 h
    | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_1306 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (core_arithmetic_eq_lem_15176 : v ≤ H^[n] b) :
    polynomialRingsDef_290 x y z u v ≤ H^[n + 38] b := by
  unfold polynomialRingsDef_290
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_2152 h | apply h.tensor_liouville_le_lem_8
    | apply combinatorics_graph_le_lem_32

theorem core_arithmetic_le_lem_5406 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (core_arithmetic_eq_lem_15176 : v ≤ H^[n] b) (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    polynomialRingsDef_1148 x y z u v w p ≤ H^[n + 152] b := by
  unfold polynomialRingsDef_1148
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_5530 h
    | apply core_arithmetic_le_lem_1306 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_3098 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (core_arithmetic_eq_lem_15176 : v ≤ H^[n] b) (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    polynomialRingsDef_920 x y z u v w p ≤ H^[n + 226] b := by
  unfold polynomialRingsDef_920
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_2152 h
    | apply core_arithmetic_le_lem_5406 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem | apply combinatorics_graph_le_lem_32

theorem core_arithmetic_le_lem_3150 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (core_arithmetic_eq_lem_15176 : v ≤ H^[n] b)
    (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) :
    polynomialRingsDef_208 x y z u v w p ≤ H^[n + 326] b := by
  unfold polynomialRingsDef_208
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_1306 h
    | apply core_arithmetic_le_lem_5530 h | apply core_arithmetic_le_lem_3098 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_5450 (hx : x ≤ H^[n] b) :
    polynomialRingsDef_180 x ≤ H^[n + 12] b := by
  unfold polynomialRingsDef_180
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_5530 h | apply h.log_le_lem_14
    | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_1648 (hx : x ≤ H^[n] b) :
    polynomialRingsDef_590 x ≤ H^[n + 41] b := by
  unfold polynomialRingsDef_590
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_5530 h | apply core_arithmetic_le_lem_5450 h
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem | apply h.core_arithmetic_le_lem_62

theorem core_arithmetic_le_lem_6792 (hx : x ≤ H^[n] b) :
    polynomialRingsDef_444 x ≤ H^[n + 31] b := by
  unfold polynomialRingsDef_444
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_5530 h | apply core_arithmetic_le_lem_5450 h
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_4574 (hx : x ≤ H^[n] b) :
    polynomialRingsDef_658 x ≤ H^[n + 16] b := by
  unfold polynomialRingsDef_658
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_5530 h | apply h.log_le_lem_14
    | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem | apply h.core_arithmetic_le_lem_62

theorem core_arithmetic_le_lem_2068 (hx : x ≤ H^[n] b) :
    polynomialRingsDef_820 x ≤ H^[n + 12] b := by
  unfold polynomialRingsDef_820
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_5530 h | apply h.log_le_lem_14
    | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_1840 {slope : ℕ → ℕ → ℕ} (h_step_hyp_49996 : IsCombinatoricsGraphLePred38 H b 55 slope) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    absDef_278 slope x y ≤ H^[n + 1656] b := by
  unfold absDef_278
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h_step_hyp_49996 | apply core_arithmetic_le_lem_3150 h
    | apply core_arithmetic_le_lem_5450 h | apply core_arithmetic_le_lem_1648 h | apply core_arithmetic_le_lem_6792 h | apply core_arithmetic_le_lem_5530 h | apply core_arithmetic_le_lem_4574 h
    | apply core_arithmetic_le_lem_2068 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem | apply max_le

theorem core_arithmetic_le_lem_4828 {slope : ℕ → ℕ → ℕ} (h_step_hyp_49996 : IsCombinatoricsGraphLePred38 H b 52 slope) (hx : x ≤ H^[n] b) :
    sumDef_392 slope x ≤ H^[n + 4992] b := by
  unfold sumDef_392
  refine log_card_sum_le_lem_2 h 3322 ?_ fun _ _ => log_card_sum_le_lem_2 h 1661 ?_ fun _ _ => ?_
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h_step_hyp_49996
    | apply core_arithmetic_le_lem_1840 h | apply h.log_le_lem_14

end Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232
