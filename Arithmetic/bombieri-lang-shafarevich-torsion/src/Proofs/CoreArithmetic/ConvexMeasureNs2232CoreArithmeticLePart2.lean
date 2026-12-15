import Proofs.CoreArithmetic.ConvexMeasureNs2232CoreArithmeticLePart3

namespace Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232

open Arithmetic2.V.EffectiveForm Arithmetic2.AbelianHeights

variable {H : ℕ → ℕ} {b n x y z u v w p q r s t : ℕ} (h : CoreArithmeticNs3170 H)
include h

theorem core_arithmetic_le_lem_5478 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_1778 x ≤ H^[n + 16] b := by
  unfold coreArithmeticDef_1778
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
    | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_4786 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_202 x ≤ H^[n + 6] b := by
  unfold coreArithmeticDef_202
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_3798 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_1348 x ≤ H^[n + 11] b := by
  unfold coreArithmeticDef_1348
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_4786 h
    | apply h.log_le_lem_14

theorem core_arithmetic_le_lem_3246 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_1932 x ≤ H^[n + 8] b := by
  unfold coreArithmeticDef_1932
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_174 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_2052 x ≤ H^[n + 6] b := by
  unfold coreArithmeticDef_2052
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_788 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_428 x ≤ H^[n + 9] b := by
  unfold coreArithmeticDef_428
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
    | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_6832 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_1246 x ≤ H^[n + 8] b := by
  unfold coreArithmeticDef_1246
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
    | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_4202 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_1024 x ≤ H^[n + 14] b := by
  unfold coreArithmeticDef_1024
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_6832 h
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_3442 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_1812 x ≤ H^[n + 25] b := by
  unfold coreArithmeticDef_1812
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_4202 h
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_5574 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) (core_arithmetic_eq_lem_15176 : v ≤ H^[n] b)
    (hw : w ≤ H^[n] b) (hp : p ≤ H^[n] b) (hq : q ≤ H^[n] b) (hr : r ≤ H^[n] b) (hs : s ≤ H^[n] b)
    (ht : t ≤ H^[n] b) :
    WittSubspaceNs254.wittSubspaceDef_1034 x y z u v w p q r s t ≤ H^[n + 59] b := by
  unfold WittSubspaceNs254.wittSubspaceDef_1034
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem polynomial_rings_le_lem_68 {FP : ℕ → ℕ} (h_step_hyp_12104 : IsCombinatoricsGraphLePred48 H b 14 FP) {IsFinrankExistsPred178 : ℕ → ℕ} (h_step_hyp_48964 : IsCombinatoricsGraphLePred48 H b 11 IsFinrankExistsPred178) {IsMvpolyPolyIdealEqZeroPred12 : ℕ → ℕ}
    (h_step_hyp_45158 : IsCombinatoricsGraphLePred48 H b 9 IsMvpolyPolyIdealEqZeroPred12) {coreArithmeticDef_1042 : ℕ → ℕ} (prop_fld_480 : IsCombinatoricsGraphLePred48 H b 12 coreArithmeticDef_1042) {MatrixLinearNs1232 : ℕ → ℕ} (h_finite_hyp_38 : IsCombinatoricsGraphLePred48 H b 28 MatrixLinearNs1232)
    (hx : x ≤ H^[n] b) :
    WittSubspaceNs254.bound FP IsFinrankExistsPred178 IsMvpolyPolyIdealEqZeroPred12 coreArithmeticDef_1042 MatrixLinearNs1232 x ≤ H^[n + 146] b := by
  unfold WittSubspaceNs254.bound
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h_step_hyp_12104 | apply h_step_hyp_48964 | apply h_step_hyp_45158
    | apply prop_fld_480 | apply h_finite_hyp_38 | apply core_arithmetic_le_lem_5574 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_1886 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_894 x ≤ H^[n + 6] b := by
  unfold coreArithmeticDef_894
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_6214 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_266 x ≤ H^[n + 14] b := by
  unfold coreArithmeticDef_266
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_2426 {F : ℕ → ℕ} (hF : IsCombinatoricsGraphLePred48 H b 9 F) {F' : ℕ → ℕ} (hF' : IsCombinatoricsGraphLePred48 H b 17 F')
    (hx : x ≤ H^[n] b) :
    coreArithmeticDef_1106 F F' x ≤ H^[n + 48] b := by
  unfold coreArithmeticDef_1106
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply hF | apply hF' | apply h.log_le_lem_14
    | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_1040 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_1064 x ≤ H^[n + 6] b := by
  unfold coreArithmeticDef_1064
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
    | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_4032 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_2352 x ≤ H^[n + 13] b := by
  unfold coreArithmeticDef_2352
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_1040 h
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_946 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    coreArithmeticDef_1460 x y ≤ H^[n + 15] b := by
  unfold coreArithmeticDef_1460
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_2212 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    coreArithmeticDef_1780 x y ≤ H^[n + 33] b := by
  unfold coreArithmeticDef_1780
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply core_arithmetic_le_lem_4032 h | apply core_arithmetic_le_lem_946 h | apply h.log_le_lem_14

theorem core_arithmetic_le_lem_2864 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    coreArithmeticDef_2794 x y ≤ H^[n + 41] b := by
  unfold coreArithmeticDef_2794
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_2212 h
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_3266 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_2686 x ≤ H^[n + 7] b := by
  unfold coreArithmeticDef_2686
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem
    | apply h.core_arithmetic_le_lem_62 | apply combinatorics_graph_le_lem_32 | apply combinatorics_graph_le_lem_12

theorem core_arithmetic_le_lem_1616 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    coreArithmeticDef_1376 x y ≤ H^[n + 6] b := by
  unfold coreArithmeticDef_1376
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_442 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    coreArithmeticDef_1622 x y z ≤ H^[n + 13] b := by
  unfold coreArithmeticDef_1622
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_1616 h
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_4072 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    coreArithmeticDef_2202 x y z ≤ H^[n + 19] b := by
  unfold coreArithmeticDef_2202
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_442 h
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_4458 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    coreArithmeticDef_366 x y z ≤ H^[n + 30] b := by
  unfold coreArithmeticDef_366
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_4072 h
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_2244 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    coreArithmeticDef_2092 x y z ≤ H^[n + 43] b := by
  unfold coreArithmeticDef_2092
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_4458 h
    | apply core_arithmetic_le_lem_1616 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_3512 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    coreArithmeticDef_2458 x y z u ≤ H^[n + 87] b := by
  unfold coreArithmeticDef_2458
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_2244 h
    | apply core_arithmetic_le_lem_4458 h | apply core_arithmetic_le_lem_1616 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_164 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b)
    (core_arithmetic_eq_lem_15176 : v ≤ H^[n] b) :
    coreArithmeticDef_2940 x y z u v ≤ H^[n + 178] b := by
  unfold coreArithmeticDef_2940
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_1616 h
    | apply core_arithmetic_le_lem_442 h | apply core_arithmetic_le_lem_4072 h | apply core_arithmetic_le_lem_2244 h
    | apply core_arithmetic_le_lem_3512 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_6826 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_2462 x ≤ H^[n + 24] b := by
  unfold coreArithmeticDef_2462
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_4786 h
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem | apply h.core_arithmetic_le_lem_62 | apply combinatorics_graph_le_lem_32 | apply combinatorics_graph_le_lem_12

theorem core_arithmetic_le_lem_5786 (hx : x ≤ H^[n] b) :
    coreArithmeticDef_2264 x ≤ H^[n + 7] b := by
  unfold coreArithmeticDef_2264
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_3270 (hx : x ≤ H^[n] b) :
    abelianHeightsDef_754 x ≤ H^[n + 9] b := by
  unfold abelianHeightsDef_754
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
    | apply h.artin_galois_le_of_nat_deg_lem | apply h.core_arithmetic_le_lem_62

theorem core_arithmetic_le_lem_684 (hx : x ≤ H^[n] b) :
    IsAbelianHeightsLePred48 x ≤ H^[n + 41] b := by
  unfold IsAbelianHeightsLePred48
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply core_arithmetic_le_lem_3270 h
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem

theorem core_arithmetic_le_lem_2046 {F : ℕ → ℕ} (hF : IsCombinatoricsGraphLePred48 H b 17 F) (hx : x ≤ H^[n] b) :
    coreArithmeticDef_1972 F x ≤ H^[n + 27] b := by
  unfold coreArithmeticDef_1972
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply hF | apply h.log_le_lem_14
    | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_3640 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    coreArithmeticDef_550 (x, y) ≤ H^[n + 29] b := by
  unfold coreArithmeticDef_550
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_5924 {FC : ℕ → ℕ} (h_step_hyp_51402 : IsCombinatoricsGraphLePred48 H b 17 FC) (hx : x ≤ H^[n] b) :
    coreArithmeticDef_2022 FC x ≤ H^[n + 30] b := by
  unfold coreArithmeticDef_2022
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h_step_hyp_51402 | apply h.log_le_lem_14
    | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_1706 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    coreArithmeticDef_206 x y ≤ H^[n + 15] b := by
  unfold coreArithmeticDef_206
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_1164 {F : ℕ → ℕ} (hF : IsCombinatoricsGraphLePred48 H b 281 F) (hx : x ≤ H^[n] b) :
    coreArithmeticDef_2410 F x ≤ H^[n + 284] b := by
  unfold coreArithmeticDef_2410
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply hF | apply max_le

theorem core_arithmetic_prop_lem_2352 {h_mvpoly_poly_hyp_96 : ℕ → ℕ} (h_eq_hyp_198 : IsCombinatoricsGraphLePred48 H b 19 h_mvpoly_poly_hyp_96) {F₁ : ℕ → ℕ} (hF₁ : IsCombinatoricsGraphLePred48 H b 149 F₁)
    {F₂ : ℕ → ℕ} (hF₂ : IsCombinatoricsGraphLePred48 H b 51 F₂) {F₃ : ℕ → ℕ} (h_step_hyp_11274 : IsCombinatoricsGraphLePred48 H b 58 F₃) {c₀ : ℕ → ℕ}
    (hc₀ : IsCombinatoricsGraphLePred48 H b 10 c₀) {F₄ : ℕ → ℕ} (h_step_hyp_56898 : IsCombinatoricsGraphLePred48 H b 278 F₄) {h_step_hyp_10224 : ℕ → ℕ} (h_step_hyp_49230 : IsCombinatoricsGraphLePred48 H b 30 h_step_hyp_10224)
    {h_step_hyp_9224 : ℕ → ℕ} (h_step_hyp_22238 : IsCombinatoricsGraphLePred48 H b 46 h_step_hyp_9224) {h_step_hyp_54190 : ℕ → ℕ → ℕ} (h_step_hyp_23612 : IsCombinatoricsGraphLePred38 H b 33 h_step_hyp_54190) {h_step_hyp_60998 : ℕ → ℕ → ℕ}
    (h_step_hyp_35824 : IsCombinatoricsGraphLePred38 H b 18 h_step_hyp_60998) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    coreArithmeticDef_2822 h_mvpoly_poly_hyp_96 F₁ F₂ F₃ c₀ F₄ h_step_hyp_10224 h_step_hyp_9224 h_step_hyp_54190 h_step_hyp_60998 x y z ≤ H^[n + 1677] b := by
  unfold coreArithmeticDef_2822
  dsimp only
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h_eq_hyp_198
    | apply hF₁ | apply hF₂ | apply h_step_hyp_11274 | apply hc₀ | apply h_step_hyp_56898 | apply h_step_hyp_49230 | apply h_step_hyp_22238 | apply h_step_hyp_23612 | apply h_step_hyp_35824
    | apply core_arithmetic_le_lem_1164 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply max_le

theorem core_arithmetic_le_lem_1122 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    coreArithmeticDef_1796 x y z u ≤ H^[n + 1680] b := by
  unfold coreArithmeticDef_1796
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | apply core_arithmetic_prop_lem_2352 h
    | apply core_arithmetic_le_lem_5478 h | apply polynomial_rings_le_lem_68 h | apply core_arithmetic_le_lem_3798 h
    | apply core_arithmetic_le_lem_3246 h | apply core_arithmetic_le_lem_174 h
    | apply core_arithmetic_le_lem_788 h | apply core_arithmetic_le_lem_3442 h
    | apply core_arithmetic_le_lem_2426 h | apply core_arithmetic_le_lem_1886 h
    | apply core_arithmetic_le_lem_6214 h | apply core_arithmetic_le_lem_2864 h | apply core_arithmetic_le_lem_3266 h
    | apply core_arithmetic_le_lem_164 h | apply core_arithmetic_le_lem_6826 h | apply core_arithmetic_le_lem_5786 h
    | apply core_arithmetic_le_lem_684 h | apply core_arithmetic_le_lem_2046 h | apply core_arithmetic_le_lem_3640 h
    | apply core_arithmetic_le_lem_5924 h | apply core_arithmetic_le_lem_1706 h

theorem core_arithmetic_le_lem_3200 {J₀ : ℕ → ℕ → ℕ} (hJ₀ : IsCombinatoricsGraphLePred38 H b 1182 J₀) {F : ℕ → ℕ → ℕ → ℕ} (hF : IsCombinatoricsGraphLePred30 H b 143 F)
    {a' : ℕ → ℕ → ℕ} (ha' : IsCombinatoricsGraphLePred38 H b 39 a') {p₀ : ℕ → ℕ → ℕ} (hp₀ : IsCombinatoricsGraphLePred38 H b 3 p₀) {a₁ : ℕ → ℕ}
    (ha₁ : IsCombinatoricsGraphLePred48 H b 5 a₁) {CoreArithmeticNs3552 : ℕ → ℕ → ℕ → ℕ → ℕ} (h_le_hyp_604 : IsCombinatoricsGraphLePred56 H b 1683 CoreArithmeticNs3552) {MatrixLinearNs1762 : ℕ → ℕ}
    (hFc : IsCombinatoricsGraphLePred48 H b 19 MatrixLinearNs1762) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) :
    polynomialRingsDef_942 J₀ F a' p₀ a₁ CoreArithmeticNs3552 MatrixLinearNs1762 x y z ≤ H^[n + 3107] b := by
  unfold polynomialRingsDef_942
  dsimp only
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply hJ₀ | apply hF | apply ha'
    | apply hp₀ | apply ha₁ | apply h_le_hyp_604 | apply hFc | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_950 {B : ℕ → ℕ} (hB : IsCombinatoricsGraphLePred48 H b 4 B) {G : ℕ → ℕ} (hG : IsCombinatoricsGraphLePred48 H b 4 G) {G₁ : ℕ → ℕ}
    (hG₁ : IsCombinatoricsGraphLePred48 H b 4 G₁) {G₂ : ℕ → ℕ} (hG₂ : IsCombinatoricsGraphLePred48 H b 4 G₂) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b)
    (hz : z ≤ H^[n] b) :
    coreArithmeticDef_1974 B G G₁ G₂ x y z ≤ H^[n + 3110] b := by
  unfold coreArithmeticDef_1974
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply hB
    | apply hG | apply hG₁ | apply hG₂ | apply core_arithmetic_le_lem_3200 h | apply core_arithmetic_le_lem_390 h
    | apply core_arithmetic_le_lem_1074 h | apply core_arithmetic_le_lem_6050 h | apply core_arithmetic_le_lem_1122 h
    | apply core_arithmetic_le_lem_5478 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_3012 {G : ℕ → ℕ} (hG : IsCombinatoricsGraphLePred48 H b 7 G) {F : ℕ → ℕ} (hF : IsCombinatoricsGraphLePred48 H b 8 F) {C : ℕ → ℕ → ℕ → ℕ}
    (hC : IsCombinatoricsGraphLePred30 H b 3113 C) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    polynomialRingsDef_734 G F C x y z u ≤ H^[n + 3154] b := by
  unfold polynomialRingsDef_734
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply hG | apply hF | apply hC
    | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_4488 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    abelianHeightsDef_222 x y ≤ H^[n + 7] b := by
  unfold abelianHeightsDef_222
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
    | apply combinatorics_graph_le_lem_32

theorem core_arithmetic_le_lem_2756 (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    abelianHeightsDef_150 x y ≤ H^[n + 9] b := by
  unfold abelianHeightsDef_150
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8
    | apply combinatorics_graph_le_lem_32

theorem core_arithmetic_le_lem_6202 {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hC₁ : IsCombinatoricsGraphLePred56 H b 218 C₁) {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h_step_hyp_9992 : IsCombinatoricsGraphLePred56 H b 3160 C₈) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    abelianHeightsDef_122 C₁ C₈ x y z u ≤ H^[n + 3400] b := by
  unfold abelianHeightsDef_122
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply hC₁ | apply h_step_hyp_9992
    | apply core_arithmetic_le_lem_4488 h | apply core_arithmetic_le_lem_2756 h | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_3720 {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hC₁ : IsCombinatoricsGraphLePred56 H b 215 C₁) {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h_step_hyp_9992 : IsCombinatoricsGraphLePred56 H b 3157 C₈) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) (hz : z ≤ H^[n] b) (hu : u ≤ H^[n] b) :
    abelianHeightsDef_794 C₁ C₈ x y z u ≤ H^[n + 6803] b := by
  unfold abelianHeightsDef_794
  split_ifs
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply hC₁
    | apply h_step_hyp_9992 | apply core_arithmetic_le_lem_6202 h

theorem core_arithmetic_le_lem_2322 {M₁ : ℕ → ℕ → ℕ} (hM₁ : IsCombinatoricsGraphLePred38 H b 71 M₁) {M₂ : ℕ → ℕ} (hM₂ : IsCombinatoricsGraphLePred48 H b 6 M₂)
    {h_step_hyp_29460 : ℕ → ℕ} (h_step_hyp_13570 : IsCombinatoricsGraphLePred48 H b 208 h_step_hyp_29460) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    abelianHeightsDef_236 M₁ M₂ h_step_hyp_29460 x y ≤ H^[n + 299] b := by
  unfold abelianHeightsDef_236
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | apply hM₁ | apply hM₂ | apply h_step_hyp_13570 | apply core_arithmetic_le_lem_2756 h | apply h.tensor_liouville_le_lem_8

theorem core_arithmetic_le_lem_2806 {M₁ : ℕ → ℕ → ℕ} (hM₁ : IsCombinatoricsGraphLePred38 H b 68 M₁) {M₂ : ℕ → ℕ} (hM₂ : IsCombinatoricsGraphLePred48 H b 3 M₂) {h_step_hyp_29460 : ℕ → ℕ}
    (h_step_hyp_13570 : IsCombinatoricsGraphLePred48 H b 205 h_step_hyp_29460) (hx : x ≤ H^[n] b) (hy : y ≤ H^[n] b) :
    abelianHeightsDef_784 M₁ M₂ h_step_hyp_29460 x y ≤ H^[n + 601] b := by
  unfold abelianHeightsDef_784
  split_ifs
  repeat' with_reducible first
    | (intro; beta_reduce) | exact h.up ‹_› (by omega) | exact sum_le_lem_896 h (by decide) (by omega) | apply hM₁
    | apply hM₂ | apply h_step_hyp_13570 | apply core_arithmetic_le_lem_2322 h

end Arithmetic2.CoreArithmeticNs1306.ConvexMeasureNs2232
