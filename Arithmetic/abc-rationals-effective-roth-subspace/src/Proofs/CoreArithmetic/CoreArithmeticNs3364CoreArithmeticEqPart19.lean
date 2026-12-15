import Proofs.CombinatoricsGraph.CoreArithmeticNs3364CoreArithmeticLe
import Proofs.CombinatoricsGraph.CoreArithmeticNs3364FrameZmodPrime
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart21
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs186CoreArithmetic2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs210
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart38

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

private theorem core_arithmetic_eq_lem_21486 {F' : Type} [Field F'] (B : ConvexMeasureNs210 F') (g : SchemesCurvesNs400)
    {S : B.M.Sub Unit} (hS : (B.act.hom g).app Unit S = S) : B.matrix_linear_eq_lem_120 g (FilteredRingGrading.propIndicator S) = FilteredRingGrading.propIndicator S := by
  refine FilteredRingGrading.ext (funext fun c => ?_)
  rw [ConvexMeasureNs210.convex_measure_eq_lem_2926, FilteredRingGrading.convex_measure_le_lem_1502]
  split_ifs
  · simp
  · exact hS
  · simp

private theorem core_arithmetic_le_lem_4762 {q w : ℝ} (hq : 2 ≤ q) (hw : w ≤ q) :
    w * (1 / q ^ 32 + 1 / q ^ 60) ≤ (1 / q ^ 15) ^ 2 := by
  have hq₀ : 0 < q := by linarith
  have h₁ : 1 / q ^ 60 ≤ 1 / q ^ 32 :=
    one_div_pow_le_one_div_pow_of_le (by linarith) (by norm_num)
  have h₂ : q * (2 / q ^ 32) = 2 / q ^ 31 := by field_simp
  have h₃ : (1 / q ^ 15) ^ 2 = q / q ^ 31 := by field_simp
  calc w * (1 / q ^ 32 + 1 / q ^ 60) ≤ q * (2 / q ^ 32) :=
        mul_le_mul hw (by linarith [show 2 / q ^ 32 = 1 / q ^ 32 + 1 / q ^ 32 by ring])
          (by positivity) hq₀.le
    _ ≤ (1 / q ^ 15) ^ 2 := by
        rw [h₂, h₃]
        gcongr

private theorem core_arithmetic_eq_lem_8996 {L : Type*} [CoreArithmeticExtendNs4 L] (u v : FilteredRingGrading L) :
    u.matrix_linear_eq_lem_3254 ⊞₂ v.matrix_linear_eq_lem_3254 = (u ⊞₂ v).matrix_linear_eq_lem_3254 := by
  rw [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_6664, CoreArithmeticNs3666.convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_6664,
    CoreArithmeticNs3666.convex_measure_eq_lem_5090, FilteredRingGrading.convex_measure_eq_lem_364, FilteredRingGrading.convex_measure_eq_lem_1062, neg_add_rev]

private theorem core_arithmetic_le_lem_5364 {A : MatrixLinearNs110} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    norm_integral_eq_of_measurable_lem (y ⊞₂ (k : ℝ≥0) • FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + k := by
  have hm : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := A.mass
  have h₁ : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator T) ≤ 1 := by
    have h₂ := (FilteredRingGrading.convex_measure_le_lem_156 T).trans_eq hm
    rw [← FilteredRingGrading.integral_eq_lem_300] at h₂
    nlinarith [convex_measure_eq_zero_lem_728 (FilteredRingGrading.propIndicator T)]
  have h₃ := (FilteredRingGrading.matrix_linear_le_lem_668 hm (FilteredRingGrading.propIndicator T)).trans h₁
  rw [← core_arithmetic_eq_lem_8996, FilteredRingGrading.abs_eq_lem_792]
  have h₄ : norm_integral_eq_of_measurable_lem (y.matrix_linear_eq_lem_3254 ⊞₂ (k : ℝ≥0) • (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254) ≤
      norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + norm_integral_eq_of_measurable_lem ((k : ℝ≥0) • (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254) := by
    simpa [CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem] using CoreArithmeticNs3666.convex_measure_eq_lem_7224 y.matrix_linear_eq_lem_3254 ((k : ℝ≥0) • (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254) 0 0
  rw [convex_measure_eq_lem_6884, NNReal.coe_natCast] at h₄
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

namespace CoreArithmeticLawsNs2.CoreArithmeticNs64
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : CoreArithmeticLawsNs2 K dep τ}
  (V : a.CoreArithmeticNs64)

private theorem core_arithmetic_le_lem_1566 (h : K.CombinatoricsGraphNs1010) (k IsCombinatoricsGraphLePred60 ny : ℝ) (hk₁ : K.mvpolyPolyFinrankDef 4 ≤ k)
    (hk₂ : k ≤ 2 * K.mvpolyPolyFinrankDef 4) (hnx : IsCombinatoricsGraphLePred60 ≤ K.Q * K.coreArithmeticDef_152) (hny : ny ≤ IsCombinatoricsGraphLePred60 + k) :
    K.mvpolyPolyFinrankDef 10 * ny +
        (K.Q : ℝ) ^ 11 * K.coreArithmeticDef_152 * (K.mvpolyPolyFinrankDef 60 + k / (K.Q : ℝ) ^ 15 + K.level.coreArithmeticDef_2036)
            +
        K.mvpolyPolyFinrankDef 40 + 2 * K.mvpolyPolyFinrankDef 9 * K.coreArithmeticDef_152 + k ^ 2 / 2 +
        K.mvpolyPolyFinrankDef 10 * (2 * IsCombinatoricsGraphLePred60 + k) + 1 / (K.Q : ℝ) ^ 60 ≤
      k * K.mvpolyPolyFinrankDef 3 := by
  have h_step_hyp_24042 := h.core_arithmetic_le_lem_2562
  have hk₀ : 0 ≤ k := (h.core_arithmetic_le_lem_6698 4).le.trans hk₁
  have e₁ : (K.Q : ℝ) ^ 11 * K.mvpolyPolyFinrankDef 60 = K.mvpolyPolyFinrankDef 49 := h.core_arithmetic_eq_lem_7064 rfl
  have e₂ : (K.Q : ℝ) ^ 11 * K.mvpolyPolyFinrankDef 19 = K.mvpolyPolyFinrankDef 8 := h.core_arithmetic_eq_lem_7064 rfl
  have e₃ : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.mvpolyPolyFinrankDef 19 := by
    rw [div_le_iff₀ (h.core_arithmetic_le_lem_914 15)]
    have : (K.Q : ℝ) ^ 15 * K.mvpolyPolyFinrankDef 19 = K.mvpolyPolyFinrankDef 4 := h.core_arithmetic_eq_lem_7064 rfl
    linarith
  have e₄ : K.coreArithmeticDef_152 * K.level.coreArithmeticDef_2036 ≤ K.mvpolyPolyFinrankDef 60 := by
    rw [CombinatoricsGraphNs514.core_arithmetic_eq_lem_1796, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left h.trace.1 h_step_hyp_24042.le
  have f₁ := mul_le_mul_of_nonneg_left e₃ (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.coreArithmeticDef_152)
  have f₂ := mul_le_mul_of_nonneg_left e₄ (h.core_arithmetic_le_lem_914 11).le
  have f₃ : (K.Q : ℝ) ^ 11 * K.coreArithmeticDef_152 * (2 * K.mvpolyPolyFinrankDef 19) =
      2 * K.coreArithmeticDef_152 * K.mvpolyPolyFinrankDef 8 := by
    rw [← e₂]; ring
  have f₄ : (K.Q : ℝ) ^ 11 * K.coreArithmeticDef_152 * (K.mvpolyPolyFinrankDef 60 + k / (K.Q : ℝ) ^ 15 +
      K.level.coreArithmeticDef_2036) =
      K.coreArithmeticDef_152 * ((K.Q : ℝ) ^ 11 * K.mvpolyPolyFinrankDef 60) +
        (K.Q : ℝ) ^ 11 * K.coreArithmeticDef_152 * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.coreArithmeticDef_152 * K.level.coreArithmeticDef_2036) := by ring
  have h_eq_hyp_4620 := (h.core_arithmetic_le_lem_6698 10).le
  have a₁ := mul_le_mul_of_nonneg_left hny h_eq_hyp_4620
  have a₂ := mul_le_mul_of_nonneg_left hnx h_eq_hyp_4620
  have a₃ : K.mvpolyPolyFinrankDef 10 * (K.Q * K.coreArithmeticDef_152) = K.mvpolyPolyFinrankDef 9 * K.coreArithmeticDef_152 := by
    rw [← h.core_arithmetic_eq_lem_18716 9]; ring
  have a₄ := mul_le_mul_of_nonneg_left hk₂ hk₀
  have b₁ : 1 / (K.Q : ℝ) ^ 60 ≤ K.mvpolyPolyFinrankDef 60 := by
    rw [CombinatoricsGraphNs514.core_arithmetic_eq_lem_1796]; gcongr; exact h.core_arithmetic_le_lem_2964
  have c₁ := mul_le_mul_of_nonneg_left (h.core_arithmetic_le_lem_548 (show 3 < 4 by norm_num)) hk₀
  have c₂ := mul_le_mul_of_nonneg_left (h.core_arithmetic_le_lem_548 (show 3 < 10 by norm_num)) hk₀
  have c₃ := mul_le_mul_of_nonneg_left (h.core_arithmetic_le_lem_548 (by norm_num : 8 < 9)) h_step_hyp_24042.le
  have c₄ := mul_le_mul_of_nonneg_left (h.core_arithmetic_le_lem_548 (by norm_num : 7 < 8)) h_step_hyp_24042.le
  have h_step_hyp_20200 := mul_le_mul_of_nonneg_left (h.core_arithmetic_le_lem_548 (by norm_num : 7 < 49)) h_step_hyp_24042.le
  have c₆ := h.core_arithmetic_le_lem_548 (show 7 < 40 by norm_num)
  have h_le_hyp_1694 := h.core_arithmetic_le_lem_548 (show 7 < 49 by norm_num)
  have h_lt_hyp_120 := h.core_arithmetic_le_lem_548 (show 7 < 60 by norm_num)
  have h_computable_hyp_50 : K.mvpolyPolyFinrankDef 7 ≤ K.coreArithmeticDef_152 * K.mvpolyPolyFinrankDef 7 :=
    le_mul_of_one_le_left (h.core_arithmetic_le_lem_6698 7).le h.core_arithmetic_le_lem_2964
  have p₁ : K.mvpolyPolyFinrankDef 4 * K.mvpolyPolyFinrankDef 3 = K.mvpolyPolyFinrankDef 7 * K.coreArithmeticDef_152 :=
    K.core_arithmetic_eq_lem_14398 4 3
  have p₂ := mul_le_mul_of_nonneg_right hk₁ (h.core_arithmetic_le_lem_6698 3).le
  have h_le_hyp_4112 : 0 ≤ K.coreArithmeticDef_152 * K.mvpolyPolyFinrankDef 7 := mul_nonneg h_step_hyp_24042.le (h.core_arithmetic_le_lem_6698 7).le
  rw [f₄, e₁]
  linarith

theorem core_arithmetic_prop_lem_664 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (x : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep (ι → ℤ)))
    (hx : x.CoreArithmeticNs186 a.IsCoreArithmeticEqPred2242) (hw : absDef_456 x ≤ K.Q) :
    A.ConvexMeasureNs104 (x.eval V.matrixDef_172) ∧ -d.deg (x.eval V.matrixDef_172) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧
      ∀ N : ℕ, CoreArithmeticNs60.IsMvpolyPolyPropPred200 K.level a.frame ((N : ℝ≥0) • FilteredRingGrading.propIndicator (x.eval V.matrixDef_172))
        (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ) := by
  have hc : absDef_456 x * (3 + 1) ≤ K.Q ^ 9 := by
    have := h.core_arithmetic_le_lem_5590 (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at this
    nlinarith
  have hc' : ((absDef_456 x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨h_step_hyp_38392, IsPolyCoeffNatDegLePred6, B, hB, h_step_hyp_56812⟩ := CoreArithmeticLawsNs2.CombinatoricsGraphNs180.eval h hs V.matrixDef_172 V.coreArithmeticDef_1966 _ _ x
    (hx.mono fun i hi => (V.combinatorics_graph_prop_lem_600 h hs i hi).1) hc
  have hfix := a.combinatorics_graph_eq_lem_1270 V.coreArithmeticDef_1966 x fun i =>
    a.combinatorics_graph_prop_lem_280 i.y i.s i.t (V.level i.s i.t i.β)
  refine ⟨h_step_hyp_38392, ?_, fun N => ⟨B, hB.trans (by gcongr; exact h.core_arithmetic_le_lem_5734), fun P hP h_le_hyp_15198 E hE => ?_⟩⟩
  · nlinarith [h.core_arithmetic_le_lem_4090]
  obtain ⟨h_eq_hyp_1520, hd⟩ := h_step_hyp_56812 P hP h_le_hyp_15198
  refine ⟨(N : ℝ≥0) • FilteredRingGrading.propIndicator (x.eval fun i => V.coreArithmeticDef_1966 i P E), fun g hg => ?_, ?_⟩
  · change (A.res P).matrix_linear_eq_lem_120 g _ = _
    rw [ConvexMeasureNs210.convex_measure_eq_lem_4068, core_arithmetic_eq_lem_21486 _ g (hfix P hP h_eq_hyp_1520 E hE.1 g hg)]
  · rw [MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_zero_lem, MatrixLinearNs110.convex_measure_eq_lem_192, NNReal.coe_natCast, div_eq_mul_one_div]
    gcongr
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [FilteredRingGrading.ConvexMeasureNs186.tendsto_lt_lem_4]
    exact (hd E hE).trans (core_arithmetic_le_lem_4762 (by linarith [h.core_arithmetic_le_lem_5358])
      (by exact_mod_cast hw))

theorem core_arithmetic_le_lem_2096 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) (ω : ι → ℝ≥0)
    (p : A.X a.q) (x : ArtinGaloisJoinNs (G.CoreArithmeticModNs dep (ι → ℤ))) (hω : ∀ l, ω l ≤ 1) (hp : (A.pl a.q).convex_measure_eq_lem_7024 p = 0)
    (h_mem_hyp_3566 : IsLogLePred18 K a.q a.Λ a.frame ω p) (hx : x.CoreArithmeticNs186 a.IsCoreArithmeticEqPred2242) (hw : absDef_456 x ≤ K.Q) :
    CoreArithmeticNs2618.logPrimeDef_4 d a.q p (x.eval V.matrixDef_172) ≤
      K.J * tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (x.eval V.matrixDef_172)).matrix_linear_eq_lem_3254 (V.rep 0 fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).matrix_linear_eq_lem_3254 +
        K.mvpolyPolyFinrankDef 3 * K.J := by
  obtain ⟨-, hrp, -, hnx, h_coeff_ne_zero_hyp_14⟩ := V.rep_spec 0 (fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.prop_fld_796 0 (fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β))
  generalize V.rep 0 (fun β => ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) = y at hrp hnx h_coeff_ne_zero_hyp_14 hfin ⊢
  obtain ⟨h_eq_hyp_5880, h_deg_eq_hyp_8, h_step_hyp_7328⟩ := V.core_arithmetic_prop_lem_664 h hs x hx hw
  generalize x.eval V.matrixDef_172 = T at h_eq_hyp_5880 h_deg_eq_hyp_8 h_step_hyp_7328 ⊢
  obtain ⟨hk₁, hk₂, hk₀, h_step_hyp_39216⟩ := h.core_arithmetic_le_lem_824
  generalize ⌈K.mvpolyPolyFinrankDef 4⌉₊ = k at hk₁ hk₂ hk₀ h_step_hyp_39216
  have hQ : 1 ≤ K.Q ^ 10 := h.core_arithmetic_le_lem_418 10
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : K.level.ArtinGaloisNs2078 y := (hrp.1.core_arithmetic_prop_lem_3634 h hQ).low h
  have hind := CombinatoricsGraphNs514.core_arithmetic_prop_lem_1408 h k h_eq_hyp_5880 h_deg_eq_hyp_8 h_step_hyp_39216 hrp.1
  have h_step_hyp_61164 : K.level.ArtinGaloisNs2078 ((k : ℝ≥0) • FilteredRingGrading.propIndicator T) := hind.1.low h
  obtain ⟨hdist, hb⟩ := h_mem_hyp_3566 y (hrp.mono h (h.core_arithmetic_le_lem_1632 (by norm_num)) (by norm_num) hQ)
  obtain ⟨-, -, -, -, -, -, -, -, -, h_step_hyp_29370, -, -, h_step_hyp_34918, -⟩ :=
    CoreArithmeticNs60.core_arithmetic_prop_lem_3226 core_arithmetic_eq_lem_20226 core_arithmetic_eq_lem_12288 CoreArithmeticNs3958.core_arithmetic_eq_lem_12862
  have hπ : 0 ≤ K.π := h.normDef_24.1.le
  have hμ := h.core_arithmetic_le_lem_5734
  have h_eq_hyp_676 := h_step_hyp_34918 K.level a.frame y _ _ _ (K.mvpolyPolyFinrankDef 60) (10 * K.π) K.μ (hrp.core_arithmetic_prop_lem_586 h) le_rfl
    (by push_cast; linarith) (by simp)
  have h_eq_hyp_6476 := h_step_hyp_34918 K.level a.frame _ _ _ _ (k / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (h_step_hyp_7328 k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.level.coreArithmeticDef_304 ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (h.core_arithmetic_le_lem_3370 (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (h.core_arithmetic_le_lem_3050 9) hμ
    linarith [h.coreArithmeticDef_1400.2.1]
  have h_coeff_eq_hyp_48 := h_step_hyp_34918 K.level a.frame _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (h_step_hyp_29370 K.level a.frame y _ _ _ _ _ _ h_eq_hyp_676 h_eq_hyp_6476 polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_61164) le_rfl le_rfl hm
  have htop := a.top _ _ hind.2
    (add_nonneg (add_nonneg (h.core_arithmetic_le_lem_6698 60).le (by positivity)) (Real.sqrt_nonneg _)) h_coeff_eq_hyp_48
  have h_le_hyp_14672 : k ≤ K.level.core_arithmetic_le_lem_1038 :=
    h_step_hyp_39216.trans ((Nat.le_mul_of_pos_left _ (h.core_arithmetic_le_lem_418 60)).trans h.low.1)
  have combinatoricsGraphDef_132 := core_arithmetic_prop_of_log_prime_lem d K.level.finrank_lt_lem_104.box K.level.prop_fld_876 h_le_hyp_14672 hfin polynomial_rings_le_of_mvpoly_poly_lem_152.2.1
      h_eq_hyp_5880 a.convex_measure_eq_lem_7024 hp
    h.core_arithmetic_le_lem_4924.le (h.core_arithmetic_le_lem_6698 10).le hdist (hb y) htop h_coeff_ne_zero_hyp_14
  have hC : K.level.schemesCurvesDef_788 * (K.level.core_arithmetic_le_lem_1038 : ℝ) * Real.log (2 * K.level.core_arithmetic_le_lem_1038) ≤
      K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR : (1 : ℝ) ≤ K.level.core_arithmetic_le_lem_1038 := by exact_mod_cast K.level.prop_fld_876
    have diff_on_diff_exists_lem_8 : Real.log (2 * K.level.core_arithmetic_le_lem_1038) ≤ 2 * K.level.core_arithmetic_le_lem_1038 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.level.schemesCurvesDef_788 * (K.level.core_arithmetic_le_lem_1038 : ℝ) * Real.log (2 * K.level.core_arithmetic_le_lem_1038)
        ≤ K.level.schemesCurvesDef_788 * K.level.core_arithmetic_le_lem_1038 * (2 * K.level.core_arithmetic_le_lem_1038) :=
          mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (mul_nonneg K.level.finrank_lt_lem_104.nonneg (by linarith))
      _ = 2 * K.level.schemesCurvesDef_788 * (K.level.core_arithmetic_le_lem_1038 : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.matrix_linear_le_lem_536
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_1566 h k _ _ hk₁ hk₂ hnx
    (core_arithmetic_le_lem_5364 y T k)) h.core_arithmetic_le_lem_4924.le
  have matrix_linear_mem_lem_1702 : √(8 * (K.level.core_arithmetic_le_lem_1038 : ℝ) * K.level.η) = K.level.coreArithmeticDef_2036 := rfl
  rw [matrix_linear_mem_lem_1702] at combinatoricsGraphDef_132
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hk₀ : (0 : ℝ) < k)
  linarith

end CoreArithmeticLawsNs2.CoreArithmeticNs64

end ExplicitBounds.CoreArithmeticNs3364
