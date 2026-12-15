module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Exp50
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart6
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart82
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart29
import Proofs.ConvexMeasure.ConvexMeasureNs2096ConvexMeasureLePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace ArtinGaloisNs526
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem convex_measure_eq_lem_1214 (h : Ext L) : mass_2 (h.W.M.Sub Unit) = 1 := by
  rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact h.W.mass

theorem log_le_lem_656 (h : Ext L) (p : CoreArithmeticNs226 L) : 0 ≤ h.galoisLogCardDef p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

def artinGaloisDef_198 (h : ConvexMeasureReductionNs L) : h.ConvexMeasureNs := ⟨∅, fun _ => Chain2.o, fun p => (h.norm_iff_lem p).convex_measure_eq_zero_lem_570⟩

theorem artin_galois_le_lem_1606 (h : ConvexMeasureReductionNs L) (y : h.W.M.F) : h.logSumDef_14 (artinGaloisDef_198 h) y = h.height_2 y := by
  simp [ConvexMeasureReductionNs.logSumDef_14, artinGaloisDef_198]

theorem abs_le_lem_290 (h : ConvexMeasureReductionNs L) (p : CoreArithmeticNs226 L) (y y' : h.W.M.F) (n : (h.norm_iff_lem p).T.toConvexMeasureNs1682.X)
    (hn : (h.norm_iff_lem p).convex_measure_eq_lem_7024 n = 0) :
    |(h.norm_iff_lem p).b y n - (h.norm_iff_lem p).b y' n| ≤ dist y y' * dist n Chain2.o := by
  have key := ((h.norm_iff_lem p).abs_eq_zero_lem_218 y y').2.2.2.2 n Chain2.o hn (h.norm_iff_lem p).convex_measure_eq_zero_lem_570
  simp only [(h.norm_iff_lem p).convex_measure_eq_zero_lem_268, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (FilteredRingGrading.abs_le_lem_1176 (convex_measure_eq_lem_1214 h.toExt) y y') dist_nonneg)

theorem artin_galois_le_lem_1182 (h : ConvexMeasureReductionNs L) (ν : h.ConvexMeasureNs) (y y' : h.W.M.F) (K : ℝ) (hK : h.height_2 y' ≤ h.height_2 y + K) :
    h.logSumDef_14 ν y' ≤ h.logSumDef_14 ν y + K + dist y' y * h.logSumDef_12 ν := by
  unfold ConvexMeasureReductionNs.logSumDef_14 ConvexMeasureReductionNs.logSumDef_12
  have key : ∑ p ∈ ν.supp, h.galoisLogCardDef p * (h.norm_iff_lem p).b y (ν.n p) -
      ∑ p ∈ ν.supp, h.galoisLogCardDef p * (h.norm_iff_lem p).b y' (ν.n p) ≤
      dist y' y * ∑ p ∈ ν.supp, h.galoisLogCardDef p * dist (ν.n p) Chain2.o := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hb := abs_le_lem_290 h p y y' (ν.n p) (ν.convex_measure_eq_lem_7024 p)
    rw [dist_comm y y'] at hb
    have hw := log_le_lem_656 h.toExt p
    calc h.galoisLogCardDef p * (h.norm_iff_lem p).b y (ν.n p) - h.galoisLogCardDef p * (h.norm_iff_lem p).b y' (ν.n p)
        = h.galoisLogCardDef p * ((h.norm_iff_lem p).b y (ν.n p) - (h.norm_iff_lem p).b y' (ν.n p)) := by ring
      _ ≤ h.galoisLogCardDef p * (dist y' y * dist (ν.n p) Chain2.o) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) hw
      _ = dist y' y * (h.galoisLogCardDef p * dist (ν.n p) Chain2.o) := by ring
  linarith

theorem artin_galois_prop_lem_1562 {h : Ext L} {K K' : Finset CombinatoricsGraphNs16} {x : h.W.M.F} (hK : K ⊆ K') (hx : ConvexMeasureConeNs26 K x) :
    ConvexMeasureConeNs26 K' x :=
  fun g I' hg hd => hx g I' hg (hd.mono_left hK)

theorem artin_galois_eq_lem_2380 {h : Ext L} {K : Finset CombinatoricsGraphNs16} {x : h.W.M.F} (hx : ConvexMeasureConeNs26 K x) : ConvexMeasureConeNs26 K x.matrix_linear_eq_lem_3254 := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14] at e ⊢
  simp only [FilteredRingGrading.matrix_linear_eq_lem_3254, ConvexMeasureNs210.convex_measure_eq_lem_1200, ConvexMeasureNs210.convex_measure_eq_lem_6816, e]

theorem artin_galois_prop_lem_2510 {h : Ext L} {K K' : Finset CombinatoricsGraphNs16} {x x' : h.W.M.F} (hx : ConvexMeasureConeNs26 K x) (hx' : ConvexMeasureConeNs26 K' x') :
    ConvexMeasureConeNs26 (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := artin_galois_prop_lem_1562 Finset.subset_union_left hx g I' hg hd
  have e' := artin_galois_prop_lem_1562 Finset.subset_union_right hx' g I' hg hd
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14] at e e' ⊢
  rw [ConvexMeasureNs210.convex_measure_eq_lem_4974, e, e']

theorem artin_galois_le_lem_3104 (h : Ext L) (y : h.W.M.F) : norm_integral_eq_of_measurable_lem (absDef_564 y) ≤ norm_integral_eq_of_measurable_lem y := by
  obtain ⟨hN, h_step_hyp_48096, -⟩ := h.artin_galois_eq_lem_2322 y
  have hip := (h.convex_measure_iff_lem_368 (h.matrixMatrixDef_14 y)).1 hN _ (h.artin_galois_eq_lem_348 y y 0 1).1
  have hsq := convex_measure_le_lem_3988 (h.matrixMatrixDef_14 y) (absDef_564 y)
  rw [← h_step_hyp_48096, hip] at hsq
  nlinarith [convex_measure_eq_zero_lem_728 (absDef_564 y), convex_measure_eq_zero_lem_728 y, sq_nonneg (norm_integral_eq_of_measurable_lem (h.matrixMatrixDef_14 y))]

theorem galois_exists_lem_4 (h : Ext L) (u u' : h.W.M.F) : norm_integral_eq_of_measurable_lem (absDef_564 u) ≤ norm_integral_eq_of_measurable_lem (absDef_564 u') + dist u u' :=
  ConvexMeasureNs1908.convex_measure_le_lem_900 u u'

end ArtinGaloisNs526

namespace ConvexMeasureReductionNs
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_eq_lem_7392 : ∃ c : ℝ, ∀ artinGaloisDef_1328 ≥ c, h.IsLogDisjointExistsPred artinGaloisDef_1328 := by
  classical
  obtain ⟨c0, hc0⟩ := h.toExt.disjoint_card_exists_lem
  obtain ⟨artinGaloisDef_92, h_eq_hyp_5226⟩ := h.expDef_50
  have hd : (1 : ℝ) ≤ (Fintype.card h.D : ℝ) := by
    have e := Module.finrank_pos (R := ℚ) (M := L)
    rw [Module.finrank_eq_card_basis h.b] at e
    exact_mod_cast e
  set ConvexMeasureNs358 : ℝ := 8 * (Fintype.card h.D : ℝ) ^ 2 with h_step_hyp_41934
  have h_le_hyp_11256 : 8 ≤ ConvexMeasureNs358 := by nlinarith
  set matrix_linear_eq_lem_4104 := max artinGaloisDef_92 0 with h_step_hyp_37664
  have polynomial_rings_eq_lem_496 : 0 ≤ matrix_linear_eq_lem_4104 := le_max_right _ _
  have hB0 : h.IsLogLePred24 matrix_linear_eq_lem_4104 := h_eq_hyp_5226 matrix_linear_eq_lem_4104 (le_max_left _ _)
  have h_log_eq_hyp_6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M : ℝ := 1 + Real.log (8 * (ConvexMeasureNs358 + 1)) / Real.log 2 with h_step_hyp_22732
  have h_step_hyp_11456 : 0 ≤ Real.log (8 * (ConvexMeasureNs358 + 1)) := Real.log_nonneg (by nlinarith)
  have hM : 0 ≤ M := by positivity
  set K : ℝ := matrix_linear_eq_lem_4104 * (ConvexMeasureNs358 + 1) * M + |c0| / Real.log 2 with h_step_hyp_26958
  have hK : 0 ≤ K := by positivity
  refine ⟨2 * ConvexMeasureNs358 + 3 + K, fun artinGaloisDef_1328 prop_fld_2202 => ?_⟩
  intro y R B δ I I₀ hy hI hR hδ hδ1
  clear_value ConvexMeasureNs358 matrix_linear_eq_lem_4104 M K
  have hm := ArtinGaloisNs526.convex_measure_eq_lem_1214 h.toExt
  have h_step_hyp_14068 : 0 ≤ R := by linarith
  set core_arithmetic_exists_lem_50 := norm_integral_eq_of_measurable_lem (absDef_564 y) with h_step_hyp_50352
  have h_le_hyp_8392 : 0 ≤ core_arithmetic_exists_lem_50 := convex_measure_eq_zero_lem_728 _
  have h_ne_zero_hyp_2022 : core_arithmetic_exists_lem_50 ≤ R :=
    (ArtinGaloisNs526.artin_galois_le_lem_3104 h.toExt y).trans (ConvexMeasureNs2096.convex_measure_le_lem_708 hm h_step_hyp_14068 hy.range)
  obtain ⟨φ, J, h_step_hyp_12420, h_measurable_hyp_72, h_step_hyp_11270, h_lt_hyp_1466, h_mem_hyp_384, hN, h_ne_zero_hyp_396⟩ := hc0 y I₀ hy.mean
  rw [← h_step_hyp_50352] at h_mem_hyp_384 h_ne_zero_hyp_396
  set ε := δ / 8 with h_step_hyp_16728
  have hε : 0 < ε := by positivity
  set ArtinGaloisNs1956 := ConvexMeasureNs358 * R + 2 * ε with h_step_hyp_32272
  obtain ⟨yr, h_step_hyp_46320, h_step_hyp_2196, h_step_hyp_20766, h_step_hyp_44450, h_step_hyp_33280⟩ :=
    ArtinGaloisNs1232.artin_galois_le_lem_700 h.toExt (R' := ArtinGaloisNs1956) hε hy.fin hy.range (by nlinarith) hI
  obtain ⟨matrix_linear_iff_lem_150, h_step_hyp_40710, h_step_hyp_47294, h_step_hyp_7136, h_step_hyp_20450, h_step_hyp_12516⟩ :=
    ArtinGaloisNs1232.artin_galois_le_lem_700 h.toExt (R' := ArtinGaloisNs1956) hε h_step_hyp_12420 h_mem_hyp_384 (by nlinarith) h_step_hyp_11270
  have h_le_hyp_12172 : ε ≤ ArtinGaloisNs1956 := by nlinarith
  clear_value core_arithmetic_exists_lem_50 ε ArtinGaloisNs1956
  have prod_prop_lem := hB0 yr matrix_linear_iff_lem_150 ε ArtinGaloisNs1956 hε h_le_hyp_12172 h_step_hyp_46320 h_step_hyp_40710 h_step_hyp_2196 h_step_hyp_47294 (ArtinGaloisNs526.artinGaloisDef_198 h) ∅ (by simp)
  simp only [Finset.sum_empty, add_zero, ArtinGaloisNs526.artin_galois_le_lem_1606] at prod_prop_lem
  set z := yr ⊞₂ matrix_linear_iff_lem_150 with h_step_hyp_5108
  have h_step_hyp_12176 : h.ConvexMeasureReductionNs2 z := h.abs_le_lem_2318 h_step_hyp_46320 h_step_hyp_40710
  have h_mem_hyp_2100 : ConvexMeasureExactNs z (2 * ArtinGaloisNs1956) := ConvexMeasureExactNs.convex_measure_eq_lem_7608 ⟨h_step_hyp_2196.2.1, h_step_hyp_2196.2.2⟩ ⟨h_step_hyp_47294.2.1, h_step_hyp_47294.2.2⟩
  have h_step_hyp_32508 : |yr.integrable_integral_eq_of_tendsto_lem| ≤ 2 * ε := by
    have e := FilteredRingGrading.abs_le_lem_2170 hm yr y
    rw [hy.mean, sub_zero] at e
    linarith
  have h_eq_hyp_932 : |matrix_linear_iff_lem_150.integrable_integral_eq_of_tendsto_lem| ≤ 2 * ε := by
    have e := FilteredRingGrading.abs_le_lem_2170 hm matrix_linear_iff_lem_150 φ
    rw [h_measurable_hyp_72, sub_zero] at e
    linarith
  have h_norm_sum_le_hyp_2 : |z.integrable_integral_eq_of_tendsto_lem| ≤ 4 * ε := by
    rw [h_step_hyp_5108, FilteredRingGrading.convex_measure_eq_lem_1062]
    have := abs_add_le yr.integrable_integral_eq_of_tendsto_lem matrix_linear_iff_lem_150.integrable_integral_eq_of_tendsto_lem
    linarith
  have hr := Ext.IsRat.matrix_linear_eq_lem_3254 (h := h.toExt) h_step_hyp_12176 h_mem_hyp_2100
  set x := y ⊞₂ φ with h_step_hyp_6264
  have hxm : x.integrable_integral_eq_of_tendsto_lem = 0 := by rw [h_step_hyp_6264, FilteredRingGrading.convex_measure_eq_lem_1062, hy.mean, h_measurable_hyp_72, add_zero]
  have h_norm_lt_hyp_44 : dist z x ≤ 4 * ε := by
    have := convex_measure_eq_lem_7224 yr matrix_linear_iff_lem_150 y φ
    linarith
  have h_mem_hyp_934 : dist z.matrix_linear_eq_lem_3254 x ≤ 4 * ε := ((MatrixLinearNs370.abs_le_lem_1176 hm z hxm).1).trans h_norm_lt_hyp_44
  have h_step_hyp_31066 : norm_integral_eq_of_measurable_lem φ ≤ ConvexMeasureNs358 * core_arithmetic_exists_lem_50 := ConvexMeasureNs2096.convex_measure_le_lem_708 hm (by positivity) h_mem_hyp_384
  have h_step_hyp_27774 : dist x y = norm_integral_eq_of_measurable_lem φ := by rw [dist_comm]; exact convex_measure_le_lem_3588 y φ
  have hdist : dist z.matrix_linear_eq_lem_3254 y ≤ ConvexMeasureNs358 * core_arithmetic_exists_lem_50 + 4 * ε := by
    have := dist_triangle z.matrix_linear_eq_lem_3254 x y
    linarith
  have h_step_hyp_54340 : absDef_564 x = 0 := (MatrixLinearNs370.convex_measure_iff_lem_368 x).1 hN
  have h_ne_zero_hyp_398 : norm_integral_eq_of_measurable_lem (absDef_564 z.matrix_linear_eq_lem_3254) ≤ 4 * ε := by
    have := ArtinGaloisNs526.galois_exists_lem_4 h.toExt z.matrix_linear_eq_lem_3254 x
    rw [h_step_hyp_54340, convex_measure_iff_lem_362] at this
    linarith
  set Λ := Real.log (2 * R / δ) with h_step_hyp_40176
  have hΛ : Real.log 2 ≤ Λ := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; linarith
  have h_le_hyp_6862 : 0 ≤ Λ := h_log_eq_hyp_6.le.trans hΛ
  clear_value Λ
  have h_le_hyp_9798 : 2 * ε ≤ R := by rw [h_step_hyp_16728]; linarith
  have h_le_hyp_15334 : ArtinGaloisNs1956 ≤ (ConvexMeasureNs358 + 1) * R := by rw [h_step_hyp_32272]; linarith
  have h_lt_hyp_1096 : 0 < ArtinGaloisNs1956 := hε.trans_le h_le_hyp_12172
  have val_fld_5668 : Real.log (2 * ArtinGaloisNs1956 / ε) ≤ Real.log (8 * (ConvexMeasureNs358 + 1)) + Λ := by
    rw [h_step_hyp_40176, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    calc 2 * ArtinGaloisNs1956 / ε = 16 * ArtinGaloisNs1956 / δ := by rw [h_step_hyp_16728]; field_simp; ring
      _ ≤ 16 * ((ConvexMeasureNs358 + 1) * R) / δ := div_le_div_of_nonneg_right (by nlinarith) hδ.le
      _ = 8 * (ConvexMeasureNs358 + 1) * (2 * R / δ) := by    ring
  have hL2 : Real.log (8 * (ConvexMeasureNs358 + 1)) ≤ Real.log (8 * (ConvexMeasureNs358 + 1)) / Real.log 2 * Λ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h_log_eq_hyp_6]
    exact mul_le_mul_of_nonneg_left hΛ h_step_hyp_11456
  have hL : Real.log (2 * ArtinGaloisNs1956 / ε) ≤ M * Λ := by
    calc Real.log (2 * ArtinGaloisNs1956 / ε) ≤ Real.log (8 * (ConvexMeasureNs358 + 1)) + Λ := val_fld_5668
      _ ≤ Real.log (8 * (ConvexMeasureNs358 + 1)) / Real.log 2 * Λ + Λ := by linarith
      _ = M * Λ := by rw [h_step_hyp_22732]; ring
  have h_le_hyp_4022 : 0 ≤ Real.log (2 * ArtinGaloisNs1956 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have h_le_hyp_13030 : 0 ≤ ConvexMeasureNs358 + 1 := by linarith only [h_le_hyp_11256]
  have h_log_hyp_38 : matrix_linear_eq_lem_4104 * ArtinGaloisNs1956 * Real.log (2 * ArtinGaloisNs1956 / ε) ≤ matrix_linear_eq_lem_4104 * (ConvexMeasureNs358 + 1) * M * (R * Λ) := by
    calc matrix_linear_eq_lem_4104 * ArtinGaloisNs1956 * Real.log (2 * ArtinGaloisNs1956 / ε) ≤ matrix_linear_eq_lem_4104 * ((ConvexMeasureNs358 + 1) * R) * (M * Λ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h_le_hyp_15334 polynomial_rings_eq_lem_496) hL h_le_hyp_4022 (mul_nonneg polynomial_rings_eq_lem_496 (mul_nonneg h_le_hyp_13030 h_step_hyp_14068))
      _ = matrix_linear_eq_lem_4104 * (ConvexMeasureNs358 + 1) * M * (R * Λ) := by ring
  have h_log_abs_le_hyp : h.height_2 matrix_linear_iff_lem_150 ≤ |c0| / Real.log 2 * (R * Λ) := by
    have h1 : c0 * core_arithmetic_exists_lem_50 ≤ |c0| * R :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) h_le_hyp_8392).trans (mul_le_mul_of_nonneg_left h_ne_zero_hyp_2022 (abs_nonneg _))
    have h2 : |c0| * R ≤ |c0| / Real.log 2 * (R * Λ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h_log_eq_hyp_6]
      have e := mul_le_mul_of_nonneg_left hΛ (mul_nonneg (abs_nonneg c0) h_step_hyp_14068)
      have e' : |c0| * R * Real.log 2 ≤ |c0| * R * Λ := e
      calc |c0| * R * Real.log 2 ≤ |c0| * R * Λ := e'
        _ = |c0| * (R * Λ) := by ring
    linarith only [h1, h2, h_step_hyp_20450, h_ne_zero_hyp_396]
  have h_le_hyp_9458 : 0 ≤ R * Λ := mul_nonneg h_step_hyp_14068 h_le_hyp_6862
  have h_le_hyp_5724 : K ≤ artinGaloisDef_1328 := by linarith only [prop_fld_2202, h_le_hyp_11256, hK]
  have h_le_hyp_864 : h.height_2 z ≤ h.height_2 y + artinGaloisDef_1328 * R * Λ := by
    have e2 : K * (R * Λ) ≤ artinGaloisDef_1328 * (R * Λ) := mul_le_mul_of_nonneg_right h_le_hyp_5724 h_le_hyp_9458
    have matrix_linear_eq_lem_9940 : K * (R * Λ) = matrix_linear_eq_lem_4104 * (ConvexMeasureNs358 + 1) * M * (R * Λ) + |c0| / Real.log 2 * (R * Λ) := by rw [h_step_hyp_26958]; ring
    have : artinGaloisDef_1328 * R * Λ = artinGaloisDef_1328 * (R * Λ) := by ring
    rw [this]
    linarith only [e2, matrix_linear_eq_lem_9940, prod_prop_lem, h_step_hyp_44450, h_log_abs_le_hyp, h_log_hyp_38]
  have h_eq_hyp_7622 : h.height_2 z.matrix_linear_eq_lem_3254 ≤ h.height_2 y + artinGaloisDef_1328 * R * Λ := hr.ht.trans h_le_hyp_864
  have hcR : (2 * ConvexMeasureNs358 + 3) * R ≤ artinGaloisDef_1328 * R := mul_le_mul_of_nonneg_right (by linarith only [prop_fld_2202, hK]) h_step_hyp_14068
  have h_cont_hyp_188 : ConvexMeasureNs358 * core_arithmetic_exists_lem_50 ≤ artinGaloisDef_1328 * core_arithmetic_exists_lem_50 := mul_le_mul_of_nonneg_right (by linarith only [prop_fld_2202, hK, h_le_hyp_11256]) h_le_hyp_8392
  have h_step_hyp_14102 : 8 * ε = δ := by rw [h_step_hyp_16728]; ring
  refine ⟨z.matrix_linear_eq_lem_3254, J, h_lt_hyp_1466, ArtinGaloisNs526.artin_galois_eq_lem_2380 (ArtinGaloisNs526.artin_galois_prop_lem_2510 h_step_hyp_20766 h_step_hyp_7136), ?_, ?_, ?_, ?_⟩
  · refine hr.mono ?_ ?_
    · have e : 2 * ArtinGaloisNs1956 = 2 * (ConvexMeasureNs358 * R) + 4 * ε := by rw [h_step_hyp_32272]; ring
      linarith only [e, h_norm_sum_le_hyp_2, hcR, h_step_hyp_14102, hδ1, hR]
    · linarith only [hy.ht, h_le_hyp_864]
  · linarith only [hdist, h_cont_hyp_188, h_step_hyp_14102, hε]
  · linarith only [h_ne_zero_hyp_398, h_step_hyp_14102, hε]
  · intro ν
    exact ArtinGaloisNs526.artin_galois_le_lem_1182 h ν y z.matrix_linear_eq_lem_3254 _ h_eq_hyp_7622

end ConvexMeasureReductionNs


end AnalyticZeroFree.Field
