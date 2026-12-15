module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810CoreArithmetic12
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearNePart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1972Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart11
import Proofs.WittSubspace.WittSubspaceNs806AbsLe760Part2
import Proofs.WittSubspace.PlacedTensorLiouvilleSumMem2178Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCutIntegrableEq96
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666 MeasureTheory

private theorem sum_mem_of_matrix_det_lem_2 {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}
    (D : ConvexMeasureNs2026.Data2 M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ}
    (hz : ConvexMeasureNs836 z R) (h_eq_hyp_1778 : 1 ≤ D.PolynomialRingsNs1248) :
    ∑ e ∈ Finset.range (2 * D.PolynomialRingsNs1248), (D.matrixLinearDef_1052 (e + 1)).matrixDef_630 g z R = D.matrixLinearDef_38.matrixDef_630 g z R + D.PolynomialRingsNs1248 * z.integrable_integral_eq_of_tendsto_lem := by
  set f : ℝ → ℝ := fun a => (D.matrixLinearDef_38.step a).matrixDef_630 g z R - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0 with hf
  have hint : Integrable f :=
    ConvexMeasureNs168.integrable_supp_integral_eq_lem D.matrixLinearDef_38 (fun b => b.matrixDef_630 g z R)
      (by
        show (MatrixLinearNs1896.const (⊥ : M.Sub Unit)).matrixDef_630 g z R = 0
        rw [ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 hg hz]; exact ConvexMeasureNs2080.convex_measure_eq_zero_lem_618 _)
      (by
        show (MatrixLinearNs1896.const (⊤ : M.Sub Unit)).matrixDef_630 g z R = z.integrable_integral_eq_of_tendsto_lem
        rw [ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 hg hz]; exact FilteredRingGrading.convex_measure_eq_lem_2104 _)
  have h_eq_hyp_4054 : (1 : ℝ) ≤ D.PolynomialRingsNs1248 := by exact_mod_cast h_eq_hyp_1778
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((D.PolynomialRingsNs1248 : ℝ) - j - 1) (D.PolynomialRingsNs1248 - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * D.PolynomialRingsNs1248)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have hidx : ∀ j a, a ∈ s j → D.IsArtinGaloisLtPred2 a = j + 1 := by
    intro j a ha
    simp only [hs, Set.mem_Ioc] at ha
    have hc : ⌈a⌉ = (D.PolynomialRingsNs1248 : ℤ) - j := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [ha.1, ha.2]
    simp only [ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2, hc]; omega
  have hae : ∀ᵐ a : ℝ, a ≠ 0 := by
    rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]; exact measure_singleton 0
  have zmodDef_48 : ∀ j, ∫ a in s j, f a = (D.matrixLinearDef_1052 (j + 1)).matrixDef_630 g z R - if D.PolynomialRingsNs1248 ≤ j then z.integrable_integral_eq_of_tendsto_lem else 0 := by
    intro j
    rw [setIntegral_congr_ae measurableSet_Ioc
      (g := fun _ => (D.matrixLinearDef_1052 (j + 1)).matrixDef_630 g z R - if D.PolynomialRingsNs1248 ≤ j then z.integrable_integral_eq_of_tendsto_lem else 0) ?_]
    · simp [setIntegral_const, Real.volume_real_Ioc]
    · filter_upwards [hae] with a ha0 ha
      have ha' := ha
      simp only [hs, Set.mem_Ioc] at ha'
      simp only [hf]
      rw [show D.matrixLinearDef_38.step a = D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a) from rfl, hidx j a ha]
      by_cases hj : D.PolynomialRingsNs1248 ≤ j
      · have : (D.PolynomialRingsNs1248 : ℝ) ≤ j := by exact_mod_cast hj
        rw [if_pos (lt_of_le_of_ne (by    linarith [ha'.2]) ha0), if_pos hj]
      · have : (j : ℝ) + 1 ≤ D.PolynomialRingsNs1248 := by exact_mod_cast (Nat.lt_of_not_le hj)
        rw [if_neg (by linarith [ha'.1]),     if_neg hj]
  have hout : ∀ a, a ∉ ⋃ j ∈ Finset.range (2 * D.PolynomialRingsNs1248), s j → f a = 0 := by
    intro a ha
    simp only [Set.mem_iUnion, Finset.mem_range, not_exists, not_and] at ha
    simp only [hf]
    rw [show D.matrixLinearDef_38.step a = D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a) from rfl]
    by_cases hlo : a ≤ -(D.PolynomialRingsNs1248 : ℝ)
    · have hc : ⌈a⌉ ≤ -(D.PolynomialRingsNs1248 : ℤ) := Int.ceil_le.2 (by push_cast; exact hlo)
      have he : 2 * D.PolynomialRingsNs1248 < D.IsArtinGaloisLtPred2 a := by simp only [ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2]; omega
      rw [ConvexMeasureNs168.matrix_linear_le_lem_1914 D he, ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 hg hz, FilteredRingGrading.convex_measure_eq_lem_2104,
        if_pos (by linarith), sub_self]
    · by_cases hhi : (D.PolynomialRingsNs1248 : ℝ) < a
      · have hc : (D.PolynomialRingsNs1248 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast hhi)
        have he : D.IsArtinGaloisLtPred2 a = 0 := by simp only [ConvexMeasureNs2026.Data2.IsArtinGaloisLtPred2]; omega
        rw [he, ConvexMeasureNs168.matrix_linear_lt_lem_82 D, ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 hg hz, ConvexMeasureNs2080.convex_measure_eq_zero_lem_618,
          if_neg (by linarith), sub_self]
      · exfalso
        rw [not_le] at hlo
        rw [not_lt] at hhi
        have hc1 : -(D.PolynomialRingsNs1248 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; exact hlo)
        have norm_le_lem_26 : ⌈a⌉ ≤ (D.PolynomialRingsNs1248 : ℤ) := Int.ceil_le.2 (by exact_mod_cast hhi)
        have h_step_hyp_16642 : (((D.PolynomialRingsNs1248 : ℤ) - ⌈a⌉).toNat : ℤ) = D.PolynomialRingsNs1248 - ⌈a⌉ := by omega
        have h_le_hyp_10940 : ((((D.PolynomialRingsNs1248 : ℤ) - ⌈a⌉).toNat : ℕ) : ℝ) = D.PolynomialRingsNs1248 - ⌈a⌉ := by exact_mod_cast h_step_hyp_16642
        apply ha (((D.PolynomialRingsNs1248 : ℤ) - ⌈a⌉).toNat) (by omega)
        simp only [hs, Set.mem_Ioc]
        rw [h_le_hyp_10940]
        constructor
        · linarith [Int.ceil_lt_add_one a]
        · linarith [Int.le_ceil a]
  have hU : ∫ a in ⋃ j ∈ Finset.range (2 * D.PolynomialRingsNs1248), s j, f a = ∫ a, f a :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hout
  have hsplit : ∫ a in ⋃ j ∈ Finset.range (2 * D.PolynomialRingsNs1248), s j, f a =
      ∑ j ∈ Finset.range (2 * D.PolynomialRingsNs1248), ∫ a in s j, f a :=
    integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn
  have h_step_hyp_51620 : ∑ j ∈ Finset.range (2 * D.PolynomialRingsNs1248), (if D.PolynomialRingsNs1248 ≤ j then z.integrable_integral_eq_of_tendsto_lem else 0) = D.PolynomialRingsNs1248 * z.integrable_integral_eq_of_tendsto_lem := by
    rw [two_mul, Finset.sum_range_add,
      Finset.sum_eq_zero fun j hj => if_neg (by rw [Finset.mem_range] at hj; omega)]
    simp
  have h_eq_hyp_1326 : D.matrixLinearDef_38.matrixDef_630 g z R = ∫ a, f a := rfl
  rw [h_eq_hyp_1326, ← hU, hsplit, Finset.sum_congr rfl fun j _ => zmodDef_48 j, Finset.sum_sub_distrib, h_step_hyp_51620]
  ring

namespace WittSubspaceNs1028

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

def ackermannBound (v : Fin k) (n : ℕ) : ℝ :=
  F.MatrixLinearNs1918 * (F.E.matrixLinearDef_1052 ((k * (2 * F.MatrixLinearNs1918)) - n)).artinGaloisDef_56 + (F.E.matrixLinearDef_1052 ((k * (2 * F.MatrixLinearNs1918)) - n)).matrixDef_630 (F.E.g v) (F.E.z v) F.MatrixLinearNs1918

private theorem combinatorics_graph_eq_lem_4562 : F.E.PolynomialRingsNs1248 = k * F.MatrixLinearNs1918 := by
  simp only [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, F.witt_subspace_eq_lem_1032, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem convex_measure_eq_lem_5920 (v : Fin k) : ConvexMeasureNs836 (F.E.z v) F.MatrixLinearNs1918 := by
  have h := F.E.int v
  rwa [F.witt_subspace_eq_lem_1032 v] at h

private theorem convex_measure_eq_lem_6894 : PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 := by
  rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact A.mass

private theorem convex_measure_ne_zero_lem_180 (v : Fin k) : ((F.node v : ℚ), (1 : ℚ)) ≠ 0 :=
  fun h => one_ne_zero (congrArg Prod.snd h)

theorem sqrt_le_lem_72 (v : Fin k) (n : ℕ) : 0 ≤ F.ackermannBound v n := by
  have h := ConvexMeasureNs826.matrix_le_lem_220 (M := A.M)
    ((F.E.matrixLinearDef_1052 ((k * (2 * F.MatrixLinearNs1918)) - n)).mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g v) (2 * F.MatrixLinearNs1918) ⊓ matrixDef_52 (F.E.z v) F.MatrixLinearNs1918)
  simp only [ackermannBound, MatrixLinearNs1896.matrixDef_630]
  linarith

theorem convex_measure_le_of_sum_lem_2 (v : Fin k) :
    ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), F.ackermannBound v n ≤ tensorLiouvilleDef_126 (F.IsSchemesCurvesNeZeroPred10 v) ((F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((F.node v : ℚ), 1)).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) := by
  have h_eq_hyp_1778 := combinatorics_graph_eq_lem_4562 F
  have h_step_hyp_14040 : 1 ≤ F.E.PolynomialRingsNs1248 := by rw [h_eq_hyp_1778]; have := F.two_le; have := F.prop_fld_2390; nlinarith
  have hN : k * (2 * F.MatrixLinearNs1918) = 2 * F.E.PolynomialRingsNs1248 := by rw [h_eq_hyp_1778]; ring
  have hz := convex_measure_eq_lem_5920 F v
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  set G : ℕ → ℝ := fun e => (F.MatrixLinearNs1918 : ℝ) * (F.E.matrixLinearDef_1052 e).artinGaloisDef_56 + (F.E.matrixLinearDef_1052 e).matrixDef_630 (F.E.g v) (F.E.z v) F.MatrixLinearNs1918
    with hG
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∑ n : Fin (k * (2 * F.MatrixLinearNs1918)), F.ackermannBound v n = ∑ e ∈ Finset.range (2 * F.E.PolynomialRingsNs1248), G (e + 1) := by
    rw [Fin.sum_univ_eq_sum_range (F.ackermannBound v), ← hN,
      ← Finset.sum_range_reflect (fun e => G (e + 1)) (k * (2 * F.MatrixLinearNs1918))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    show F.ackermannBound v j = G (k * (2 * F.MatrixLinearNs1918) - 1 - j + 1)
    rw [show k * (2 * F.MatrixLinearNs1918) - 1 - j + 1 = k * (2 * F.MatrixLinearNs1918) - j by omega]
    rfl
  have hrk : ∑ e ∈ Finset.range (2 * F.E.PolynomialRingsNs1248), (F.E.matrixLinearDef_1052 (e + 1)).artinGaloisDef_56 = F.E.PolynomialRingsNs1248 + ∑ w, (F.E.z w).integrable_integral_eq_of_tendsto_lem := by
    simp only [ConvexMeasureNs2026.Data2.matrix_linear_eq_lem_7864]; exact PlacedTensorLiouville.WittSubspaceNs806.sum_mem_lem_1678 F.E
  have hcon := sum_mem_of_matrix_det_lem_2 F.E.toData2 hg hz h_step_hyp_14040
  have matrix_linear_exists_lem_288 : (-(F.E.g v 0 1), F.E.g v 0 0) = ((F.node v : ℚ), (1 : ℚ)) := by
    rw [F.E.cast v, F.prop_fld_1092 v]; simp [convexMeasureDef_306, matrixMatrixDef_262]
  have combinatoricsGraphDef_132 := (ConvexMeasureNs2026.matrix_linear_le_lem_220 hg F.E.matrixLinearDef_38 (F.E.z v) F.MatrixLinearNs1918 hz).2
  rw [matrix_linear_exists_lem_288] at combinatoricsGraphDef_132
  have h_eq_hyp_8354 := ConvexMeasureNs2026.Data2.sum_eq_lem_2154 F.E.toData2 (convex_measure_ne_zero_lem_180 F v)
  rw [core_arithmetic_eq_of_has_deriv_lem_2]
  simp only [hG, Finset.sum_add_distrib, ← Finset.mul_sum, hrk, hcon]
  unfold IsSchemesCurvesNeZeroPred10
  rw [FilteredRingGrading.convex_measure_eq_lem_1172, FilteredRingGrading.convex_measure_eq_lem_5708, FilteredRingGrading.convex_measure_eq_zero_lem_802, h_eq_hyp_8354, convex_measure_eq_lem_6894]
  linarith

theorem convex_measure_le_lem_502 (v : Fin k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    tensorLiouvilleDef_126 (F.IsSchemesCurvesNeZeroPred10 v) ((F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((F.node v : ℚ), 1)).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) ≤
             norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) * norm_integral_eq_of_measurable_lem ((F.E.matrixLinearDef_38.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) ∧
      tensorLiouvilleDef_126 (F.IsSchemesCurvesNeZeroPred10 v) ((F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((F.node v : ℚ), 1)).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) ≤ (2 * F.MatrixLinearNs1918 : ℕ) * ((k * (2 * F.MatrixLinearNs1918)) : ℕ) := by
  have h_eq_hyp_1778 := combinatorics_graph_eq_lem_4562 F
  have hz := convex_measure_eq_lem_5920 F v
  have hp0 := convex_measure_ne_zero_lem_180 F v
  have hnn : ∀ x : A.M.F, 0 ≤ norm_integral_eq_of_measurable_lem x := fun x => dist_nonneg
  have hsq : ∀ (y : A.M.F) (c : ℝ), norm_integral_eq_of_measurable_lem (y.convex_measure_eq_lem_126 c) ^ 2 = norm_integral_eq_of_measurable_lem y ^ 2 + 2 * c * y.integrable_integral_eq_of_tendsto_lem + c ^ 2 := by
    intro y c
    rw [← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266, FilteredRingGrading.convex_measure_eq_lem_1172, FilteredRingGrading.convex_measure_eq_lem_5708, FilteredRingGrading.convex_measure_eq_zero_lem_802,
      convex_measure_eq_lem_6894]
    ring
  have h_le_hyp_10414 : ∀ x b : ℝ, 0 ≤ x → 0 ≤ b → x ^ 2 ≤ b ^ 2 → x ≤ b := fun x b hx hb h => by nlinarith
  set linear_recurrence_eq_lem_96 := F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((F.node v : ℚ), 1) with core_arithmetic_eq_zero_lem_46
  have core_arithmetic_le_lem_1142 : norm_integral_eq_of_measurable_lem linear_recurrence_eq_lem_96 ^ 2 = norm_integral_eq_of_measurable_lem (F.E.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2 := by
    rw [← F.E.matrixLinearDef_38.matrix_linear_le_lem_1108 hp0, ← F.E.matrixLinearDef_38.matrix_linear_le_lem_1108 hp]
  have hm0 : linear_recurrence_eq_lem_96.integrable_integral_eq_of_tendsto_lem = (F.E.matrixLinearDef_38.convex_measure_eq_lem_120 p).integrable_integral_eq_of_tendsto_lem := by
    rw [ConvexMeasureNs2026.Data2.sum_eq_lem_2154 F.E.toData2 hp0, ConvexMeasureNs2026.Data2.sum_eq_lem_2154 F.E.toData2 hp]
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (linear_recurrence_eq_lem_96.convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) = norm_integral_eq_of_measurable_lem ((F.E.matrixLinearDef_38.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) := by
    rw [← Real.sqrt_sq (hnn (linear_recurrence_eq_lem_96.convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248)), ← Real.sqrt_sq (hnn ((F.E.matrixLinearDef_38.convex_measure_eq_lem_120 p).convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248)),
      hsq, hsq, core_arithmetic_le_lem_1142, hm0]
  have hip : tensorLiouvilleDef_126 (F.IsSchemesCurvesNeZeroPred10 v) (linear_recurrence_eq_lem_96.convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) ≤ norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) * norm_integral_eq_of_measurable_lem (linear_recurrence_eq_lem_96.convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) :=
    (le_abs_self _).trans (CoreArithmeticNs3666.abs_le_lem_606 _ _)
  refine ⟨by rw [← h_step_hyp_16176]; exact hip, ?_⟩
  have h_step_hyp_14068 : (0 : ℝ) ≤ F.MatrixLinearNs1918 := Nat.cast_nonneg _
  have h_step_hyp_53190 : (0 : ℝ) ≤ F.E.PolynomialRingsNs1248 := Nat.cast_nonneg _
  have matrix_linear_eq_lem_13028 := CoreArithmeticNs1568.abs_le_lem_2132 hz
  have hz2 := abs_le.1 (CoreArithmeticNs1568.abs_le_lem_1222 hz)
  have hf := ConvexMeasureNs2026.Data2.convex_measure_eq_lem_882 F.E.toData2 hp0
  rw [← core_arithmetic_eq_zero_lem_46] at hf
  have hf1 := CoreArithmeticNs1568.abs_le_lem_2132 hf
  have hf2 := abs_le.1 (CoreArithmeticNs1568.abs_le_lem_1222 hf)
  have hzs : norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) ≤ 2 * F.MatrixLinearNs1918 := by
    refine h_le_hyp_10414 _ _ (hnn _) (by positivity) ?_
    rw [show F.IsSchemesCurvesNeZeroPred10 v = (F.E.z v).convex_measure_eq_lem_126 F.MatrixLinearNs1918 from rfl, hsq]
    nlinarith [mul_le_mul matrix_linear_eq_lem_13028 matrix_linear_eq_lem_13028 (hnn _) h_step_hyp_14068, mul_le_mul_of_nonneg_left hz2.2 h_step_hyp_14068]
  have matrix_eq_lem_1888 : norm_integral_eq_of_measurable_lem (linear_recurrence_eq_lem_96.convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) ≤ 2 * F.E.PolynomialRingsNs1248 := by
    refine h_le_hyp_10414 _ _ (hnn _) (by positivity) ?_
    rw [hsq]
    nlinarith [mul_le_mul hf1 hf1 (hnn _) h_step_hyp_53190, mul_le_mul_of_nonneg_left hf2.2 h_step_hyp_53190]
  calc tensorLiouvilleDef_126 (F.IsSchemesCurvesNeZeroPred10 v) (linear_recurrence_eq_lem_96.convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) ≤ norm_integral_eq_of_measurable_lem (F.IsSchemesCurvesNeZeroPred10 v) * norm_integral_eq_of_measurable_lem (linear_recurrence_eq_lem_96.convex_measure_eq_lem_126 F.E.PolynomialRingsNs1248) := hip
    _ ≤ (2 * F.MatrixLinearNs1918) * (2 * F.E.PolynomialRingsNs1248) := mul_le_mul hzs matrix_eq_lem_1888 (hnn _) (by positivity)
    _ = ((2 * F.MatrixLinearNs1918 : ℕ) : ℝ) * ((k * (2 * F.MatrixLinearNs1918) : ℕ) : ℝ) := by rw [h_eq_hyp_1778]; push_cast; ring

end WittSubspaceNs1028

end ArtinDedekindLSeries.CoreArithmeticNs1810
