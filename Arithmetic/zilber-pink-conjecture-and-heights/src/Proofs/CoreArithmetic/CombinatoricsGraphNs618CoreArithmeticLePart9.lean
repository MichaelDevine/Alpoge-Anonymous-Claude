module

public import Proofs.WittSubspace.CombinatoricsGraphNs618WittSubspaceEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExistsPart7
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprimePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

theorem core_arithmetic_le_lem_5052 {L : Type*} [CoreArithmeticExtendNs4 L] {t : ℝ≥0} (ht : t ≠ 0) (x : FilteredRingGrading L) : (t • x).matrix_linear_eq_lem_3254 = t • x.matrix_linear_eq_lem_3254 := by
  apply FilteredRingGrading.ext
  funext a
  simp only [FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 ht, FilteredRingGrading.integral_le_lem_12]
  congr 1
  field_simp

variable {A : MatrixLinearNs110}

theorem core_arithmetic_le_lem_6688 {h : A.M.F} {PolynomialRingsNs1248 R₀ k : ℕ} (hk : 1 ≤ k) (hh : ConvexMeasureNs836 h PolynomialRingsNs1248) (h_eq_hyp_1778 : PolynomialRingsNs1248 ≤ k * R₀) :
    dist (convex_measure_eq_lem_3002 (R₀ + 1) ((k : ℝ≥0)⁻¹ • h)) ((k : ℝ≥0)⁻¹ • h) ≤ 1 := by
  have core_arithmetic_exists_lem_758 : ((k : ℝ≥0)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (show k ≠ 0 by omega))
  have h_le_hyp_14672 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_eq_hyp_4054 : (PolynomialRingsNs1248 : ℝ) ≤ k * R₀ := by exact_mod_cast h_eq_hyp_1778
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_hyp_26082 : ((k : ℝ≥0)⁻¹ • h).convex_measure_le_lem_8 ((R₀ + 1 : ℕ) : ℝ≥0) = (k : ℝ≥0)⁻¹ • h := by
    apply FilteredRingGrading.ext
    funext a
    rw [FilteredRingGrading.convex_measure_le_lem_2954]
    have hs : ((k : ℝ≥0)⁻¹ • h).step a = h.step (a * k) := by
      rw [FilteredRingGrading.convex_measure_eq_lem_7182 core_arithmetic_exists_lem_758]
      congr 1
      simp [div_eq_mul_inv]
    split_ifs with h1 h2
    · rw [hs]
      refine (top_le_iff.1 ?_).symm
      rw [← hh.2.1]
      apply h.anti
      have : a ≤ -((R₀ : ℝ) + 1) := by have h_eq_hyp_8490 := h1; push_cast at h_eq_hyp_8490; linarith
      nlinarith
    · rfl
    · rw [hs]
      refine (le_bot_iff.1 ?_).symm
      rw [← hh.2.2]
      apply h.anti
      have : ((R₀ : ℝ) + 1) < a := by have h2' := h2; push_neg at h2'; push_cast at h2'; linarith
      nlinarith
  unfold convex_measure_eq_lem_3002
  rw [h_step_hyp_26082, dist_comm]
  refine (FilteredRingGrading.convex_measure_le_lem_3330 one_pos _).trans ?_
  rw [MatrixLinearNs370.convex_measure_eq_lem_2252 A]
  simp

theorem witt_subspace_eq_lem_2240 {k : ℕ} (D : Data2 A.M k) {p p' : ℚ × ℚ} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p').matrix_linear_eq_lem_3254 := by
  have hm : mass_2 (A.M.Sub Unit) = 1 := MatrixLinearNs370.convex_measure_eq_lem_2252 A
  have h1 := FilteredRingGrading.convex_measure_eq_lem_4926 hm (D.matrixLinearDef_38.convex_measure_eq_lem_120 p)
  have h2 := FilteredRingGrading.convex_measure_eq_lem_4926 hm (D.matrixLinearDef_38.convex_measure_eq_lem_120 p')
  rw [D.matrixLinearDef_38.convex_measure_eq_lem_5304 hp, D.sum_eq_lem_2154 hp] at h1
  rw [D.matrixLinearDef_38.convex_measure_eq_lem_5304 hp', D.sum_eq_lem_2154 hp'] at h2
  exact (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 (h1.trans h2.symm)

theorem core_arithmetic_le_lem_4534 {k : ℕ} (D : Data2 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254 ≤ D.PolynomialRingsNs1248 :=
  WittSubspaceNs838.matrix_linear_le_lem_668 (D.convex_measure_eq_lem_882 hp)

theorem sum_le_lem_672 {k : ℕ} (D : Data2 A.M k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) : D.PolynomialRingsNs1248 ≤ k * R₀ := by
  unfold Data2.PolynomialRingsNs1248
  calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
    _ = k * R₀ := by simp

theorem core_arithmetic_le_lem_3454 {k : ℕ} (D : Data2 A.M k) {a : ℝ} (ha : a ≤ -(D.PolynomialRingsNs1248 : ℝ)) : D.matrixLinearDef_38.step a = MatrixLinearNs1896.const ⊤ := by
  show D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a) = MatrixLinearNs1896.const ⊤
  have hc : ⌈a⌉ ≤ -(D.PolynomialRingsNs1248 : ℤ) := Int.ceil_le.2 (by exact_mod_cast ha)
  have hi : 2 * D.PolynomialRingsNs1248 < D.IsArtinGaloisLtPred2 a := by unfold Data2.IsArtinGaloisLtPred2; omega
  apply MatrixLinearNs1896.ext
  funext e'
  rw [MatrixLinearNs1896.convex_measure_eq_lem_7372]
  exact D.abs_le_lem_1034 hi e'

theorem core_arithmetic_lt_lem_900 {k : ℕ} (D : Data2 A.M k) {a : ℝ} (ha : (D.PolynomialRingsNs1248 : ℝ) < a) : D.matrixLinearDef_38.step a = MatrixLinearNs1896.const ⊥ := by
  show D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a) = MatrixLinearNs1896.const ⊥
  have hc : (D.PolynomialRingsNs1248 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  have hi : D.IsArtinGaloisLtPred2 a = 0 := by unfold Data2.IsArtinGaloisLtPred2; omega
  rw [hi]
  apply MatrixLinearNs1896.ext
  funext e'
  rw [MatrixLinearNs1896.convex_measure_eq_lem_694]
  exact D.matrix_linear_eq_lem_8132 e'

theorem core_arithmetic_le_lem_2912 (𝔟 : MatrixLinearNs1896 A.M) : 𝔟.artinGaloisDef_56 ≤ 1 := by
  rw [← 𝔟.convex_measure_ne_zero_lem_90 (p := ((1 : ℚ), (0 : ℚ))) (by simp)]
  calc ConvexMeasureNs826.matrixLinearDef_900 (𝔟.convex_measure_eq_lem_120 (1, 0)) ≤ ConvexMeasureNs826.matrixLinearDef_900 (⊤ : A.M.Sub Unit) := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone le_top
    _ = 1 := by rw [ConvexMeasureNs826.card_eq_lem_38, A.mass]; simp

end AnalyticZeroFree
