module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart9
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618MatrixLinearLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

variable {𝔽 : Type} [Field 𝔽] [Infinite 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}

theorem core_arithmetic_le_lem_6688 (hM : M.mass_2 = 1) {h : M.F} {PolynomialRingsNs1248 R₀ k : ℕ} (hk : 1 ≤ k) (hh : ConvexMeasureNs836 h PolynomialRingsNs1248)
    (h_eq_hyp_1778 : PolynomialRingsNs1248 ≤ k * R₀) : dist (convex_measure_eq_lem_3002 (R₀ + 1) ((k : ℝ≥0)⁻¹ • h)) ((k : ℝ≥0)⁻¹ • h) ≤ 1 := by
  have hm : mass_2 (M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact hM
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
      have : ((R₀ : ℝ) + 1) < a := by have h2' := h2; push Not at h2'; push_cast at h2'; linarith
      nlinarith
  unfold convex_measure_eq_lem_3002
  rw [h_step_hyp_26082, dist_comm]
  refine (FilteredRingGrading.convex_measure_le_lem_3330 one_pos _).trans ?_
  rw [hm]
  simp

theorem witt_subspace_eq_lem_2240 (hM : M.mass_2 = 1) {k : ℕ} (D : Data2 M k) {p p' : 𝔽 × 𝔽} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p').matrix_linear_eq_lem_3254 := by
  have hm : mass_2 (M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact hM
  have h1 := FilteredRingGrading.convex_measure_eq_lem_4926 hm (D.matrixLinearDef_38.convex_measure_eq_lem_120 p)
  have h2 := FilteredRingGrading.convex_measure_eq_lem_4926 hm (D.matrixLinearDef_38.convex_measure_eq_lem_120 p')
  rw [D.matrixLinearDef_38.convex_measure_eq_lem_5304 hp, D.sum_eq_lem_2154 hp] at h1
  rw [D.matrixLinearDef_38.convex_measure_eq_lem_5304 hp', D.sum_eq_lem_2154 hp'] at h2
  exact (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 (h1.trans h2.symm)

theorem core_arithmetic_le_lem_4534 (hM : M.mass_2 = 1) {k : ℕ} (D : Data2 M k) {p : 𝔽 × 𝔽} (hp : p ≠ 0) :
    norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).matrix_linear_eq_lem_3254 ≤ D.PolynomialRingsNs1248 :=
  core_arithmetic_le_lem_6752 hM (D.convex_measure_eq_lem_882 hp)

theorem sum_le_lem_672 {k : ℕ} (D : Data2 M k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) : D.PolynomialRingsNs1248 ≤ k * R₀ := by
  unfold Data2.PolynomialRingsNs1248
  calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
    _ = k * R₀ := by simp

end AnalyticZeroFree.Field
