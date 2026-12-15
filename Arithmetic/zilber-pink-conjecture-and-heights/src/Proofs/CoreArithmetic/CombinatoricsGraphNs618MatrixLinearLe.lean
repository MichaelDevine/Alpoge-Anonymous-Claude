module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart9

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

theorem matrix_linear_le_lem_1630 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} (hM : M.mass_2 = 1) {z : M.F} {R : ℕ}
    (h : ConvexMeasureNs836 z R) : norm_integral_eq_of_measurable_lem z ≤ R := by
  have hsq := h.finrank_abs_zmod_eq_lem
  set g : ℝ → ℝ := fun a => ConvexMeasureNs826.matrixLinearDef_900 (z.step a) with hg
  have hanti : ∀ a b : ℝ, a ≤ b → g b ≤ g a := fun a b hab =>
    ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (z.anti hab)
  have hS : ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * ConvexMeasureNs826.matrixLinearDef_900 (z.step (R - i)) ≤ 0 := by
    have hrefl := Finset.sum_range_reflect
      (fun i : ℕ => (2 * (R - i : ℝ) - 1) * ConvexMeasureNs826.matrixLinearDef_900 (z.step (R - i))) (2 * R)
    have h2 : 2 * ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * ConvexMeasureNs826.matrixLinearDef_900 (z.step (R - i)) =
        ∑ i ∈ Finset.range (2 * R), ((2 * (R - i : ℝ) - 1) * ConvexMeasureNs826.matrixLinearDef_900 (z.step (R - i)) +
          (2 * (R - ((2 * R - 1 - i : ℕ) : ℝ)) - 1) * ConvexMeasureNs826.matrixLinearDef_900 (z.step (R - ((2 * R - 1 - i : ℕ) : ℝ)))) := by
      rw [Finset.sum_add_distrib, hrefl]; ring
    have h_abs_hyp_36 : ∀ i ∈ Finset.range (2 * R), ((2 * (R - i : ℝ) - 1) * ConvexMeasureNs826.matrixLinearDef_900 (z.step (R - i)) +
          (2 * (R - ((2 * R - 1 - i : ℕ) : ℝ)) - 1) * ConvexMeasureNs826.matrixLinearDef_900 (z.step (R - ((2 * R - 1 - i : ℕ) : ℝ)))) ≤ 0 := by
      intro i hi
      have hi' : i < 2 * R := Finset.mem_range.1 hi
      have hc : (((2 * R - 1 - i : ℕ)) : ℝ) = 2 * R - 1 - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc]
      have key : ∀ a b : ℝ, (a - b) * (g a - g b) ≤ 0 := by
        intro a b
        rcases le_total a b with hab | hab
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hanti a b hab])
        · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hanti b a hab])
      have := key (R - i) (R - (2 * R - 1 - i))
      simp only [hg] at this
      nlinarith [this]
    linarith [Finset.sum_nonpos h_abs_hyp_36]
  rw [hM, mul_one] at hsq
  have h0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  nlinarith [convex_measure_eq_zero_lem_728 z, sq_nonneg (norm_integral_eq_of_measurable_lem z - R), sq_nonneg (norm_integral_eq_of_measurable_lem z + R)]

theorem core_arithmetic_le_lem_6752 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} (hM : M.mass_2 = 1) {z : M.F} {R : ℕ}
    (h : ConvexMeasureNs836 z R) : norm_integral_eq_of_measurable_lem z.matrix_linear_eq_lem_3254 ≤ R :=
  (FilteredRingGrading.matrix_linear_le_lem_668 (by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact hM) z).trans (matrix_linear_le_lem_1630 hM h)

end AnalyticZeroFree.Field
