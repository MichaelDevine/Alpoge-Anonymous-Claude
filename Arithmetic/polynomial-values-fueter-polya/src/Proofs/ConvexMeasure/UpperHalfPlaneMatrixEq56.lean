module
public import Proofs.ConvexMeasure.UpperHalfPlaneIntegralEq454
public import Proofs.MatrixLinear.UpperHalfPlaneCombinatoricsGraphEq

@[expose] public section

open UpperHalfPlane Complex
open scoped MatrixGroups Manifold

noncomputable section

namespace UpperHalfPlane

open MeasureTheory
open scoped Pointwise

private lemma matrix_eq_lem_56 (γ : SL(2, ℤ)) (z : ℍ) :
    γ • z = (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ : SL(2, ℝ)) • z := by
  rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  simp

private lemma convex_measure_eq_lem_3804 (γ : SL(2, ℤ)) (x y : ℍ) : dist (γ • x) (γ • y) = dist x y := by
  rw [matrix_eq_lem_56 γ x, matrix_eq_lem_56 γ y]
  exact dist_smul _ _ _

private lemma convex_measure_eq_lem_4370 (γ : SL(2, ℤ)) :
    γ • Metric.ball coreArithmeticDef_1272 (1 / 5) = Metric.ball (γ • coreArithmeticDef_1272) (1 / 5) := by
  ext ζ
  rw [Set.mem_smul_set_iff_inv_smul_mem, Metric.mem_ball, Metric.mem_ball,
    ← convex_measure_eq_lem_3804 γ, smul_inv_smul]

open Classical in
private lemma card_le_lem_972 (t : Finset SL(2, ℤ)) (ζ : ℍ) :
    (t.filter fun γ => ζ ∈ Metric.ball (γ • coreArithmeticDef_1272) (1 / 5)).card ≤ 2 := by
  set S := t.filter fun γ => ζ ∈ Metric.ball (γ • coreArithmeticDef_1272) (1 / 5)
  rcases S.eq_empty_or_nonempty with hS | ⟨γ₀, h_step_hyp_46566⟩
  · rw [hS]
    simp
  have hsub : S ⊆ {γ₀, γ₀ * -1} := by
    intro γ hγ
    have h0 := (Finset.mem_filter.mp h_step_hyp_46566).2
    have h1 := (Finset.mem_filter.mp hγ).2
    rw [Metric.mem_ball] at h0 h1
    have hlt : dist coreArithmeticDef_1272 ((γ₀⁻¹ * γ) • coreArithmeticDef_1272) < 2 / 5 := by
      rw [← convex_measure_eq_lem_3804 γ₀, mul_smul, smul_inv_smul]
      calc dist (γ₀ • coreArithmeticDef_1272) (γ • coreArithmeticDef_1272)
          ≤ dist ζ (γ₀ • coreArithmeticDef_1272) + dist ζ (γ • coreArithmeticDef_1272) :=
            dist_triangle_left _ _ _
        _ < 2 / 5 := by linarith
    have hfix : (γ₀⁻¹ * γ) • coreArithmeticDef_1272 = coreArithmeticDef_1272 := by
      by_contra coeff_ne_zero_of_val_lem
      exact absurd (matrix_linear_le_lem_1590 coeff_ne_zero_of_val_lem) (not_le.mpr hlt)
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases (matrix_linear_iff_lem_1206 _).mp hfix with h | h
    · left
      rw [inv_mul_eq_iff_eq_mul, mul_one] at h
      exact h
    · right
      exact inv_mul_eq_iff_eq_mul.mp h
  calc S.card ≤ ({γ₀, γ₀ * -1} : Finset SL(2, ℤ)).card := Finset.card_le_card hsub
    _ ≤ ({γ₀ * -1} : Finset SL(2, ℤ)).card + 1 := Finset.card_insert_le _ _
    _ = 2 := by simp

private lemma sum_le_lem_1236 (t : Finset SL(2, ℤ)) (U : ℍ → ENNReal) (ζ : ℍ) :
    ∑ γ ∈ t, (Metric.ball (γ • coreArithmeticDef_1272) (1 / 5)).indicator U ζ ≤ 2 * U ζ := by
  classical
  simp only [Set.indicator_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  gcongr
  convert (Nat.cast_le (α := ENNReal)).mpr (card_le_lem_972 t ζ)

private lemma integral_eq_of_measurable_lem_20 {s B : Set ℍ} (hs : MeasurableSet s) (hsB : s ⊆ B)
    (U : ℍ → ENNReal) : ∫⁻ ζ in s, U ζ = ∫⁻ ζ in B, s.indicator U ζ := by
  rw [lintegral_indicator hs, Measure.restrict_restrict hs, Set.inter_eq_left.mpr hsB]

private lemma sum_integral_le_of_measurable_lem_4 {ι : Type*} (s : Finset ι) (μ : Measure ℍ) (f : ι → ℍ → ENNReal) :
    ∑ i ∈ s, ∫⁻ ζ, f i ζ ∂μ ≤ ∫⁻ ζ, ∑ i ∈ s, f i ζ ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

theorem sum_integral_le_lem_16 (t : Finset SL(2, ℤ)) {z : ℍ} {ρ : ℝ}
    (ht : ∀ γ ∈ t, dist z (γ • coreArithmeticDef_1272) + 1 / 5 ≤ ρ) (U : ℍ → ENNReal) :
    ∑ γ ∈ t, ∫⁻ ζ in Metric.ball coreArithmeticDef_1272 (1 / 5), U (γ • ζ)
        ≤ 2 * ∫⁻ ζ in Metric.ball z ρ, U ζ := by
  have hγ : ∀ γ ∈ t, ∫⁻ ζ in Metric.ball coreArithmeticDef_1272 (1 / 5), U (γ • ζ) =
      ∫⁻ ζ in Metric.ball z ρ, (Metric.ball (γ • coreArithmeticDef_1272) (1 / 5)).indicator U ζ := by
    intro γ hγt
    rw [← integral_eq_lem_454, convex_measure_eq_lem_4370]
    refine integral_eq_of_measurable_lem_20 Metric.isOpen_ball.measurableSet ?_ U
    exact Metric.ball_subset_ball' (by rw [dist_comm]; linarith [ht γ hγt])
  rw [Finset.sum_congr rfl hγ]
  calc ∑ γ ∈ t, ∫⁻ ζ in Metric.ball z ρ, (Metric.ball (γ • coreArithmeticDef_1272) (1 / 5)).indicator U ζ
      ≤ ∫⁻ ζ in Metric.ball z ρ, ∑ γ ∈ t, (Metric.ball (γ • coreArithmeticDef_1272) (1 / 5)).indicator U ζ :=
        sum_integral_le_of_measurable_lem_4 _ _ _
    _ ≤ ∫⁻ ζ in Metric.ball z ρ, 2 * U ζ := lintegral_mono (sum_le_lem_1236 t U)
    _ = 2 * ∫⁻ ζ in Metric.ball z ρ, U ζ := lintegral_const_mul' _ _ (by norm_num)

end UpperHalfPlane
