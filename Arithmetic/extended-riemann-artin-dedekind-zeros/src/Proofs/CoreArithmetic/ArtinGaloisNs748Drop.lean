module

public import Proofs.CoreArithmetic.ArtinGaloisNs748CoreArithmeticEq

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
open scoped NNReal

variable {𝔏 : Type*} [CoreArithmeticExtendNs4 𝔏] {X : Type*} [MetricSpace X]

namespace CoreArithmeticNs3676

variable (S : CoreArithmeticNs3676 𝔏 X) {ConvexMeasureNs1540 : Set (FilteredRingGrading 𝔏)} {Y : Finset (FilteredRingGrading 𝔏)} {P : Finset (FilteredRingGrading 𝔏 × FilteredRingGrading 𝔏)}
  {e ε κ r r' : ℝ} {Λ : X}

theorem CoreArithmeticNs50.drop (hΛ : Λ ∈ S.ComplexAnalyticNs18) (hst : S.CoreArithmeticNs50 ConvexMeasureNs1540 Y P e ε Λ) (hL : IsComputableExistsPred12 Y P r)
    (combinatoricsGraphDef_90 : IsAbsLePred120 Y r' κ ConvexMeasureNs1540) {A : ℝ≥0} {u z w : FilteredRingGrading 𝔏} (h_not_hyp_8 : A • u ∈ Y) (hu : IsCardLePred12 u)
    (hz : z ∈ ConvexMeasureNs1540) (hw : IsCardLePred12 w) (h_eq_hyp_822 : A • w ∈ ConvexMeasureNs1540) (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    |S.wittSubspaceDef_534 Λ z (S.R Λ (A • (u ⊞₂ w))) - S.wittSubspaceDef_534 Λ z (S.R Λ (A • w))| ≤
      2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) := by
  have hcb : ∀ p q : FilteredRingGrading 𝔏, IsCardLePred12 p → IsCardLePred12 q → IsCardLePred12 (p ⊞₂ q) := by
    intro p q hp hq
    have h1 := CoreArithmeticNs3666.convex_measure_le_lem_3684 (FilteredRingGrading.const (1 : ℝ) : FilteredRingGrading 𝔏) p q
    have h2 := CoreArithmeticNs3666.convex_measure_le_lem_3684 (FilteredRingGrading.const (-1 : ℝ) : FilteredRingGrading 𝔏) p q
    simp only [FilteredRingGrading.convex_measure_eq_lem_1096] at h1 h2
    unfold IsCardLePred12 at hp hq ⊢
    exact le_antisymm (by linarith) (by linarith)
  obtain ⟨h_exists_hyp_348, -⟩ := hL
  obtain ⟨h_step_hyp_42896, -⟩ := h_exists_hyp_348 _ h_not_hyp_8
  obtain ⟨deriv_card_coeff_prop_lem, -, hzr, h_lt_hyp_340⟩ := combinatoricsGraphDef_90 z hz
  obtain ⟨h_step_hyp_30992, h_step_hyp_3474, -, h_step_hyp_5880⟩ := combinatoricsGraphDef_90 _ h_eq_hyp_822
  have hr' : 0 ≤ r' := (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 z).trans hzr
  have hn1 : S.R Λ (A • w) ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 Λ 1 := Or.inr ⟨Λ, Set.mem_singleton _, A • w, h_eq_hyp_822, rfl⟩
  have hn2 : S.R Λ (A • w) ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 Λ 2 := Or.inl hn1
  have h_le_hyp_4200 : S.R (S.R Λ (A • w)) z ∈ S.coreArithmeticDef_120 ConvexMeasureNs1540 Λ 2 :=
    Or.inr ⟨S.R Λ (A • w), hn1, z, hz, rfl⟩
  obtain ⟨a, ha⟩ := h_step_hyp_3474
  have hnB : S.R Λ (A • w) ∈ S.ComplexAnalyticNs18 := S.prop_fld_2328 Λ hΛ _ h_step_hyp_30992 a ha
  have h_eq_hyp_5868 := (abs_le.mp (h_step_hyp_5880 _ h_not_hyp_8)).1
  have h_abs_hyp_80 : |tensorLiouvilleDef_126 (A • u) z| ≤ κ := h_lt_hyp_340 _ h_not_hyp_8
  have hg1 : S.wittSubspaceDef_534 (S.R Λ (A • w)) (A • u) (S.R (S.R Λ (A • w)) z) ≤ e + κ := by
    have h1 := hst.abelian_heights_le_lem_226 _ h_le_hyp_4200 _ h_not_hyp_8
    have h2 := S.prop_fld_608 Λ hΛ (A • u) (A • w) h_step_hyp_42896 h_step_hyp_30992
    unfold wittSubspaceDef_534 at h1 ⊢
    linarith
  have hswap := S.core_arithmetic_le_of_abs_lem_6 hnB h_step_hyp_42896 deriv_card_coeff_prop_lem h_abs_hyp_80 hg1 (by linarith)
    (by linarith : norm_integral_eq_of_measurable_lem z ≤ r' + 1) (by linarith : (1 : ℝ) ≤ r' + 1)
  have h_le_hyp_12408 : e + κ + κ = e + 2 * κ := by ring
  rw [h_le_hyp_12408] at hswap
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := S.prop_fld_608 _ hnB z (A • u) deriv_card_coeff_prop_lem h_step_hyp_42896
  have h_le_hyp_13596 : -κ ≤ tensorLiouvilleDef_126 z (A • u) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500]
    exact (abs_le.mp h_abs_hyp_80).1
  have prod_prop_lem : A • (u ⊞₂ w) = A • u ⊞₂ A • w := CoreArithmeticNs3666.convex_measure_eq_lem_5054 A u w
  have h_step_hyp_50860 : S.defect Λ (A • u) (A • w) ≤ e + κ := by
    have h1 := hst.abelian_heights_le_lem_226 _ hn2 _ h_not_hyp_8
    unfold defect
    linarith
  have has_deriv_eq_lem_62 := S.core_arithmetic_le_lem_6126 hΛ h_step_hyp_42896 h_step_hyp_30992 ⟨a, ha⟩
  rw [← prod_prop_lem] at has_deriv_eq_lem_62
  have hd : dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤ √(2 * (e + κ)) := by
    calc _ = √(dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ ≤ √(2 * (e + κ)) := Real.sqrt_le_sqrt (by linarith)
  have hm1 : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := by
    apply S.prop_fld_256 Λ hΛ
    rw [prod_prop_lem]
    exact hcb _ _ h_step_hyp_42896 h_step_hyp_30992
  have matrix_linear_eq_zero_lem_508 : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.prop_fld_256 _ hnB _ h_step_hyp_42896
  have hlip := S.core_arithmetic_le_lem_1526 _ hm1 _ matrix_linear_eq_zero_lem_508 z 0 deriv_card_coeff_prop_lem FilteredRingGrading.convex_measure_eq_zero_lem_854
  rw [S.mvpoly_poly_eq_lem_1076 _ hm1, S.mvpoly_poly_eq_lem_1076 _ matrix_linear_eq_zero_lem_508, sub_zero, sub_zero] at hlip
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : |S.b z (S.R Λ (A • (u ⊞₂ w))) - S.b z (S.R (S.R Λ (A • w)) (A • u))| ≤
      r' * √(2 * (e + κ)) :=
    hlip.trans (mul_le_mul hzr hd dist_nonneg hr')
  have hpos : 0 ≤ 2 * (r' + 1) * √(e + 2 * κ) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)
  have hsq : 0 ≤ r' * √(2 * (e + κ)) := mul_nonneg hr' (Real.sqrt_nonneg _)
  unfold wittSubspaceDef_534 at hswap ⊢
  rw [abs_le] at polynomial_rings_mem_of_mvpoly_poly_lem_170 ⊢
  constructor <;> linarith [polynomial_rings_mem_of_mvpoly_poly_lem_170.1, polynomial_rings_mem_of_mvpoly_poly_lem_170.2]

end CoreArithmeticNs3676

end ArtinDedekindLSeries.ArtinGaloisNs748
