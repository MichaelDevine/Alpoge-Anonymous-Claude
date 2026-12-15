module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureCubeNsCubeConvexMeasure696
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem ConvexMeasureNs860.convex_measure_le_of_measurable_lem_16 (S : ConvexMeasureNs860 dep) (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) {a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.CoreArithmeticNs3504) :
    matrixLinearDef_900 (S.abelianHeightsDef_4 t) - matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12) ≤ matrixLinearDef_900 (S.abelianHeightsDef_4 (t + a)) := by
  have rank := convex_measure_eq_lem_1664 (S.h.μ (MvPolynomial.monomial a 1)) (S.abelianHeightsDef_4 t)
  have image := core_arithmetic_le_lem_1328 ((S.mvpoly_poly_abs_mem_lem_2 a).abelianHeightsDef_4 t)
  have kernel := core_arithmetic_le_lem_1328 (inf_le_inf_left (S.abelianHeightsDef_4 t) (S.mvpoly_poly_le_lem_66 h))
  linarith

namespace ConvexMeasureCubeNs
variable (S : ConvexMeasureNs860 dep)

private theorem polynomial_rings_le_lem_1214 {t t' : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ} (ht : t ∈ card_le_lem_4 (IsConvexMeasureLePred64 S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ card_le_lem_4 (IsConvexMeasureLePred64 S) (3 * S.P.Δ) S.P.Δ) : matrixLinearDef_900 (S.abelianHeightsDef_4 t) - matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12) ≤ matrixLinearDef_900 (S.abelianHeightsDef_4 t') := by
  rw [core_arithmetic_iff_lem (card_le_lem_928 S)] at ht ht'
  have pos : ∀ β, 0 < IsConvexMeasureLePred64 S β := fun β => one_pos.trans_le (card_le_lem_928 S β)
  have le : t ≤ t' := fun β => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (pos β)).1
    (by linarith [(ht β).2, (ht' β).1]))
  have shift := S.convex_measure_le_of_measurable_lem_16 t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => by
    have h₁ : (t' β : ℝ) ≤ S.CoreArithmeticNs3504 * IsConvexMeasureLePred64 S β := (div_le_iff₀ (pos β)).1
      (by linarith [(ht' β).2, convex_measure_le_lem_1752 S, S.convex_measure_le_lem_1602, show S.P.N ≤ S.CoreArithmeticNs3504 from Nat.le_ceil _])
    have h₂ : t' β ≤ S.p ^ β.1.2 * S.CoreArithmeticNs3504 := by
      rw [mul_comm]
      exact_mod_cast h₁
    exact (Nat.sub_le _ _).trans h₂
  rwa [Finsupp.coe_equivFunOnFinite_symm, add_tsub_cancel_of_le le] at shift

private theorem sum_mem_lem_582 (a : ℝ) :
    ∑ t ∈ card_le_lem_4 (IsConvexMeasureLePred64 S) a S.P.Δ, matrixLinearDef_900 (S.abelianHeightsDef_4 t) = matrixLinearDef_900 (S.m.a.G.core_arithmetic_prop_lem_12 (IsConvexMeasureIffPred2 S a)) := by
  simpa only [top_inf_eq] using (sum_mem_lem_878 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

private theorem card_sum_le_lem_174 : ∑ t ∈ card_le_lem_4 (IsConvexMeasureLePred64 S) (2 * S.P.Δ) S.P.Δ, matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12) ≤
    5 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) := by
  simp only [inf_comm _ S.card_eq_lem_12]
  rw [← sum_mem_lem_878 S.convex_measure_eq_lem_4630]
  refine le_trans (core_arithmetic_le_lem_1328 (inf_le_inf_left _ (S.m.a.G.matrix_linear_eq_zero_lem_30 ?_))) S.kernel
  intro d hd _ β
  linarith [(convex_measure_le_lem_4012 hd β).2, convex_measure_le_lem_1752 S, S.convex_measure_le_lem_1602, show S.P.N ≤ S.CoreArithmeticNs3504 from Nat.le_ceil _]

private theorem card_le_of_matrix_lem_2 {a : ℝ} (ha : 0 ≤ a) : (card_le_lem_4 (IsConvexMeasureLePred64 S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.prodDef_138 := by
  refine (card_prod_le_lem_42 (card_le_lem_928 S) ha (by linarith [S.convex_measure_le_lem_1602])).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (combinatorics_graph_le_lem_4 (by linarith [S.convex_measure_le_lem_1602]) zero_le_one S.ok.ε_pos.le
    (by linarith [S.ok.matrix_linear_mem_of_mvpoly_poly_lem_134]) (by linarith [combinatorics_graph_le_lem_22 S, card_le_lem_356 S, S.ok.ε_pos])) S.convex_measure_le_lem_4058.le

private theorem card_le_lem_432 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε) * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.prodDef_138 ≤
      (card_le_lem_4 (IsConvexMeasureLePred64 S) a S.P.Δ).card := by
  refine le_trans ?_ (card_prod_le_lem_16 (card_le_lem_928 S) ha (by linarith [S.convex_measure_le_lem_1602]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (combinatorics_graph_le_lem_2068 _ (by linarith [S.convex_measure_le_lem_1602]) (by linarith [card_le_lem_534 S])
    (by linarith [S.ok.matrix_linear_mem_of_mvpoly_poly_lem_134])) S.convex_measure_le_lem_4058.le

private theorem abs_exists_of_card_lem_2 {η : ℝ} (hη : η = (13 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) + 1) * S.P.ε) :
    ∃ t ∈ card_le_lem_4 (IsConvexMeasureLePred64 S) (2 * S.P.Δ) S.P.Δ, |matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.P.r / S.prodDef_138| ≤ 5 * η * (S.P.r / S.prodDef_138) ∧
      matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12) ≤ 5 * η * (S.P.r / S.prodDef_138) := by
  have hΔ := S.convex_measure_le_lem_1602
  have hN := convex_measure_le_lem_1752 S
  have hb := combinatorics_graph_le_lem_22 S
  have hb₀ := card_le_lem_356 S
  have hε := S.ok.ε_pos
  have hV : 0 < S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.prodDef_138 := mul_pos (pow_pos (by linarith) _) S.convex_measure_le_lem_4058
  have total : S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.prodDef_138 * (S.P.r / S.prodDef_138) =
      S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) := by field_simp [S.convex_measure_le_lem_4058.ne']
  have up : 1 + 2 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε ≤ 1 + η := by linarith
  have down : 1 - η ≤ 1 - Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε := by linarith
  have many : ∀ a, 0 ≤ a → (1 - η) * (S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.prodDef_138) ≤ (card_le_lem_4 (IsConvexMeasureLePred64 S) a S.P.Δ).card :=
    fun a ha => by linarith [card_le_lem_432 S ha, mul_le_mul_of_nonneg_right down hV.le]
  refine core_arithmetic_eventually_of_abs_lem (T₂ := card_le_lem_4 (IsConvexMeasureLePred64 S) (3 * S.P.Δ) S.P.Δ) (m := fun t => matrixLinearDef_900 (S.abelianHeightsDef_4 t))
    (k := fun t => matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12)) hV (div_pos S.ok.r_pos S.convex_measure_le_lem_4058) (by linarith) (by linarith) hε
    (by linarith) (fun _ => matrix_le_lem_220 _) ?_ ?_ (many _ (by linarith)) ?_ ?_ ?_ fun _ ht _ ht' => polynomial_rings_le_lem_1214 S ht ht'
  · exact Finset.card_pos.1 (Nat.cast_pos.1 ((mul_pos (by linarith) hV).trans_le (many _ (by linarith))))
  · linarith [card_le_of_matrix_lem_2 S (a := 2 * S.P.Δ) (by linarith), mul_le_mul_of_nonneg_right up hV.le]
  · rw [total, sum_mem_lem_582, hη]
    exact card_le_lem_996 le_rfl (by linarith)
  · rw [total, sum_mem_lem_582, hη]
    exact card_le_lem_398 (by linarith) (by linarith)
  · rw [total]
    refine (card_sum_le_lem_174 S).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith) _)))
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
end ConvexMeasureCubeNs

theorem prod_eq_zero_of_coeff_lem (dep : ι → ℕ) : SchemesCurvesNs866 dep fun S C => ∃ t, S.GeneralPosition t C := by
  refine ⟨5 * (13 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) + 1), 1, by positivity, one_pos, fun S _ => ?_⟩
  obtain ⟨t, ht, mass, ker⟩ := ConvexMeasureCubeNs.abs_exists_of_card_lem_2 S rfl
  rw [ConvexMeasureCubeNs.core_arithmetic_iff_lem (ConvexMeasureCubeNs.card_le_lem_928 S)] at ht
  have back : S.prodDef_138 * (S.P.r / S.prodDef_138) = S.P.r := mul_div_cancel₀ _ S.convex_measure_le_lem_4058.ne'
  have bound : S.prodDef_138 * (5 * ((13 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) + 1) * S.P.ε) * (S.P.r / S.prodDef_138)) =
      5 * (13 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) + 1) * S.P.ε * S.P.r := by
    rw [mul_left_comm, back]
    ring
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, ?_⟩
  · rw [← bound, ← back, ← mul_sub, abs_mul, abs_of_pos S.convex_measure_le_lem_4058, back]
    exact mul_le_mul_of_nonneg_left mass S.convex_measure_le_lem_4058.le
  · exact (mul_le_mul_of_nonneg_left ker S.convex_measure_le_lem_4058.le).trans_eq bound

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
