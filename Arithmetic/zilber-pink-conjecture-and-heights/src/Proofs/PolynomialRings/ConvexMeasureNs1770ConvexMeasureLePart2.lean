module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureLePart2
import Proofs.ConvexMeasure.ConvexMeasureCubeNsCubeConvexMeasure696Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem ConvexMeasureNs860.convex_measure_le_of_measurable_lem_16 (S : ConvexMeasureNs860 dep) (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) {a : WittSubspaceNs1048.CombinatoricsGraphNs4 dep}
    (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.CoreArithmeticNs3504) :
    matrixLinearDef_900 (S.abelianHeightsDef_4 t) - matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12) ≤ matrixLinearDef_900 (S.abelianHeightsDef_4 (t + a)) := by
  have e := convex_measure_eq_lem_1664 (S.h.μ (MvPolynomial.monomial a 1)) (S.abelianHeightsDef_4 t)
  have h₁ := core_arithmetic_le_lem_1328 ((S.mvpoly_poly_abs_mem_lem_2 a).abelianHeightsDef_4 t)
  have h₂ := core_arithmetic_le_lem_1328 (inf_le_inf_left (S.abelianHeightsDef_4 t) (S.mvpoly_poly_le_lem_66 h))
  linarith

namespace ConvexMeasureCubeNs
variable (S : ConvexMeasureNs860 dep)

private theorem polynomial_rings_le_lem_1214 {t t' : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ}
    (ht : t ∈ card_le_lem_4 (IsConvexMeasureLePred64 S) (2 * S.P.Δ) S.P.Δ)
    (ht' : t' ∈ card_le_lem_4 (IsConvexMeasureLePred64 S) (3 * S.P.Δ) S.P.Δ) :
    matrixLinearDef_900 (S.abelianHeightsDef_4 t) - matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12) ≤ matrixLinearDef_900 (S.abelianHeightsDef_4 t') := by
  have hq β : (0 : ℝ) < IsConvexMeasureLePred64 S β := one_pos.trans_le (card_le_lem_928 S β)
  simp only [core_arithmetic_iff_lem (card_le_lem_928 S), div_lt_iff₀ (hq _), le_div_iff₀ (hq _)] at ht ht'
  have hN : 4 * S.P.Δ ≤ S.CoreArithmeticNs3504 := by
    linarith [convex_measure_le_lem_1752 S, S.convex_measure_le_lem_1602, show S.P.N ≤ S.CoreArithmeticNs3504 from Nat.le_ceil _]
  have hle β : t β ≤ t' β := by
    exact_mod_cast (by linarith [(ht β).2, (ht' β).1] : (t β : ℝ) ≤ t' β)
  convert S.convex_measure_le_of_measurable_lem_16 t (a := Finsupp.equivFunOnFinite.symm (t' - t)) fun β => ?_ using 3
  · funext β; simp [Nat.add_sub_cancel' (hle β)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, Pi.sub_apply]
  refine (Nat.sub_le _ _).trans ((Nat.cast_le (α := ℝ)).1 ?_)
  push_cast
  nlinarith [(ht' β).2, hq β]

private theorem sum_mem_lem_582 (a : ℝ) :
    ∑ t ∈ card_le_lem_4 (IsConvexMeasureLePred64 S) a S.P.Δ, matrixLinearDef_900 (S.abelianHeightsDef_4 t) = matrixLinearDef_900 (S.m.a.G.core_arithmetic_prop_lem_12 (IsConvexMeasureIffPred2 S a)) := by
  simpa only [top_inf_eq] using (sum_mem_lem_878 (S := S) (a := a) (Z := ⊤) fun _ => le_top).symm

private theorem card_sum_le_lem_174 : ∑ t ∈ card_le_lem_4 (IsConvexMeasureLePred64 S) (2 * S.P.Δ) S.P.Δ, matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12) ≤
    5 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε ^ 2 *
      (S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) := by
  simp only [inf_comm (S.abelianHeightsDef_4 _)]
  rw [← sum_mem_lem_878 S.convex_measure_eq_lem_4630]
  refine le_trans (core_arithmetic_le_lem_1328 (inf_le_inf_left _ (S.m.a.G.matrix_linear_eq_zero_lem_30 fun d hd _ => ?_))) S.kernel
  intro β
  linarith [(convex_measure_le_lem_4012 hd β).2, convex_measure_le_lem_1752 S, S.convex_measure_le_lem_1602, show S.P.N ≤ S.CoreArithmeticNs3504 from Nat.le_ceil _]

private theorem card_le_of_matrix_lem_2 {a : ℝ} (ha : 0 ≤ a) : (card_le_lem_4 (IsConvexMeasureLePred64 S) a S.P.Δ).card ≤
    (1 + 2 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε) *
      S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.prodDef_138 := by
  refine (card_prod_le_lem_42 (card_le_lem_928 S) ha (by linarith [S.convex_measure_le_lem_1602])).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (combinatorics_graph_le_lem_4 (by linarith [S.convex_measure_le_lem_1602]) zero_le_one
    S.ok.ε_pos.le (by linarith [S.ok.matrix_linear_mem_of_mvpoly_poly_lem_134])
    (by linarith [combinatorics_graph_le_lem_22 S, card_le_lem_356 S, S.ok.ε_pos])) S.convex_measure_le_lem_4058.le

private theorem card_le_lem_432 {a : ℝ} (ha : 0 ≤ a) :
    (1 - Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε) *
      S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.prodDef_138 ≤
      (card_le_lem_4 (IsConvexMeasureLePred64 S) a S.P.Δ).card := by
  refine le_trans ?_ (card_prod_le_lem_16 (card_le_lem_928 S) ha (by linarith [S.convex_measure_le_lem_1602]))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (combinatorics_graph_le_lem_2068 _ (by linarith [S.convex_measure_le_lem_1602]) (by linarith [card_le_lem_534 S])
    (by linarith [S.ok.matrix_linear_mem_of_mvpoly_poly_lem_134])) S.convex_measure_le_lem_4058.le

private theorem abs_exists_of_card_lem_2 {η : ℝ}
    (hη : η = (13 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) + 1) * S.P.ε) :
    ∃ t ∈ card_le_lem_4 (IsConvexMeasureLePred64 S) (2 * S.P.Δ) S.P.Δ,
      |matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.P.r / S.prodDef_138| ≤ 5 * η * (S.P.r / S.prodDef_138) ∧
      matrixLinearDef_900 (S.abelianHeightsDef_4 t ⊓ S.card_eq_lem_12) ≤ 5 * η * (S.P.r / S.prodDef_138) := by
  have hΔ : 0 < S.P.Δ := by linarith [S.convex_measure_le_lem_1602]
  have hV := mul_pos (pow_pos hΔ (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep))) S.convex_measure_le_lem_4058
  have hVr : S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.prodDef_138 * (S.P.r / S.prodDef_138) =
      S.P.r * S.P.Δ ^ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) := by field_simp [S.convex_measure_le_lem_4058.ne']
  have := combinatorics_graph_le_lem_22 S
  have := card_le_lem_356 S
  have hε := S.ok.ε_pos
  subst hη
  refine core_arithmetic_eventually_of_abs_lem hV (div_pos S.ok.r_pos S.convex_measure_le_lem_4058) (by positivity) (by linarith) hε
    (by linarith) (fun _ => matrix_le_lem_220 _) (Finset.card_pos.1 ?_) ((card_le_of_matrix_lem_2 S (by linarith)).trans ?_)
    ((card_le_lem_432 S (by linarith)).trans' ?_) ?_ ?_ ?_ fun _ ht _ ht' => polynomial_rings_le_lem_1214 S ht ht'
  · exact_mod_cast (mul_pos (mul_pos (by linarith) (pow_pos hΔ _)) S.convex_measure_le_lem_4058).trans_le
      (card_le_lem_432 S (a := 2 * S.P.Δ) (by linarith))
  all_goals try rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hV.le
  all_goals rw [hVr]
  · rw [sum_mem_lem_582]; exact card_le_lem_996 le_rfl (by linarith [convex_measure_le_lem_1752 S])
  · rw [sum_mem_lem_582]; exact card_le_lem_398 (by linarith) (by linarith [convex_measure_le_lem_1752 S])
  · exact (card_sum_le_lem_174 S).trans (mul_le_mul_of_nonneg_right (by nlinarith)
      (mul_pos S.ok.r_pos (pow_pos hΔ _)).le)
end ConvexMeasureCubeNs

theorem prod_eq_zero_of_coeff_lem (dep : ι → ℕ) : SchemesCurvesNs866 dep fun S C => ∃ t, S.GeneralPosition t C := by
  refine ⟨5 * (13 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) + 1), 1, by positivity, one_pos,
    fun S _ => ?_⟩
  obtain ⟨t, ht, hm, hk⟩ := ConvexMeasureCubeNs.abs_exists_of_card_lem_2 S rfl
  rw [ConvexMeasureCubeNs.core_arithmetic_iff_lem (ConvexMeasureCubeNs.card_le_lem_928 S)] at ht
  have hP := S.convex_measure_le_lem_4058
  rw [← mul_div_assoc, le_div_iff₀ hP] at hm hk
  refine ⟨t, fun β => (ht β).1, fun β => by linarith [(ht β).2], ?_, by linarith⟩
  rw [show S.prodDef_138 * matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.P.r = (matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.P.r / S.prodDef_138) * S.prodDef_138 by
    field_simp [hP.ne'], abs_mul, abs_of_pos hP]
  linarith

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
