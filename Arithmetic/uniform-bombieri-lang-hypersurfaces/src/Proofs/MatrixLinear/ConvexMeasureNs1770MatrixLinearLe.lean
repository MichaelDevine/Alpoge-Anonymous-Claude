module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureEq
import Proofs.MatrixLinear.MatrixLinearNs1746MatrixDetNe

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

namespace ConvexMeasureNs860
variable (S : ConvexMeasureNs860 dep)
theorem matrix_linear_le_lem_196 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.X.CoreArithmeticNs16 S.P ≤ S.submoduleCardDef z T θ ∧ S.submoduleCardDef z T θ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.convex_measure_le_lem_1320⟩
theorem matrix_linear_le_lem_1924 (ω : ι → ℝ≥0) (γ : ℝ) : S.X.CoreArithmeticNs16 S.P ≤ S.submoduleDef_106 ω γ ∧ S.submoduleDef_106 ω γ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.convex_measure_le_lem_1320⟩
theorem matrix_linear_le_lem_182 {t C₀} (h : S.GeneralPosition t C₀) (φ : WittSubspaceNs1048.CoreArithmeticNs16 (CoreArithmeticNs2718 S.p) dep) {Z : S.Ω.Sub Unit} (IsConvexMeasureExistsPred82 : S.X.CoreArithmeticNs16 S.P ≤ Z)
    (hφ : (S.abelianHeightsDef_4 t).matrixLinearDef_58 (S.h.ϱ φ) ≤ S.m.lift Z) :
    (S.abelianHeightsDef_4 t).suppSumDef (S.h.bas.equivFun (S.h.π S.P.N φ)) ≤ S.submoduleDef_226 t Z := by
  set v := S.h.bas.equivFun (S.h.π S.P.N φ)
  have statement_type_bridge : S.h.π S.P.N (∑ a, v a • MvPolynomial.monomial a.1 1) = S.h.π S.P.N φ := by
    simp only [map_sum, map_smul, ← S.h.linear_recurrence_eq_lem_400]
    exact S.h.bas.sum_equivFun _
  have log_eventually_lem_8 : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ MatrixLinearNs1746.matrix_linear_mem_lem_2820 S t (S.m.lift (S.X.CoreArithmeticNs16 S.P)) := by
    refine MatrixLinearNs1746.convex_measure_le_lem_120 h ((S.h.dist.ker _ S.convex_measure_le_lem_1372).le ?_)
    rw [LinearMap.mem_ker, map_sub, statement_type_bridge, sub_self]
  have h_mvpoly_poly_mem_hyp_16 : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ MatrixLinearNs1746.matrix_linear_mem_lem_2820 S t (S.m.lift Z) := le_trans log_eventually_lem_8 (S.m.mono IsConvexMeasureExistsPred82)
  exact MatrixLinearNs1746.convex_measure_le_of_mvpoly_poly_lem (((MatrixLinearNs1746.matrix_linear_mem_lem_2820 S t (S.m.lift Z)).sub_mem_iff_right hφ).1 h_mvpoly_poly_mem_hyp_16)
private theorem matrix_linear_le_of_submodule_lem_40 {t C₀} (h : S.GeneralPosition t C₀) {U : Submodule (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.CoreArithmeticNs16 (CoreArithmeticNs2718 S.p) dep)}
    {Z : S.Ω.Sub Unit} (IsConvexMeasureExistsPred82 : S.X.CoreArithmeticNs16 S.P ≤ Z) (hU : U ≤ MatrixLinearNs1746.matrix_linear_mem_lem_2820 S t (S.m.lift Z)) :
    S.submoduleDef_14 t (U.map (S.h.π S.P.N)) ≤ S.submoduleDef_226 t Z := by
  refine matrix_linear_iff_of_submodule_lem_38.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.matrix_linear_le_lem_182 h φ IsConvexMeasureExistsPred82 (hU hφ)
theorem card_le_lem_954 {t C₀} (h : S.GeneralPosition t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.submoduleDef_14 t (S.submoduleDef_160 z T (θ - 3 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ)) ≤ S.submoduleDef_226 t (S.submoduleCardDef z T θ) := by
  rw [submoduleDef_160, ← S.h.dist.prop_fld_2186 _ S.convex_measure_le_lem_1372]
  exact S.matrix_linear_le_of_submodule_lem_40 h (S.matrix_linear_le_lem_196 z T θ).1 (MatrixLinearNs1746.card_le_lem_562 h z T θ)
theorem card_le_lem_1104 {t C₀} (h : S.GeneralPosition t C₀) (ω : ι → ℝ≥0) (γ : ℝ) : S.submoduleDef_14 t (S.submoduleDef_256 ω γ) ≤ S.submoduleDef_226 t (S.submoduleDef_106 ω γ) := by
  rw [submoduleDef_256, ← S.h.dist.log_eventually_lem_8 _ S.convex_measure_le_lem_1372 _ fun l => (ω l).coe_nonneg]
  exact S.matrix_linear_le_of_submodule_lem_40 h (S.matrix_linear_le_lem_1924 ω γ).1 (MatrixLinearNs1746.convex_measure_le_lem_1760 h ω γ)
theorem card_le_lem_744 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : matrixLinearDef_900 (S.submoduleCardDef z T θ) - matrixLinearDef_900 (S.X.CoreArithmeticNs16 S.P) ≤ (convexMeasureDef_662 (artinGaloisDef_1574 dep) S.κ).real
    (S.P.absDef_52 (MatrixLinearNs2330 (fun β => polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T) β) (θ + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ) S.P.N)) :=
  MatrixLinearNs1746.card_le_lem_606 S.X S.P (by linarith [S.convex_measure_le_lem_1602]) _ _ θ
theorem matrix_linear_le_lem_1812 (ω : ι → ℝ≥0) (γ : ℝ) : matrixLinearDef_900 (S.submoduleDef_106 ω γ) - matrixLinearDef_900 (S.X.CoreArithmeticNs16 S.P) ≤
    S.X.convexMeasureDef_642 S.P - (convexMeasureDef_662 (artinGaloisDef_1574 dep) S.κ).real (S.P.absDef_52 (MatrixLinearNs2330 (fun β => ω β.1.1) (γ - 1) S.P.N)) :=
  MatrixLinearNs1746.convex_measure_le_lem_3696 S.X S.P _ γ
end ConvexMeasureNs860
theorem matrix_linear_le_lem_216 (dep : ι → ℕ) (C₀ : ℝ) : SchemesCurvesNs866 dep fun S C => ∀ t, S.GeneralPosition t C₀ → ∀ z T θ, (InjSurjStruct dep T).Nonempty →
    ConvexMeasureNs2062.convexMeasureDef_34 (S.submoduleDef_226 t (S.submoduleCardDef z T θ)) (S.submoduleDef_14 t (S.submoduleDef_160 z T θ)) ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  obtain ⟨C₁, ε₀, hC₁, hε₀, submoduleDef_226⟩ := abs_le_lem_2124 dep C₀
  obtain ⟨C₂, hC₂, card_le_lem_910⟩ := MatrixLinearNs1746.card_le_lem_1018 dep
  obtain ⟨C₃, h_lt_hyp_1176, count⟩ := MatrixLinearNs1746.card_le_lem_886 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) + C₂ + C₃ + 4 * |C₀|, ε₀, by positivity, hε₀,
    fun S hε t h z T θ hT => ?_⟩
  have hτ := MatrixLinearNs1746.matrix_linear_eq_lem_6252 hT
  have wide : (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) * 1 ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.convex_measure_le_lem_1602]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ with h_step_hyp_27092
  have below := S.card_le_lem_954 h z T θ
  have h_step_hyp_41484 := MatrixLinearNs1746.matrix_linear_le_of_submodule_lem_24 S t (MatrixLinearNs1746.mvpoly_poly_finrank_le_lem_18 S z T (show θ' ≤ θ by linarith))
  have det_eq_lem_342 := ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (S.submoduleDef_226 t (S.submoduleCardDef z T θ)) (S.submoduleDef_14 t (S.submoduleDef_160 z T θ')) (S.submoduleDef_14 t (S.submoduleDef_160 z T θ))
  rw [ConvexMeasureNs2062.convex_measure_le_lem_2826 _ (S.submoduleDef_14 t (S.submoduleDef_160 z T θ')), ConvexMeasureNs2062.convex_measure_eq_lem_1834 below, ConvexMeasureNs2062.convex_measure_eq_lem_1834 h_step_hyp_41484] at det_eq_lem_342
  simp only [convex_measure_eq_lem_1920, MatrixLinearNs1746.finrank_eq_of_submodule_lem_20, MatrixLinearNs1746.finrank_eq_lem_126] at det_eq_lem_342
  have len := (abs_le.1 (submoduleDef_226 S hε t h _ (S.matrix_linear_le_lem_196 z T θ).1 (S.matrix_linear_le_lem_196 z T θ).2)).2
  have coreArithmeticDef_646 := S.card_le_lem_744 z T θ
  have flat := (abs_le.1 (MatrixLinearNs1746.card_abs_le_lem_20 S (fun β => polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T) β) (θ + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ))).2
  have cut := (MatrixLinearNs1746.matrix_linear_le_lem_1098 S _ (c := θ + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ) (N₁ := S.P.N) (by linarith)
    (by linarith)).trans (card_le_lem_910 S _ θ' hτ)
  have low := MatrixLinearNs1746.abs_le_lem_1570 h hτ θ'
  have high := count S t h _ θ θ' hτ (by linarith)
  linarith
theorem matrix_linear_exists_lem_1208 (dep : ι → ℕ) (C₀ : ℝ) : SchemesCurvesNs866 dep fun S C => ∀ t, S.GeneralPosition t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WittSubspaceNs1048.ConvexMeasureNs106 dep, 1 / 2 ≤ ω β.1.1) →
    ConvexMeasureNs2062.convexMeasureDef_34 (S.submoduleDef_226 t (S.submoduleDef_106 ω γ)) (S.submoduleDef_14 t (S.submoduleDef_256 ω γ)) ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, submoduleDef_226⟩ := abs_le_lem_2124 dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, all⟩ := matrix_linear_eq_lem_60 dep C₀
  obtain ⟨C₃, h_lt_hyp_1176, count⟩ := MatrixLinearNs1746.card_le_lem_886 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) + C₂ + C₃, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂,
    fun S hε t h ω γ hω det_eq_lem_278 => ?_⟩
  have hτ : MatrixLinearNs1746.ConvexMeasureNs1494 fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, det_eq_lem_278.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) * 1 ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.convex_measure_le_lem_1602]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨det_eq_lem_278.choose⟩)
  rw [ConvexMeasureNs2062.convex_measure_le_lem_2826, ConvexMeasureNs2062.convex_measure_eq_lem_1834 (S.card_le_lem_1104 h ω γ), convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, MatrixLinearNs1746.finrank_eq_of_submodule_lem_20]
  have len := (abs_le.1 (submoduleDef_226 S (hε.trans (min_le_left _ _)) t h _ (S.matrix_linear_le_lem_1924 ω γ).1 (S.matrix_linear_le_lem_1924 ω γ).2)).2
  have coreArithmeticDef_646 := S.matrix_linear_le_lem_1812 ω γ
  have flat := (abs_le.1 (MatrixLinearNs1746.card_abs_le_lem_20 S (fun β => ω β.1.1) (γ - 1))).1
  have matrix_linear_mem_lem_64 := (abs_le.1 (all S (hε.trans (min_le_right _ _)) t h)).1
  have dim := mul_le_mul_of_nonneg_right (MatrixLinearNs1746.finrank_card_le_lem_32 S ω γ) (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 (S.abelianHeightsDef_4 t))
  have high := count S t h _ γ (γ - 1) hτ (by linarith)
  rw [convex_measure_eq_lem_1920] at dim
  linarith

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
