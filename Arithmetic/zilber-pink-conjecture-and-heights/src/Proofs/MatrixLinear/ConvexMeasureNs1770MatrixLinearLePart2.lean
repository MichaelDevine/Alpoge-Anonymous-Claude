module

public import Proofs.ConvexMeasure.ConvexMeasureNs1770ConvexMeasureEqPart2
import Proofs.MatrixLinear.MatrixLinearNs1746MatrixDetNePart2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}


namespace ConvexMeasureNs860
variable (S : ConvexMeasureNs860 dep)
theorem matrix_linear_le_lem_196 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.X.CoreArithmeticNs16 S.P ≤ S.submoduleCardDef z T θ ∧ S.submoduleCardDef z T θ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.convex_measure_le_lem_1320⟩
theorem matrix_linear_le_lem_1924 (ω : ι → ℝ≥0) (γ : ℝ) : S.X.CoreArithmeticNs16 S.P ≤ S.submoduleDef_106 ω γ ∧ S.submoduleDef_106 ω γ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.convex_measure_le_lem_1320⟩
theorem matrix_linear_le_lem_182 {t C₀} (h : S.GeneralPosition t C₀) (φ : WittSubspaceNs1048.CoreArithmeticNs16 (CoreArithmeticNs2718 S.p) dep)
    {Z : S.Ω.Sub Unit} (IsConvexMeasureExistsPred82 : S.X.CoreArithmeticNs16 S.P ≤ Z)
    (hφ : (S.abelianHeightsDef_4 t).matrixLinearDef_58 (S.h.ϱ φ) ≤ S.m.lift Z) :
    (S.abelianHeightsDef_4 t).suppSumDef (S.h.bas.equivFun (S.h.π S.P.N φ)) ≤ S.submoduleDef_226 t Z := by
  have hk : φ - ∑ a, S.h.bas.equivFun (S.h.π S.P.N φ) a • MvPolynomial.monomial a.1 1 ∈
      LinearMap.ker (S.h.π S.P.N) := by
    simp only [LinearMap.mem_ker, map_sub, map_sum, map_smul, ← S.h.linear_recurrence_eq_lem_400,
      S.h.bas.sum_equivFun, sub_self]
  rw [S.h.dist.ker _ S.convex_measure_le_lem_1372] at hk
  exact MatrixLinearNs1746.convex_measure_le_of_mvpoly_poly_lem ((Submodule.sub_mem_iff_right _
    (show φ ∈ MatrixLinearNs1746.matrix_linear_mem_lem_2820 S t (S.m.lift Z) from hφ)).1
    ((show (S.abelianHeightsDef_4 t).matrixLinearDef_58 (S.h.ϱ _) ≤ _ from MatrixLinearNs1746.convex_measure_le_lem_120 h hk).trans
      (S.m.mono IsConvexMeasureExistsPred82)))
private theorem matrix_linear_le_of_submodule_lem_40 {t C₀} (h : S.GeneralPosition t C₀)
    {U : Submodule (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.CoreArithmeticNs16 (CoreArithmeticNs2718 S.p) dep)}
    {Z : S.Ω.Sub Unit} (IsConvexMeasureExistsPred82 : S.X.CoreArithmeticNs16 S.P ≤ Z) (hU : U ≤ MatrixLinearNs1746.matrix_linear_mem_lem_2820 S t (S.m.lift Z)) :
    S.submoduleDef_14 t (U.map (S.h.π S.P.N)) ≤ S.submoduleDef_226 t Z :=
  matrix_linear_iff_of_submodule_lem_38.2 <| by rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩; exact S.matrix_linear_le_lem_182 h φ IsConvexMeasureExistsPred82 (hU hφ)
theorem card_le_lem_954 {t C₀} (h : S.GeneralPosition t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.submoduleDef_14 t (S.submoduleDef_160 z T (θ - 3 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ)) ≤
      S.submoduleDef_226 t (S.submoduleCardDef z T θ) := by
  rw [ConvexMeasureNs860.submoduleDef_160, ← S.h.dist.prop_fld_2186 _ S.convex_measure_le_lem_1372]
  exact S.matrix_linear_le_of_submodule_lem_40 h (S.matrix_linear_le_lem_196 z T θ).1 (MatrixLinearNs1746.card_le_lem_562 h z T θ)
theorem card_le_lem_1104 {t C₀} (h : S.GeneralPosition t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    S.submoduleDef_14 t (S.submoduleDef_256 ω γ) ≤ S.submoduleDef_226 t (S.submoduleDef_106 ω γ) := by
  rw [ConvexMeasureNs860.submoduleDef_256, ← S.h.dist.log_eventually_lem_8 _ S.convex_measure_le_lem_1372 (fun l => ω l) fun l => (ω l).coe_nonneg]
  exact S.matrix_linear_le_of_submodule_lem_40 h (S.matrix_linear_le_lem_1924 ω γ).1 (MatrixLinearNs1746.convex_measure_le_lem_1760 h ω γ)
theorem card_le_lem_744 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    matrixLinearDef_900 (S.submoduleCardDef z T θ) - matrixLinearDef_900 (S.X.CoreArithmeticNs16 S.P) ≤ (convexMeasureDef_662 (artinGaloisDef_1574 dep) S.κ).real
      (S.P.absDef_52 (MatrixLinearNs2330 (fun β => polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T) β)
        (θ + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ) S.P.N)) :=
  MatrixLinearNs1746.card_le_lem_606 S.X S.P (by linarith [S.convex_measure_le_lem_1602]) (fun β => z β.1.1) (InjSurjStruct dep T) θ
theorem matrix_linear_le_lem_1812 (ω : ι → ℝ≥0) (γ : ℝ) : matrixLinearDef_900 (S.submoduleDef_106 ω γ) - matrixLinearDef_900 (S.X.CoreArithmeticNs16 S.P) ≤
    S.X.convexMeasureDef_642 S.P - (convexMeasureDef_662 (artinGaloisDef_1574 dep) S.κ).real (S.P.absDef_52 (MatrixLinearNs2330 (fun β => ω β.1.1) (γ - 1) S.P.N)) :=
  MatrixLinearNs1746.convex_measure_le_lem_3696 S.X S.P (fun β => ω β.1.1) γ
end ConvexMeasureNs860
theorem matrix_linear_le_lem_216 (dep : ι → ℕ) (C₀ : ℝ) : SchemesCurvesNs866 dep fun S C => ∀ t, S.GeneralPosition t C₀ → ∀ z T θ,
    (InjSurjStruct dep T).Nonempty →
    ConvexMeasureNs2062.convexMeasureDef_34 (S.submoduleDef_226 t (S.submoduleCardDef z T θ)) (S.submoduleDef_14 t (S.submoduleDef_160 z T θ)) ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, hc⟩ := abs_le_lem_2124 dep C₀
  obtain ⟨C₂, hC₂, card_le_lem_910⟩ := MatrixLinearNs1746.card_le_lem_1018 dep
  obtain ⟨C₃, h_lt_hyp_1176, count⟩ := MatrixLinearNs1746.card_le_lem_886 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) + C₂ + C₃ + 4 * |C₀|, ε₁, by positivity,
    hε₁, fun S hS t ht z T θ hT => ?_⟩
  have h0 := Nat.cast_nonneg (α := ℝ) (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep))
  have hb := le_mul_of_one_le_right h0 (show 1 ≤ S.P.Δ by linarith [S.convex_measure_le_lem_1602])
  have wt := MatrixLinearNs1746.matrix_linear_eq_lem_6252 hT
  obtain ⟨θ', h_step_hyp_27092⟩ : ∃ θ', θ' = θ - 3 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ := ⟨_, rfl⟩
  have low := S.card_le_lem_954 ht z T θ
  rw [← h_step_hyp_27092] at low
  have e1 := convex_measure_eq_lem_1834 low
  have e2 := (ConvexMeasureNs2062.convex_measure_le_lem_2826 _ _).trans (convex_measure_eq_lem_1834 (MatrixLinearNs1746.matrix_linear_le_of_submodule_lem_24 S t
    (MatrixLinearNs1746.mvpoly_poly_finrank_le_lem_18 S z T (show θ' ≤ θ by linarith))))
  rw [MatrixLinearNs1746.finrank_eq_of_submodule_lem_20, MatrixLinearNs1746.finrank_eq_lem_126] at e1
  rw [MatrixLinearNs1746.finrank_eq_of_submodule_lem_20, MatrixLinearNs1746.finrank_eq_of_submodule_lem_20, MatrixLinearNs1746.finrank_eq_lem_126,
    MatrixLinearNs1746.finrank_eq_lem_126] at e2
  have m : MatrixLinearNs1746.IsMatrixDetNeZeroPred8 S (fun β => polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T) β)
      (θ + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ) S.P.N ≤ _ :=
    (MatrixLinearNs1746.matrix_linear_le_lem_1098 S _ (by linarith) (by linarith)).trans (card_le_lem_910 S _ θ' wt)
  linarith [ConvexMeasureNs2062.convex_measure_eq_zero_lem_780 (S.submoduleDef_226 t (S.submoduleCardDef z T θ)) (S.submoduleDef_14 t (S.submoduleDef_160 z T θ'))
      (S.submoduleDef_14 t (S.submoduleDef_160 z T θ)),
    abs_le.1 (hc S hS t ht _ (S.matrix_linear_le_lem_196 z T θ).1 (S.matrix_linear_le_lem_196 z T θ).2), S.card_le_lem_744 z T θ,
    abs_le.1 (MatrixLinearNs1746.card_abs_le_lem_20 S (fun β => polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T) β)
      (θ + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ)),
    MatrixLinearNs1746.abs_le_lem_1570 ht wt θ', count S t ht _ θ θ' wt (by linarith)]
theorem matrix_linear_exists_lem_1208 (dep : ι → ℕ) (C₀ : ℝ) : SchemesCurvesNs866 dep fun S C => ∀ t, S.GeneralPosition t C₀ →
    ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WittSubspaceNs1048.ConvexMeasureNs106 dep, 1 / 2 ≤ ω β.1.1) →
    ConvexMeasureNs2062.convexMeasureDef_34 (S.submoduleDef_226 t (S.submoduleDef_106 ω γ)) (S.submoduleDef_14 t (S.submoduleDef_256 ω γ)) ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, hc⟩ := abs_le_lem_2124 dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, tot⟩ := matrix_linear_eq_lem_60 dep C₀
  obtain ⟨C₃, h_lt_hyp_1176, count⟩ := MatrixLinearNs1746.card_le_lem_886 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) + C₂ + C₃, min ε₁ ε₂, by positivity,
    lt_min hε₁ hε₂, fun S hS t ht ω γ hω hβ => ?_⟩
  obtain ⟨β, hβ⟩ := hβ
  have h1 : (1 : ℝ) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) :=
    Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨β⟩)
  have hb := le_mul_of_one_le_right (zero_le_one.trans h1) (show 1 ≤ S.P.Δ by linarith [S.convex_measure_le_lem_1602])
  have wt : MatrixLinearNs1746.ConvexMeasureNs1494 fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (ω β.1.1 : ℝ) :=
    ⟨fun _ => ⟨(ω _).coe_nonneg, by exact_mod_cast hω _⟩, β, by exact_mod_cast hβ⟩
  rw [convex_measure_eq_lem_1834 (S.card_le_lem_1104 ht ω γ), MatrixLinearNs1746.finrank_eq_of_submodule_lem_20]
  linarith [abs_le.1 (hc S (hS.trans (min_le_left ..)) t ht _ (S.matrix_linear_le_lem_1924 ω γ).1
      (S.matrix_linear_le_lem_1924 ω γ).2), S.matrix_linear_le_lem_1812 ω γ,
    abs_le.1 (MatrixLinearNs1746.card_abs_le_lem_20 S (fun β => ω β.1.1) (γ - 1)),
    abs_le.1 (tot S (hS.trans (min_le_right ..)) t ht), count S t ht _ γ (γ - 1) wt (by linarith),
    mul_le_mul_of_nonneg_right (MatrixLinearNs1746.finrank_card_le_lem_32 S ω γ) (matrix_le_lem_220 (S.abelianHeightsDef_4 t))]

end PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
