import Proofs.ConvexMeasure.ConstantFamilyAbs

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.ConstantFamily
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

theorem matrix_linear_eq_lem_13392 : IsConvexMeasureEqPred12 := by
  intro h_step_hyp_9728 h_step_hyp_35562 absDef_294
  intro ι _ _ dep C₀ S hε t h z T θ hT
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
  have len := (abs_le.1 (h_step_hyp_9728 dep C₀ S hε t h _ (S.matrix_linear_le_lem_196 z T θ).1 (S.matrix_linear_le_lem_196 z T θ).2)).2
  have coreArithmeticDef_646 := S.card_le_lem_744 z T θ
  have flat := (abs_le.1 (MatrixLinearNs1746.card_abs_le_lem_20 S (fun β => polynomial_rings_prop_of_mvpoly_poly_lem_412 (InjSurjStruct dep T) β)
    (θ + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ))).2
  have cut := (MatrixLinearNs1746.matrix_linear_le_lem_1098 S _ (c := θ + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ) (N₁ := S.P.N)
    (by linarith) (by linarith)).trans (h_step_hyp_35562 dep S _ θ' hτ)
  have low := MatrixLinearNs1746.abs_le_lem_1570 h hτ θ'
  have high := absDef_294 dep C₀ S t h _ θ θ' hτ (by linarith)
  have split : absDef_34 (absDef dep) C₀ * S.P.ε * S.X.convexMeasureDef_642 S.P = coreArithmeticDef_1108 (absDef dep) C₀ * S.P.ε * S.X.convexMeasureDef_642 S.P +
      20 * (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) * S.P.ε * S.X.convexMeasureDef_642 S.P + coreArithmeticDef_188 (absDef dep) * S.P.ε * S.X.convexMeasureDef_642 S.P +
      absDef_452 (absDef dep) C₀ * S.P.ε * S.X.convexMeasureDef_642 S.P + 2 * (2 * |C₀| * S.P.ε * S.X.convexMeasureDef_642 S.P) := by
    simp only [absDef_34, absDef]; ring
  show _ ≤ absDef_34 (absDef dep) C₀ * S.P.ε * S.X.convexMeasureDef_642 S.P
  rw [split]
  linarith

theorem matrix_linear_eq_lem_4752 : IsConvexMeasureEqPred34 := by
  intro h_step_hyp_9728 h_step_hyp_20552 absDef_294
  intro ι _ _ dep C₀ S hε t h ω γ hω det_eq_lem_278
  have hτ : MatrixLinearNs1746.ConvexMeasureNs1494 fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, det_eq_lem_278.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) * 1 ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.convex_measure_le_lem_1602]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨det_eq_lem_278.choose⟩)
  show _ ≤ coreArithmeticDef_554 (absDef dep) C₀ * S.P.ε * S.X.convexMeasureDef_642 S.P
  rw [ConvexMeasureNs2062.convex_measure_le_lem_2826, ConvexMeasureNs2062.convex_measure_eq_lem_1834 (S.card_le_lem_1104 h ω γ), convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, MatrixLinearNs1746.finrank_eq_of_submodule_lem_20]
  have len := (abs_le.1 (h_step_hyp_9728 dep C₀ S hε t h _ (S.matrix_linear_le_lem_1924 ω γ).1 (S.matrix_linear_le_lem_1924 ω γ).2)).2
  have coreArithmeticDef_646 := S.matrix_linear_le_lem_1812 ω γ
  have flat := (abs_le.1 (MatrixLinearNs1746.card_abs_le_lem_20 S (fun β => ω β.1.1) (γ - 1))).1
  have matrix_linear_mem_lem_64 := (abs_le.1 (h_step_hyp_20552 dep C₀ S hε t h)).1
  have dim := mul_le_mul_of_nonneg_right (MatrixLinearNs1746.finrank_card_le_lem_32 S ω γ) (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 (S.abelianHeightsDef_4 t))
  have high := absDef_294 dep C₀ S t h _ γ (γ - 1) hτ (by linarith)
  rw [convex_measure_eq_lem_1920] at dim
  have split : coreArithmeticDef_554 (absDef dep) C₀ * S.P.ε * S.X.convexMeasureDef_642 S.P = coreArithmeticDef_1108 (absDef dep) C₀ * S.P.ε * S.X.convexMeasureDef_642 S.P +
      20 * (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) * S.P.ε * S.X.convexMeasureDef_642 S.P + absDef_302 (absDef dep) C₀ * S.P.ε * S.X.convexMeasureDef_642 S.P +
      absDef_452 (absDef dep) C₀ * S.P.ε * S.X.convexMeasureDef_642 S.P := by
    simp only [coreArithmeticDef_554, absDef]; ring
  rw [split]
  linarith

section h_step_hyp_11300
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem finrank_card_eq_lem_40 (S : ConvexMeasureNs860 dep) :
    Module.finrank (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N) = Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
theorem submodule_card_le_lem (S : ConvexMeasureNs860 dep) : 0 < Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [WittSubspaceNs1048.matrixLinearDef_1512] using S.convex_measure_le_lem_744⟩⟩
theorem card_le_of_submodule_lem_4 (S : ConvexMeasureNs860 dep) (b b' : Submodule (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N)) :
    0 ≤ finrankSubmoduleDef_6 b b' ∧ finrankSubmoduleDef_6 b b' ≤ Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (CoreArithmeticNs2718 S.p) b' : ℝ) ≤ Module.finrank (CoreArithmeticNs2718 S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (CoreArithmeticNs2718 S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq (finrank_card_eq_lem_40 S))
  rw [finrankSubmoduleDef_6]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (CoreArithmeticNs2718 S.p) b')]
theorem finrank_abs_le_of_submodule_card_lem (S : ConvexMeasureNs860 dep) (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ)
    (b b' : Submodule (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N)) {e : ℝ}
    (total : |Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) * matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.X.convexMeasureDef_642 S.P| ≤ e) :
    |finrankSubmoduleDef_6 b b' * matrixLinearDef_900 (S.abelianHeightsDef_4 t) -
      S.X.convexMeasureDef_642 S.P * (finrankSubmoduleDef_6 b b' / Module.finrank (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) := Nat.cast_pos.2 (submodule_card_le_lem S)
  obtain ⟨low, high⟩ := card_le_of_submodule_lem_4 S b b'
  have factor : finrankSubmoduleDef_6 b b' * matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.X.convexMeasureDef_642 S.P * (finrankSubmoduleDef_6 b b' / Fintype.card (MatrixLinearNs1568 S.p dep S.P.N)) =
      finrankSubmoduleDef_6 b b' / Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) *
        (Fintype.card (MatrixLinearNs1568 S.p dep S.P.N) * matrixLinearDef_900 (S.abelianHeightsDef_4 t) - S.X.convexMeasureDef_642 S.P) := by
    field_simp
  rw [finrank_card_eq_lem_40 S, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
theorem matrix_linear_le_lem_984 (S : ConvexMeasureNs860 dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.convexMeasureDef_642 S.P ≤ C' * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  gcongr
  exacts [S.convex_measure_lt_lem_122.le, S.ok.ε_pos.le]

theorem matrix_linear_le_of_submodule_lem_92 (h_step_hyp_50538 : ConvexMeasureStruct50) (h_step_hyp_37562 : ConvexMeasureStruct104) (dep : ι → ℕ) (C₀ : ℝ) (S : ConvexMeasureNs860 dep) (hS : S.P.ε ≤ 1)
    (t : WittSubspaceNs1048.ConvexMeasureNs106 dep → ℕ) (ht : S.GeneralPosition t C₀) (Z : S.Ω.Sub Unit)
    (b : Submodule (CoreArithmeticNs2718 S.p) (WittSubspaceNs1048.SubmoduleStruct50 S.p dep (CoreArithmeticNs2718 S.p) S.P.N)) (pair : S.Pair Z b) :
    (S.X.CoreArithmeticNs16 S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧
      ConvexMeasureNs2062.convexMeasureDef_34 (S.submoduleDef_226 t Z) (S.submoduleDef_14 t b) ≤ max (absDef_34 (absDef dep) C₀) (coreArithmeticDef_554 (absDef dep) C₀) * S.P.ε * S.X.convexMeasureDef_642 S.P := by
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.matrix_linear_le_lem_196 z T θ, (h_step_hyp_50538 dep C₀ S hS t ht z T θ hT).trans (matrix_linear_le_lem_984 S (le_max_left _ _))⟩
  · exact ⟨S.matrix_linear_le_lem_1924 ω γ, (h_step_hyp_37562 dep C₀ S hS t ht ω γ h₁ h₂).trans (matrix_linear_le_lem_984 S (le_max_right _ _))⟩
end h_step_hyp_11300

theorem matrix_linear_eq_lem_3888 : IsConvexMeasureEqPred114 := by
  intro h_step_hyp_29886 h_step_hyp_50538 h_step_hyp_37562 h_step_hyp_9728 h_step_hyp_20552
  intro ι _ _ dep S hS α Z b x y hx hy
  have hD : coreArithmeticDef_2894 (absDef dep) = 6 * max (max (max (absDef_34 (absDef dep) (coeff_eq_lem_2 (absDef dep))) (coreArithmeticDef_554 (absDef dep) (coeff_eq_lem_2 (absDef dep))))
      (coreArithmeticDef_1108 (absDef dep) (coeff_eq_lem_2 (absDef dep)))) (absDef_302 (absDef dep) (coeff_eq_lem_2 (absDef dep))) := rfl
  show _ ≤ coreArithmeticDef_2894 (absDef dep) * (absDef_456 x + absDef_456 y) * S.P.ε * S.X.convexMeasureDef_642 S.P
  rw [hD]
  set C := max (max (max (absDef_34 (absDef dep) (coeff_eq_lem_2 (absDef dep))) (coreArithmeticDef_554 (absDef dep) (coeff_eq_lem_2 (absDef dep))))
      (coreArithmeticDef_1108 (absDef dep) (coeff_eq_lem_2 (absDef dep)))) (absDef_302 (absDef dep) (coeff_eq_lem_2 (absDef dep))) with hC
  obtain ⟨t, ht⟩ := h_step_hyp_29886 dep S hS
  have IsCardAbsSumLePred2 : ∀ a, S.Pair (Z a) (b a) → (S.X.CoreArithmeticNs16 S.P ≤ Z a ∧ Z a ≤ S.X.M S.P) ∧
      ConvexMeasureNs2062.convexMeasureDef_34 (S.submoduleDef_226 t (Z a)) (S.submoduleDef_14 t (b a)) ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P := fun a pa =>
    have hp := matrix_linear_le_of_submodule_lem_92 h_step_hyp_50538 h_step_hyp_37562 dep _ S hS t ht _ _ pa
    ⟨hp.1, hp.2.trans (matrix_linear_le_lem_984 S (le_max_of_le_left (le_max_of_le_left le_rfl)))⟩
  have core_arithmetic_le_lem_5164 : ∀ Z', S.X.CoreArithmeticNs16 S.P ≤ Z' → Z' ≤ S.X.M S.P →
      |matrixLinearDef_900 (S.submoduleDef_226 t Z') - (matrixLinearDef_900 Z' - matrixLinearDef_900 (S.X.CoreArithmeticNs16 S.P))| ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P := fun Z' h₁ h₂ =>
    (h_step_hyp_9728 dep _ S hS t ht Z' h₁ h₂).trans (matrix_linear_le_lem_984 S (le_max_of_le_left (le_max_right _ _)))
  have mass := (h_step_hyp_20552 dep _ S hS t ht).trans (matrix_linear_le_lem_984 S (le_max_right _ _) : _ ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P)
  have IsCombinatoricsGraphIffPred16 := abs_le_lem_294 (f := S.submoduleDef_226 t) (b := fun a => S.submoduleDef_14 t (b a)) (fun Z _ => S.convex_measure_eq_lem_7276 t Z) core_arithmetic_le_lem_5164
    (hx.mono fun a => IsCardAbsSumLePred2 a) (hy.mono fun a => IsCardAbsSumLePred2 a)
  have lin_indep_submodule_eq_of_finrank_lem_6 := finrank_abs_le_of_submodule_card_lem S t (x.eval b) (y.eval b) mass
  have err : 0 ≤ C * S.P.ε * S.X.convexMeasureDef_642 S.P := (abs_nonneg _).trans lin_indep_submodule_eq_of_finrank_lem_6
  have size : (1 : ℝ) ≤ absDef_456 x + absDef_456 y := by exact_mod_cast (abs_exists_lem_324 x).trans (Nat.le_add_right ..)
  rw [S.matrix_linear_eq_of_submodule_lem_34] at IsCombinatoricsGraphIffPred16
  calc _ ≤ _ := abs_sub_le _ (finrankSubmoduleDef_6 (x.eval b) (y.eval b) * matrixLinearDef_900 (S.abelianHeightsDef_4 t)) _
    _ ≤ 5 * (absDef_456 x + absDef_456 y) * (C * S.P.ε * S.X.convexMeasureDef_642 S.P) + (absDef_456 x + absDef_456 y) * (C * S.P.ε * S.X.convexMeasureDef_642 S.P) :=
      add_le_add IsCombinatoricsGraphIffPred16 (lin_indep_submodule_eq_of_finrank_lem_6.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring

end Arithmetic2.E.ConstantFamily
