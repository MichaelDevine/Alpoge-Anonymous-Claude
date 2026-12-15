import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2
import Proofs.ConvexMeasure.HeightsMeasurableEq70Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

theorem core_arithmetic_prop_lem_1916 {β : Type} [Fintype β] {V : β → convexMeasureDef_52} {w : β → ℝ} {I : Finset CombinatoricsGraphNs16}
    (h : CoreArithmeticNs822 V w I) : ConvexMeasureNs2086 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, abs_eq_zero_lem_432])⟩

theorem core_arithmetic_eq_lem_22966 : IsCoreArithmeticEqPred106 := by
  intro core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_5506 A d n ι _ _ K dep τ h_eq_hyp_5802 h_step_hyp_22504
  obtain ⟨convex_measure_eq_lem_200, convex_measure_eq_lem_3756, -, -, -, -, -, convex_measure_eq_lem_940, convex_measure_eq_lem_834, -⟩ := core_arithmetic_prop_lem_3032.var
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := val_fld_5784 K dep τ h_eq_hyp_5802.num h_step_hyp_22504
  have IsMvpolyPolyCoeffEventuallyPred := val_fld_5506 K h_eq_hyp_5802.num (MatrixLinearNs1568 K dep)
  obtain ⟨h_step_hyp_31716, I₁, -, h_le_hyp_1582⟩ := convex_measure_eq_lem_940 (∅ : Finset CombinatoricsGraphNs16) (matrix_linear_le_lem_4 K dep ∘ Sum.inl)
  obtain ⟨h_step_hyp_44274, I₂, hdisj, h_finrank_le_hyp_134⟩ := convex_measure_eq_lem_940 I₁ (matrix_linear_le_lem_4 K dep ∘ Sum.inr)
  have h_eq_hyp_1408 := convex_measure_eq_lem_834 h_step_hyp_31716 (matrix_linear_le_lem_4 K dep ∘ Sum.inl) 0 0 h_step_hyp_44274 (fun _ _ => 0) (matrix_linear_le_lem_4 K dep ∘ Sum.inr)
    (fun _ => 0) I₁ I₂ h_finrank_le_hyp_134 hdisj (by intro b x y h; rfl) h_le_hyp_1582.1 (core_arithmetic_prop_lem_1916 h_le_hyp_1582)
    (fun _ => le_rfl) (by simp [card_abs_prod_le_lem])
  have h_step_hyp_41566 : ConvexMeasureNs2086 (Sum.elim h_step_hyp_31716 h_step_hyp_44274) (matrix_linear_le_lem_4 K dep) 0 := by
    convert h_eq_hyp_1408 using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have h_step_hyp_58742 : ConvexMeasureNs2086 (Sum.elim h_step_hyp_31716 h_step_hyp_44274 ∘ Sum.inl) (matrix_linear_le_lem_4 K dep ∘ Sum.inl) 0 :=
    convex_measure_eq_lem_200 _ _ _ h_step_hyp_41566 ⟨Sum.inl, Sum.inl_injective⟩
  have h_step_hyp_2582 : ConvexMeasureNs2086 (Sum.elim h_step_hyp_31716 h_step_hyp_44274 ∘ ArtinGaloisStruct12 K dep τ) (matrix_linear_le_lem_4 K dep ∘ ArtinGaloisStruct12 K dep τ) 0 :=
    convex_measure_eq_lem_200 _ _ _ h_step_hyp_41566 ⟨ArtinGaloisStruct12 K dep τ, witt_subspace_eq_of_mvpoly_poly_lem_350.inj_eq_lem_582⟩
  obtain ⟨y₀, -, hy₀, -⟩ := h_eq_hyp_5802.prime_mem_lem_22 (Sum.elim h_step_hyp_31716 h_step_hyp_44274 ∘ Sum.inl) (matrix_linear_le_lem_4 K dep ∘ Sum.inl) (IsAbsLePred194 K dep τ)
    (fun x => ⟨(witt_subspace_eq_of_mvpoly_poly_lem_350.size (.inl x)).1, convex_measure_eq_lem_3756 _ _ _ h_step_hyp_58742 x⟩) witt_subspace_eq_of_mvpoly_poly_lem_350.card.2.1 witt_subspace_eq_of_mvpoly_poly_lem_350.sum.1
  obtain ⟨yp, h_tendsto_hyp_20, hyp, -⟩ := h_eq_hyp_5802.prime_mem_lem_22 (Sum.elim h_step_hyp_31716 h_step_hyp_44274) (matrix_linear_le_lem_4 K dep) (absAbsDef_14 K dep τ)
    (fun x => ⟨(witt_subspace_eq_of_mvpoly_poly_lem_350.size x).1, convex_measure_eq_lem_3756 _ _ _ h_step_hyp_41566 x⟩) witt_subspace_eq_of_mvpoly_poly_lem_350.card.1 witt_subspace_eq_of_mvpoly_poly_lem_350.sum.2.1
  choose Θ hΘ using fun ω => h_eq_hyp_5802.prime_mem_lem_22 (Sum.elim h_step_hyp_31716 h_step_hyp_44274 ∘ ArtinGaloisStruct12 K dep τ) (matrix_linear_le_lem_4 K dep ∘ ArtinGaloisStruct12 K dep τ)
    (mvpolyPolyDef_720 K dep τ ω) (fun x => ⟨(witt_subspace_eq_of_mvpoly_poly_lem_350.size _).1, convex_measure_eq_lem_3756 _ _ _ h_step_hyp_2582 x⟩) witt_subspace_eq_of_mvpoly_poly_lem_350.card.2.2 (witt_subspace_eq_of_mvpoly_poly_lem_350.sum.2.2 ω)
  have ha0 : ∀ x : MatrixLinearNs1568 K dep × Fin n, x.1 ∉ Set.range Sum.inl → absDef_20 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim h_step_hyp_31716 h_step_hyp_44274
    y₀ := y₀
    yp := yp
    Θ := Θ
    lin_indep_submodule_disjoint_exists_lem := hdisj
    prop_fld_648 := fun x => h_le_hyp_1582.1 x
    prop_fld_2392 := fun x => h_finrank_le_hyp_134.1 x
    val_fld_160 := h_step_hyp_41566
    val_fld_3420 := h_step_hyp_2582
    val_fld_2600 := hy₀
    val_fld_4074 := IsMvpolyPolyCoeffEventuallyPred.ext Sum.inl _ _ _ _ _ _ _ Sum.inl_injective (fun _ _ => rfl) ha0 hy₀
    detDef_6 := ⟨h_tendsto_hyp_20, hyp⟩
    prop_fld := fun ω => (hΘ ω).2.1
    prop_fld_1918 := fun ω => IsMvpolyPolyCoeffEventuallyPred.ext (ArtinGaloisStruct12 K dep τ) _ _ _ _ _ _ _ witt_subspace_eq_of_mvpoly_poly_lem_350.inj_eq_lem_582 (witt_subspace_eq_of_mvpoly_poly_lem_350.prop_fld_1930 ω).1
      (witt_subspace_eq_of_mvpoly_poly_lem_350.prop_fld_1930 ω).2 (hΘ ω).2.1 }⟩

end Arithmetic2.E.CoreArithmeticNs3364
