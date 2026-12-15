import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13
import Proofs.ConvexMeasure.HeightsMeasurableEq70Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 CoreArithmeticNs822)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

private theorem core_arithmetic_prop_lem_1916 {β : Type} [Fintype β] {V : β → convexMeasureDef_52} {w : β → ℝ} {I : Finset CombinatoricsGraphNs16}
    (h : CoreArithmeticNs822 V w I) : ConvexMeasureNs2086 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, abs_eq_zero_lem_432])⟩

private theorem combinatorics_graph_le_lem_824 {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.val_fld_6270 ≤ z α) (l : σ × K.C) : K.val_fld_6270 ≤ K.IsMatrixLinearLePred z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ cardDef_2 K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.IsSchemesCurvesNeZeroPred10.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)

theorem core_arithmetic_eq_lem_22966 : IsCoreArithmeticEqPred106 := by
  intro val_fld_5784 val_fld_6108 val_fld_5122 card_eq_lem_300 A n ι _ _ K dep τ h_eq_hyp_5802 h_step_hyp_22504
  obtain ⟨convex_measure_eq_lem_200, -, -, -, -, -, -, convex_measure_eq_lem_940, convex_measure_eq_lem_834, -⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := val_fld_5784 K dep τ h_eq_hyp_5802.num h_step_hyp_22504
  obtain ⟨h_step_hyp_31716, I₁, -, h_le_hyp_1582⟩ := convex_measure_eq_lem_940 (∅ : Finset CombinatoricsGraphNs16) (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep ∘ Sum.inl))
  obtain ⟨h_step_hyp_44274, I₂, hdisj, h_finrank_le_hyp_134⟩ := convex_measure_eq_lem_940 I₁ (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep ∘ Sum.inr))
  have h_eq_hyp_1408 := convex_measure_eq_lem_834 h_step_hyp_31716 (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep ∘ Sum.inl)) 0 0 h_step_hyp_44274 (fun _ _ => 0)
    (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep ∘ Sum.inr)) (fun _ => 0) I₁ I₂ h_finrank_le_hyp_134 hdisj (by intro b x y h; rfl) h_le_hyp_1582.1
    (core_arithmetic_prop_lem_1916 h_le_hyp_1582) (fun _ => le_rfl) (by simp [PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem])
  set Z : MatrixLinearNs1568 K dep × K.C → convexMeasureDef_52 := Sum.elim h_step_hyp_31716 h_step_hyp_44274 ∘ Equiv.sumProdDistrib _ _ _ with IsConvexMeasureExistsPred82
  have h_step_hyp_41566 : ConvexMeasureNs2086 Z (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep)) 0 := by
    have := convex_measure_eq_lem_200 _ _ _ h_eq_hyp_1408 (Equiv.sumProdDistrib (CoreArithmeticStruct12 K dep) (MatrixLinearNs1586 dep) K.C).toEmbedding
    convert this using 1
    · funext l ω
      rcases l with ⟨x | x, c⟩ <;> simp [IsConvexMeasureExistsPred82]
    · funext l
      rcases l with ⟨x | x, c⟩ <;> rfl
    · simp
  have h_step_hyp_58742 : ConvexMeasureNs2086 (Z ∘ Prod.map Sum.inl id) (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep ∘ Sum.inl)) 0 :=
    convex_measure_eq_lem_200 _ _ _ h_step_hyp_41566 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have h_step_hyp_2582 : ConvexMeasureNs2086 (Z ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id) (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep ∘ ArtinGaloisStruct12 K dep τ)) 0 :=
    convex_measure_eq_lem_200 _ _ _ h_step_hyp_41566 ⟨Prod.map (ArtinGaloisStruct12 K dep τ) id, witt_subspace_eq_of_mvpoly_poly_lem_350.inj_eq_lem_582.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := val_fld_6108 K h_eq_hyp_5802 (Z ∘ Prod.map Sum.inl id) (matrix_linear_le_lem_4 K dep ∘ Sum.inl) (IsAbsLePred194 K dep τ)
    h_step_hyp_58742 (fun x => (witt_subspace_eq_of_mvpoly_poly_lem_350.size (.inl x)).1) witt_subspace_eq_of_mvpoly_poly_lem_350.card.2.1 witt_subspace_eq_of_mvpoly_poly_lem_350.sum.1
  obtain ⟨yp, h_tendsto_hyp_20, hyp, -⟩ := val_fld_6108 K h_eq_hyp_5802 Z (matrix_linear_le_lem_4 K dep) (absAbsDef_14 K dep τ) h_step_hyp_41566
    (fun x => (witt_subspace_eq_of_mvpoly_poly_lem_350.size x).1) witt_subspace_eq_of_mvpoly_poly_lem_350.card.1 witt_subspace_eq_of_mvpoly_poly_lem_350.sum.2.1
  have h_step_hyp_24456 : ∀ α : MatrixLinearNs1586 dep, K.PolynomialRingsNs10 (WittSubspaceNs18.int α) ((matrix_linear_le_lem_4 K dep ∘ ArtinGaloisStruct12 K dep τ) α) := fun α => by
    rw [← witt_subspace_eq_of_mvpoly_poly_lem_350.kind.2 α]
    exact (witt_subspace_eq_of_mvpoly_poly_lem_350.size _).1
  choose Θ hΘ using fun ω => val_fld_6108 K h_eq_hyp_5802 (Z ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id) (matrix_linear_le_lem_4 K dep ∘ ArtinGaloisStruct12 K dep τ)
    (mvpolyPolyDef_720 K dep τ ω) h_step_hyp_2582 h_step_hyp_24456 witt_subspace_eq_of_mvpoly_poly_lem_350.card.2.2 (witt_subspace_eq_of_mvpoly_poly_lem_350.sum.2.2 ω)
  have ha0 : ∀ x : MatrixLinearNs1568 K dep × Fin n, x.1 ∉ Set.range Sum.inl → absDef_20 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have h_step_hyp_39296 : K.CoreArithmeticNs3162 Z (K.polynomial_rings_eq_lem_4394 _) (absDef_20 K dep τ) y₀ (K.coreArithmeticDef_1504 60) 100 1 :=
    val_fld_5122 K h_eq_hyp_5802.num Sum.inl Z _ _ _ _ _ _ h_step_hyp_41566.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (MatrixLinearNs1568 K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ witt_subspace_eq_of_mvpoly_poly_lem_350.card.1
  obtain ⟨U, h, hU⟩ := card_eq_lem_300 K h_eq_hyp_5802.num Z (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep)) (K.polynomial_rings_eq_lem_4394 _) (absDef_20 K dep τ) y₀ h_step_hyp_41566
    (combinatorics_graph_le_lem_824 h_eq_hyp_5802.num fun x => (witt_subspace_eq_of_mvpoly_poly_lem_350.size x).2) hcard h_step_hyp_39296
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    lin_indep_submodule_disjoint_exists_lem := hdisj
    prop_fld_648 := fun x c => h_le_hyp_1582.1 (x, c)
    prop_fld_2392 := fun x c => h_finrank_le_hyp_134.1 (x, c)
    val_fld_160 := h_step_hyp_41566
    val_fld_3420 := h_step_hyp_2582
    val_fld_2600 := hy₀
    val_fld_4074 := h_step_hyp_39296
    detDef_6 := ⟨h_tendsto_hyp_20, hyp⟩
    prop_fld := fun ω => (hΘ ω).2.1
    prop_fld_1918 := fun ω => val_fld_5122 K h_eq_hyp_5802.num (ArtinGaloisStruct12 K dep τ) Z _ _ _ _ _ _ h_step_hyp_41566.1 witt_subspace_eq_of_mvpoly_poly_lem_350.inj_eq_lem_582
      witt_subspace_eq_of_mvpoly_poly_lem_350.kind.2 (witt_subspace_eq_of_mvpoly_poly_lem_350.prop_fld_1930 ω).1 (witt_subspace_eq_of_mvpoly_poly_lem_350.prop_fld_1930 ω).2 (hΘ ω).2.1
    card_eq_lem_300 := hU }⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
