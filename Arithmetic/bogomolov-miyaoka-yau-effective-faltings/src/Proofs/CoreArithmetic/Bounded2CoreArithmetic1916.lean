import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13
import Proofs.ConvexMeasure.HeightsMeasurableEq70

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 CoreArithmeticNs822)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

private theorem core_arithmetic_prop_lem_1916 {β : Type} [Fintype β] {V : β → convexMeasureDef_52} {w : β → ℝ} {I : Finset CombinatoricsGraphNs16}
    (h : CoreArithmeticNs822 V w I) : ConvexMeasureNs2086 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, abs_eq_zero_lem_432])⟩

private theorem core_arithmetic_prop_of_disjoint_lem_4 {α β : Type} [Fintype α] [Fintype β] {U : α → convexMeasureDef_52} {V : β → convexMeasureDef_52} {u : α → ℝ} {v : β → ℝ}
    {I I' : Finset CombinatoricsGraphNs16} (hU : ConvexMeasureNs2086 U u 0) (matrix_linear_eq_lem_1834 : ∀ a, DependsOn (U a) (I : Set CombinatoricsGraphNs16)) (hV : CoreArithmeticNs822 V v I')
    (lin_indep_submodule_disjoint_exists_lem : Disjoint I I') : ConvexMeasureNs2086 (Sum.elim U V) (Sum.elim u v) 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, convex_measure_eq_lem_834, -⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  simpa using convex_measure_eq_lem_834 U u 0 0 V (fun _ _ => 0) v (fun _ => 0) I I' hV lin_indep_submodule_disjoint_exists_lem (fun _ _ _ _ => rfl) matrix_linear_eq_lem_1834 hU
    (fun _ => le_rfl) (by simp [PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem])

theorem core_arithmetic_eq_lem_22966 : IsCoreArithmeticEqPred106 := by
  intro val_fld_5784 val_fld_6108 val_fld_5122 card_eq_lem_300 A n ι _ _ K dep τ h_eq_hyp_5802 h_step_hyp_22504
  obtain ⟨convex_measure_eq_lem_200, -, -, -, -, -, -, convex_measure_eq_lem_940, -⟩ := Arithmetic2.E.core_arithmetic_eq_lem_19060
  have witt_subspace_eq_of_mvpoly_poly_lem_350 := val_fld_5784 K dep τ h_eq_hyp_5802.num h_step_hyp_22504
  obtain ⟨integralDef_36, I₀, -, h_le_hyp_5670⟩ := convex_measure_eq_lem_940 (∅ : Finset CombinatoricsGraphNs16) (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep τ))
  obtain ⟨h_step_hyp_31716, I₁, d₁, h_le_hyp_1582⟩ := convex_measure_eq_lem_940 I₀ fun x : CoreArithmeticStruct12 K dep => K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep τ) (.inl x, ∅)
  obtain ⟨h_step_hyp_44274, I₂, d₂, h_finrank_le_hyp_134⟩ := convex_measure_eq_lem_940 (I₀ ∪ I₁) fun x : MatrixLinearNs1586 dep => K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep τ) (.inr x, ∅)
  have left : ∀ {V : convexMeasureDef_52} {I : Finset CombinatoricsGraphNs16} (J : Finset CombinatoricsGraphNs16), DependsOn V (I : Set CombinatoricsGraphNs16) →
      DependsOn V ((I ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := fun _ h => h.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have right : ∀ {V : convexMeasureDef_52} (I : Finset CombinatoricsGraphNs16) {J : Finset CombinatoricsGraphNs16}, DependsOn V (J : Set CombinatoricsGraphNs16) →
      DependsOn V ((I ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := fun _ _ h => h.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have h_eq_hyp_1408 := core_arithmetic_prop_of_disjoint_lem_4 (core_arithmetic_prop_of_disjoint_lem_4 (core_arithmetic_prop_lem_1916 h_le_hyp_5670) h_le_hyp_5670.1 h_le_hyp_1582 d₁)
    (Sum.rec (fun l => left I₁ (h_le_hyp_5670.1 l)) fun x => right I₀ (h_le_hyp_1582.1 x)) h_finrank_le_hyp_134 d₂
  let e : MatrixLinearNs1568 K dep × K.C → (MatrixLinearNs1568 K dep × K.C ⊕ CoreArithmeticStruct12 K dep) ⊕ MatrixLinearNs1586 dep := fun l =>
    if l.2 = ∅ then Sum.map Sum.inr id l.1 else .inl (.inl l)
  have he : Function.Injective e := Function.LeftInverse.injective
    (g := Sum.elim (Sum.elim id fun x => (.inl x, ∅)) fun x => (.inr x, ∅)) (by
      rintro ⟨x | x, c⟩ <;> by_cases hc : c = ∅ <;> simp [e, hc])
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z, Z = Sum.elim (Sum.elim integralDef_36 h_step_hyp_31716) h_step_hyp_44274 ∘ e := ⟨_, rfl⟩
  have h_step_hyp_41566 : ConvexMeasureNs2086 Z (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep τ)) 0 := by
    convert convex_measure_eq_lem_200 _ _ _ h_eq_hyp_1408 ⟨e, he⟩ using 1
    funext ⟨x, c⟩
    rcases x with x | x <;> by_cases hc : c = ∅ <;> simp [e, hc]
  have IsZmodEqPred32 : ∀ x c, c ≠ ∅ → DependsOn (Z (x, c)) (I₀ : Set CombinatoricsGraphNs16) := fun x c hc => by simpa [IsConvexMeasureExistsPred82, e, hc] using h_le_hyp_5670.1 (x, c)
  have detDef_12 : ∀ x, DependsOn (Z (.inl x, ∅)) (I₁ : Set CombinatoricsGraphNs16) := fun x => by simpa [IsConvexMeasureExistsPred82, e] using h_le_hyp_1582.1 x
  have cont_eq_lem_108 : ∀ x, DependsOn (Z (.inr x, ∅)) (I₂ : Set CombinatoricsGraphNs16) := fun x => by simpa [IsConvexMeasureExistsPred82, e] using h_finrank_le_hyp_134.1 x
  have h_step_hyp_58742 : ConvexMeasureNs2086 (Z ∘ Prod.map Sum.inl id) (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep τ ∘ Sum.inl)) 0 :=
    convex_measure_eq_lem_200 _ _ _ h_step_hyp_41566 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have h_step_hyp_2582 : ConvexMeasureNs2086 (Z ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id) (K.IsMatrixLinearLePred (matrix_linear_le_lem_4 K dep τ ∘ ArtinGaloisStruct12 K dep τ)) 0 :=
    convex_measure_eq_lem_200 _ _ _ h_step_hyp_41566 ⟨Prod.map (ArtinGaloisStruct12 K dep τ) id, witt_subspace_eq_of_mvpoly_poly_lem_350.inj_eq_lem_582.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := val_fld_6108 K h_eq_hyp_5802 (Z ∘ Prod.map Sum.inl id) (matrix_linear_le_lem_4 K dep τ ∘ Sum.inl) (IsAbsLePred194 K dep τ)
    h_step_hyp_58742 (fun x => (witt_subspace_eq_of_mvpoly_poly_lem_350.size (.inl x)).1) witt_subspace_eq_of_mvpoly_poly_lem_350.card.2.1 witt_subspace_eq_of_mvpoly_poly_lem_350.sum.1
  obtain ⟨yp, h_tendsto_hyp_20, hyp, -⟩ := val_fld_6108 K h_eq_hyp_5802 Z (matrix_linear_le_lem_4 K dep τ) (absAbsDef_14 K dep τ) h_step_hyp_41566
    (fun x => (witt_subspace_eq_of_mvpoly_poly_lem_350.size x).1) witt_subspace_eq_of_mvpoly_poly_lem_350.card.1 witt_subspace_eq_of_mvpoly_poly_lem_350.sum.2.1
  have h_step_hyp_24456 : ∀ α : MatrixLinearNs1586 dep, K.PolynomialRingsNs10 (WittSubspaceNs18.int α) ((matrix_linear_le_lem_4 K dep τ ∘ ArtinGaloisStruct12 K dep τ) α) := fun α => by
    rw [← witt_subspace_eq_of_mvpoly_poly_lem_350.kind.2 α]
    exact (witt_subspace_eq_of_mvpoly_poly_lem_350.size _).1
  choose Θ hΘ using fun ω => val_fld_6108 K h_eq_hyp_5802 (Z ∘ Prod.map (ArtinGaloisStruct12 K dep τ) id) (matrix_linear_le_lem_4 K dep τ ∘ ArtinGaloisStruct12 K dep τ)
    (mvpolyPolyDef_720 K dep τ ω) h_step_hyp_2582 h_step_hyp_24456 witt_subspace_eq_of_mvpoly_poly_lem_350.card.2.2 (witt_subspace_eq_of_mvpoly_poly_lem_350.sum.2.2 ω)
  have ha0 : ∀ x : MatrixLinearNs1568 K dep × Fin n, x.1 ∉ Set.range Sum.inl → absDef_20 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have h_step_hyp_39296 : K.CoreArithmeticNs3162 Z (K.polynomial_rings_eq_lem_4394 _) (absDef_20 K dep τ) y₀ (K.coreArithmeticDef_1504 60) 100 1 :=
    val_fld_5122 K h_eq_hyp_5802.num Sum.inl Z _ _ _ _ _ _ h_step_hyp_41566.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  obtain ⟨U, h, polynomial_rings_prop_lem_2038, hU⟩ := card_eq_lem_300 K h_eq_hyp_5802.num Z (matrix_linear_le_lem_4 K dep τ) I₀ (I₁ ∪ I₂) (absDef_20 K dep τ) y₀ h_step_hyp_41566 witt_subspace_eq_of_mvpoly_poly_lem_350.card.1
    (Finset.disjoint_union_right.2 ⟨d₁, (Finset.disjoint_union_left.1 d₂).1⟩) IsZmodEqPred32
    (Sum.rec (fun x => left I₂ (detDef_12 x)) fun x => right I₁ (cont_eq_lem_108 x)) h_step_hyp_39296
  exact ⟨{
    I₀ := I₀
    I := I₀ ∪ I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    lin_indep_submodule_disjoint_exists_lem := d₂
    prop_fld_648 := fun x c => if hc : c = ∅ then hc ▸ right I₀ (detDef_12 x) else left I₁ (IsZmodEqPred32 _ c hc)
    prop_fld_2392 := cont_eq_lem_108
    side := ⟨Finset.subset_union_left, IsZmodEqPred32, polynomial_rings_prop_lem_2038⟩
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
