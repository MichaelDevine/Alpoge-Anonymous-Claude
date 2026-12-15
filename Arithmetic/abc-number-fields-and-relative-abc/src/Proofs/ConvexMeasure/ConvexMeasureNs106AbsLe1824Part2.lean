import Proofs.ConvexMeasure.EConvexMeasureStruct124Part2

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic2.E.ConvexMeasureNs106
open PlacedTensorLiouville PlacedTensorLiouville.Heights

theorem abs_le_lem_1824 (A B : towerBound → Prop) : card_abs_prod_le_lem (fun ω => A ω ∨ B ω) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B := by
  show CoreArithmeticInjNs2.real {ω | A ω ∨ B ω} ≤ CoreArithmeticInjNs2.real {ω | A ω} + CoreArithmeticInjNs2.real {ω | B ω}
  exact (measureReal_mono (fun ω h => h : {ω | A ω ∨ B ω} ⊆ {ω | A ω} ∪ {ω | B ω})).trans
    (measureReal_union_le _ _)

theorem convex_measure_eq_lem_1842 : ZmodStruct38 := by
  intro σ _ _ q _ Z Z' E p π h IsConvexMeasureExistsPred82
  refine ⟨h.1, ?_⟩
  refine (ConvexMeasureIndexNs.convex_measure_iff_lem_124 (B := fun ω => (∃ α, E α ω ≠ (Z α ω : ZMod q)) ∨ ∃ α,
      Z α ω ≠ Z' α ω)
    fun ω hω => ?_).trans ((abs_le_lem_1824 _ _).trans (add_le_add h.2 IsConvexMeasureExistsPred82))
  obtain ⟨α, hα⟩ := hω
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, by rw [hz]; exact hα⟩
  · exact Or.inr ⟨α, hz⟩

theorem zmod_exists_lem_36 : ZmodStruct4 := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.mvpoly_poly_eq_lem_28 (MatrixLinearNs370.Loc.coreArithmeticDef_34 hl)).comp
      (fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q))
  exact ⟨h.1.convex_measure_eq_lem_1760 g, (MatrixLinearNs370.convex_measure_eq_lem_3330 g hA).le.trans h.2⟩

theorem zmod_eq_lem_1172 : SurjZmodStruct2 := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs IsConvexMeasureExistsPred82
  refine ⟨h.1.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 Φ hs), ?_⟩
  refine (ConvexMeasureIndexNs.convex_measure_iff_lem_124 fun ω hω => ?_).trans h.2
  by_contra hcon
  have e : (fun α => E α ω) = fun α => (Z α ω : ZMod q) :=
    funext fun α => by_contra fun coeff_ne_zero_of_val_lem => hcon ⟨α, coeff_ne_zero_of_val_lem⟩
  obtain ⟨β, hβ⟩ := hω
  exact hβ (congrFun ((congrArg Φ e).trans (IsConvexMeasureExistsPred82 ω)) β)

theorem zmod_eq_lem_320 : ZmodStruct2 := by
  intro σ _ _ q _ Z E p α γ β χ h coeff_ne_zero_of_val_lem hu
  have IsConvexMeasureExistsPred82 : ∀ ω, ConvexMeasureIndexNs.polyDef_76 α γ (β : ZMod q) (χ : ZMod q) (fun δ => (Z δ ω : ZMod q)) =
      fun δ => (convexMeasureDef_476 Z α γ β χ δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [ConvexMeasureIndexNs.polyDef_76, convexMeasureDef_476]
    · simp [ConvexMeasureIndexNs.polyDef_76, convexMeasureDef_476, Function.update_apply, hδ]
  have H := zmod_eq_lem_1172 q Z E p (convexMeasureDef_476 Z α γ β χ) _ h (ConvexMeasureIndexNs.surj_prop_lem_42 coeff_ne_zero_of_val_lem hu _) IsConvexMeasureExistsPred82
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => ConvexMeasureIndexNs.polyDef_76 α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ
      simp [ConvexMeasureIndexNs.polyDef_76]
    · simp [ConvexMeasureIndexNs.polyDef_76, Function.update_apply, hδ]
  rw [hE]
  exact H

theorem convex_measure_eq_lem_5458 : ZmodStruct14 := by
  intro σ _ _ q _ Z E' p α γ β χ coeff_ne_zero_of_val_lem hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have h_step_hyp_6704 : IsUnit b' := isUnit_iff_exists_inv.2 ⟨(β : ZMod q), by rw [mul_comm]; exact hb'⟩
  have IsConvexMeasureExistsPred82 : ∀ ω, ConvexMeasureIndexNs.polyDef_76 α γ b' (-(b' * (χ : ZMod q)))
      (fun δ => (convexMeasureDef_476 Z α γ β χ δ ω : ZMod q)) =
      fun δ => (Z δ ω : ZMod q) := by
    intro ω
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [ConvexMeasureIndexNs.polyDef_76, convexMeasureDef_476, Function.update_apply, coeff_ne_zero_of_val_lem.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [ConvexMeasureIndexNs.polyDef_76, convexMeasureDef_476, Function.update_apply, hδ]
  refine ⟨fun δ ω => ConvexMeasureIndexNs.polyDef_76 α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    zmod_eq_lem_1172 q (convexMeasureDef_476 Z α γ β χ) E' p Z _ h (ConvexMeasureIndexNs.surj_prop_lem_42 coeff_ne_zero_of_val_lem h_step_hyp_6704 _) IsConvexMeasureExistsPred82, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [ConvexMeasureIndexNs.polyDef_76, Function.update_apply, coeff_ne_zero_of_val_lem.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [ConvexMeasureIndexNs.polyDef_76, Function.update_apply, hδ]

theorem zmod_eq_lem_608 : ZmodStruct36 := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact zmod_eq_lem_1172 q Z E p (Z ∘ e) Φ h hs fun ω => rfl

end Arithmetic2.E.ConvexMeasureNs106
