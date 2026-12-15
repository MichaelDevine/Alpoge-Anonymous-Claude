import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart3

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 MatrixLinearNs2764 convexMeasureDef_90)

namespace CoreArithmeticNs2028

variable {R 𝒜 𝒜' σ σ' : Type} [CommRing R]

theorem combinatorics_graph_eq_lem_2310 {τ : Type} (Z : τ → convexMeasureDef_52) : MatrixLinearNs2764 Z Z 0 := by
  simp [MatrixLinearNs2764, MatrixLinearNs370.card_abs_prod_le_lem]

theorem core_arithmetic_eq_lem_9634 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    IsCoreArithmeticPropPred62 (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inl) w (absDef_190 w w' ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim v 0, rfl⟩⟩, fun α v => ?_⟩
  simp [sum_eq_lem_32, Fintype.sum_sum_type, absDef_190]

theorem core_arithmetic_eq_lem_16926 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    IsCoreArithmeticPropPred62 (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inr) w' (absDef_190 w w' ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim 0 v, rfl⟩⟩, fun α v => ?_⟩
  simp [sum_eq_lem_32, Fintype.sum_sum_type, absDef_190]

theorem core_arithmetic_prop_lem_3040 {A : ConvexMeasureReductionNs} (P : A.CoreArithmeticInjNs2) (w : σ → 𝒜 → A.CoreArithmeticNs16) (w' : σ' → 𝒜' → A.CoreArithmeticNs16)
    (hw : ConvexMeasureNs2250 P w) (hw' : ConvexMeasureNs2250 P w') : ConvexMeasureNs2250 P (absDef_190 w w') := by
  unfold ConvexMeasureNs2250 IsFrame at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (MatrixLinearNs370.AlgClosureLoc6 (P.1 : ℕ))
    (MatrixLinearNs370.AlgClosureLoc6 (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, absDef_190]

end CoreArithmeticNs2028

theorem core_arithmetic_eq_lem_19394 : IsCoreArithmeticEqPred2400 := by
  intro val_fld_4502 val_fld_6316 A n S P 𝒜 σ 𝒜' σ' _ _ _ _ _ _ _ _ Z Z' w w' a a' y y' e e' p t hP IsConvexMeasureExistsPred82 hZ' h
    h' ht
  have hF := CoreArithmeticNs2028.core_arithmetic_prop_lem_3040 P w w' h.1 h'.1
  have matrix_linear_exists_of_finrank_matrix_lem : ∀ {τ : Type} [Fintype τ] (X : τ → convexMeasureDef_52), convexMeasureDef_90 1 X = X :=
    fun X => funext fun _ => MatrixLinearNs370.ConvexMeasureNs182.combinatorics_graph_eq_lem_4530 _
  have hl : S.AbelianHeightsLogDerivNs P (Sum.elim Z Z') (absDef_190 w w' ∘ Sum.inl) a y e p := by
    have := (val_fld_6316 S P Z w a y e p hP h).carry (Sum.elim Z Z') (fun v => v ∘ Sum.inl) _ 1 0 IsConvexMeasureExistsPred82
      (by rw [matrix_linear_exists_of_finrank_matrix_lem]; exact CoreArithmeticNs2028.combinatorics_graph_eq_lem_2310 Z) (CoreArithmeticNs2028.core_arithmetic_eq_lem_9634 w w')
    simpa only [one_smul, sub_zero] using this
  have hr : S.AbelianHeightsLogDerivNs P (Sum.elim Z Z') (absDef_190 w w' ∘ Sum.inr) a' y' e' p := by
    have := (val_fld_6316 S P Z' w' a' y' e' p hP h').carry (Sum.elim Z Z') (fun v => v ∘ Sum.inr) _ 1 0
      hZ' (by rw [matrix_linear_exists_of_finrank_matrix_lem]; exact CoreArithmeticNs2028.combinatorics_graph_eq_lem_2310 Z') (CoreArithmeticNs2028.core_arithmetic_eq_lem_16926 w w')
    simpa only [one_smul, sub_zero] using this
  have hL : S.AbelianHeightsLogDerivNs P (Sum.elim Z Z') (absDef_190 w w') (absDef_178 a (0 : σ' × Fin n → ℝ≥0)) y e
      p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((val_fld_4502 S P (absDef_190 w w') E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
      (fun _ _ => rfl) ?_).2]
    · exact hl.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · exact absurd ⟨α, rfl⟩ hx
      · rfl
  have hR : S.AbelianHeightsLogDerivNs P (Sum.elim Z Z') (absDef_190 w w') (absDef_178 (0 : σ × Fin n → ℝ≥0) a') y'
      e' p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((val_fld_4502 S P (absDef_190 w w') E hP hF hE.1).sub Sum.inr _ a' Sum.inr_injective
      (fun _ _ => rfl) ?_).2]
    · exact hr.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · rfl
      · exact absurd ⟨α, rfl⟩ hx
  have hsum := (val_fld_6316 S P _ _ _ y e p hP hL).box _ y' e' t hR ht
  have hw : absDef_178 a (0 : σ' × Fin n → ℝ≥0) + absDef_178 0 a' = absDef_178 a a' := by
    funext x
    rcases x with ⟨α | α, j⟩ <;> simp [absDef_178]
  rwa [hw] at hsum

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
