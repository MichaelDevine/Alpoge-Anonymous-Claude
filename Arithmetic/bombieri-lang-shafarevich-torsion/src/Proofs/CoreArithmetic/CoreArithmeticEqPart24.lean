import Proofs.SchemesCurves.CanonicalHeightsSchemesCurvesStruct258
import Proofs.MatrixLinear.CoreArithmeticNs2252MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs2054DetEq278
set_option autoImplicit false

theorem CanonicalHeights.P.core_arithmetic_eq_lem_7616 (card_prod_le_lem_40 : CanonicalHeights.IsArtinGaloisExistsPred568) (hul : CanonicalHeights.IsSubmoduleExistsPred72) (sub : CanonicalHeights.IsMatrixLinearEqPred912) (tac_step_34 : CanonicalHeights.IsAbsEventuallyPred4) (mkPlacedTensor : CanonicalHeights.MatrixLinearStruct144) : CanonicalHeights.IsMatrixExistsPred116 := by
  intro g I G _ _ e Λ u H ϑ x f L s g' Λ' u' H' h_step_hyp_49074 Γ matrix_linear_eq_lem_2250 f' den matrix_le_lem_204
  obtain ⟨Λ₂, tensorLiouvilleDef_56, H₂, bs, IsMatrixSumEqPred2, hp⟩ := card_prod_le_lem_40 g I G e Λ u H ϑ x f g' I G e Λ' u' H' h_step_hyp_49074 _ f' rfl
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : AddSubgroup (G × G), (Δ : Set (G × G)) = CanonicalHeights.matrix_linear_le_lem_12 Γ 0 := ⟨Γ.map ((AddMonoidHom.id G).prod (AddMonoidHom.id G)),
    congrArg (· '' (Γ : Set G)) (funext fun a => congrArg (Prod.mk a) (add_zero a).symm)⟩
  have m : ∀ a ∈ Γ, (a, a) ∈ Δ := fun a q => hΔ.ge ⟨a, q, congrArg (Prod.mk a) (add_zero a)⟩
  obtain ⟨U, n, n0, IsMvpolyPolyCoeffNeZeroPred, hU⟩ := hul _ _ e Λ₂ tensorLiouvilleDef_56 bs _ H₂ _ Δ IsMatrixSumEqPred2
  obtain ⟨L', h_step_hyp_19446⟩ := (mkPlacedTensor I G x L s matrix_linear_eq_lem_2250).1
  obtain ⟨Y, hY⟩ := (tac_step_34 _ _ _ L' h_step_hyp_19446).1 Δ
  obtain ⟨b, hb⟩ := CanonicalHeights.P.CoreArithmeticNs2252.matrix_linear_eq_of_mvpoly_poly_lem Λ f.base.polynomial_rings_ne_zero_of_matrix_abs_lem.1 f.base.polynomial_rings_ne_zero_of_matrix_abs_lem.2
  obtain ⟨b', hb'⟩ := CanonicalHeights.P.CoreArithmeticNs2252.matrix_linear_eq_of_mvpoly_poly_lem Λ' f'.base.polynomial_rings_ne_zero_of_matrix_abs_lem.1 f'.base.polynomial_rings_ne_zero_of_matrix_abs_lem.2
  exact CanonicalHeights.P.MatrixLinearNs2054.matrix_linear_prop_lem_2 b hb b' hb' f.base.combinatorics_graph_eq_lem_462 f'.base.combinatorics_graph_eq_lem_462 f.base.ker.1 f'.base.ker f'.base.tor hp Γ Y (fun a q => hY.ge fun _ _ h => h _ (m a q))
    (fun c q => matrix_le_lem_204 c ((congrArg (CanonicalHeights.core_arithmetic_eq_lem_154 (CanonicalHeights.matrixDef_400 x s)) hΔ).le (hY.le q))) U n0 IsMvpolyPolyCoeffNeZeroPred (fun z p q v => hY.ge ((hU z p q).1 v)) (fun z a q v => (hU z _ v).2 (m a q))
    fun V r d => sub g G e Λ u f.base I H ϑ x V n f.matrix_linear_eq_zero_of_norm_lem_2 f.ne f.val f.inj n0 r fun c j p h => den c j p fun a q => h a (d a q)
