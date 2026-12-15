import Proofs.SchemesCurves.CanonicalHeightsSchemesCurvesStruct258
import Proofs.MatrixLinear.MatrixLinearNs62PolynomialRingsEq
set_option autoImplicit false

open Matrix CanonicalHeights.P.MatrixLinearNs62 in
theorem CanonicalHeights.P.prime_spectrum_ideal_norm_ideal_le_lem_2 (hk : CanonicalHeights.IsMatrixLinearExistsPred430) (finrankDef_12 : CanonicalHeights.ArtinGaloisStruct8) (cn : CanonicalHeights.IsArtinGaloisExistsPred68) (matrixLinearDef_1292 : CanonicalHeights.IsMatrixExistsPred116) (IsMatrixSumEqPred2 : CanonicalHeights.IsMatrixExistsPred80) (matrix_det_deriv_eq_lem_18 : CanonicalHeights.IsAbsEqZeroPred20) (mvpoly_poly_eq_lem_1152 : CanonicalHeights.IsAbsEqZeroPred12) : CanonicalHeights.CardStruct2 := by
  intro ι T D _ _ _ k R β x ξ τ m e g Λ u H ϑ W ρ J Γ s F artin_galois_eq_lem_2998 cp mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 matrix_linear_eventually_lem_124 de st matrix_le_lem_204
  obtain ⟨L, G, eq, -⟩ := finrankDef_12 ι T D k R β x ξ τ m
  obtain ⟨g', Λ', u', H', h_step_hyp_49074, F₀⟩ := cn ι T D k R β x ξ τ m (e.comp s.toRingHom)
  have F' : SchemesCurvesStruct258 e Λ' u' H' h_step_hyp_49074 fun a => s ∘ x a := ⟨F₀.base, F₀.matrix_linear_eq_zero_of_norm_lem_2, F₀.ne, F₀.val, F₀.inj, fun z c η o => F₀.all z c (s.symm ∘ η)
    (o.trans (congrArg (c • ·) (funext fun i => congrArg e (s.apply_symm_apply (η i)).symm)))⟩
  obtain ⟨N, n1, polynomial_rings_not_lem_24⟩ := matrixLinearDef_1292 g ι T e Λ u H ϑ x F L s g' Λ' u' H' h_step_hyp_49074 Γ eq.convexMeasureDef_696 F' de matrix_le_lem_204
  obtain ⟨f, f1, f2⟩ := IsMatrixSumEqPred2.1 g ι T e Λ u H ϑ x F g' ι T e Λ' u' H' h_step_hyp_49074 _ F' rfl N n1
  have linear_recurrence_eq_lem_228 : ∀ a ∈ Γ, f a = a := fun a o => (F.base.combinatorics_graph_eq_lem_462 a).elim fun z p => statement_type_bridge F'.base (f1 z a p) (polynomial_rings_not_lem_24 z a o p)
  have e1 : Nᴴ * H' * N = H := matrix_det_deriv_eq_lem_18 g ι T e Λ u H ϑ x F W ρ ι _ _ Γ artin_galois_eq_lem_2998 f2 de st
    ((mvpoly_poly_eq_lem_1152 ι T D k R β x ξ τ m).subset fun a o => ⟨matrix_linear_eventually_lem_124 a o.1, o.2⟩)
    (matrix_linear_mem_lem_2440 Γ fun a o => ((hk ι ι (x (f a)) (x a)).2.2.1 s.toRingHom).trans (congrArg (fun b => ht (x b)) (linear_recurrence_eq_lem_228 a o)))
  have c1 := polynomial_rings_prop_of_mvpoly_poly_lem_412 F₀.base F₀.matrix_linear_eq_zero_of_norm_lem_2 F₀.ne F₀.val J mvpolyPolyDef_950 core_arithmetic_eq_lem_9840
  have d1 := abelian_heights_lt_lem_46 N F₀.matrix_linear_eq_zero_of_norm_lem_2.diff
  choose M hM using fun i => cp (fun z => h_step_hyp_49074 (N *ᵥ z) i) (differentiable_pi.1 d1 i) fun l o z => by
    rw [← e1, matrixLinearDef_1116, matrixLinearDef_1116]
    exact (congrArg (fun w => h_step_hyp_49074 w i) (mulVec_add N z l)).trans (congrFun (c1 _ (n1 l o) _) i)
  obtain ⟨P, hP⟩ := matrix_linear_prop_of_mvpoly_poly_lem_16 F.base F.matrix_linear_eq_zero_of_norm_lem_2 F.ne F.val (y := fun a => s ∘ x (f a)) d1 (fun z => F₀.ne _) (fun z a p => F'.val _ _ (f1 z a p)) (Matrix.of M)
    fun z => funext fun i => hM i z
  refine ⟨P, fun a o => ?_⟩
  have := hP a
  rwa [linear_recurrence_eq_lem_228 a o] at this
