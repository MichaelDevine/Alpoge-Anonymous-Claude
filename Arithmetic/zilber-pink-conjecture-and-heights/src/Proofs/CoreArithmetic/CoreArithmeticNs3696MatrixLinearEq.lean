import Proofs.WittSubspace.MixedShimuraArtinGaloisDvd
import Proofs.MatrixLinear.CoreArithmeticNs3696MatrixLinearExists

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxSynthPendingDepth 3
noncomputable section
namespace MixedShimura.CoreArithmeticNs3696
open PureShimura PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.CoreArithmeticNs170 PureShimura.L PureShimura.PolynomialRingsNs280 Matrix Module
open MatrixLinearNs2372 (ConvexMeasureNs1122 ArtinGaloisNs1088)
open MatrixLinearNs2372.F (ArtinGaloisNs4)
variable {D D' E : PolynomialRingsNs280} {σ : ℂ ≃+* ℂ} {T : MatrixLinearNs1490 D} {T' : MatrixLinearNs1490 D'} {P : MatrixLinearNs1490 E}
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem _root_.WittSubspaceNs918.matrix_linear_eq_lem_6474 {inf_place_fld_8 : ℕ} (lb : WittSubspaceNs918.MatrixLinearNs380 inf_place_fld_8) (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct132) (S : WittSubspaceNs1120) : WittSubspaceNs918.IsWittSubspaceExistsPred40 inf_place_fld_8 S := by
  refine fun g => ArtinGaloisNs298.PolynomialRingsNs256.mono (lb.good g) fun M M0 ⟨c, 𝒯, hg⟩ r 𝔲 𝒟 abelian_heights_eq_lem_2914 B => ?_
  obtain ⟨poly_prop_of_coeff_lem_4, al⟩ := (S.C B.D).base M M0 abelian_heights_eq_lem_2914
  obtain ⟨h_step_hyp_11688, z0, linear_recurrence_eq_lem_96⟩ := deriv_val_exists_of_mvpoly_poly_lem (OptimalSubvarieties.artin_galois_iff_lem_484.1 (OptimalSubvarieties.artin_galois_mem_lem_34 M0)) al
  obtain ⟨ζ, z, f⟩ := deriv_val_exists_of_mvpoly_poly_lem z0 ((S.C B.E).base 3 three_pos dvd_rfl).2
  refine ⟨ζ, z, fun σ s x hx => ?_⟩
  obtain ⟨s1, s2⟩ := linear_recurrence_eq_lem_96 σ (f σ s).1
  obtain ⟨T, -, -, c1⟩ := a.b.val_fld_656 g r M M0 hg.galois_mem_lem_4 σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 abelian_heights_eq_lem_2914 s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := artin_galois_prop_lem_1574 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := matrix_linear_ne_zero_lem_464 (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.matrix_linear_ne_zero_of_matrix_lem_2 h.2.1.1) (poly_prop_of_coeff_lem_4.model.ne _ h.2.1.2)
    (matrix_linear_eq_lem_12252 (matrix_linear_eq_lem_3008 c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, coreArithmeticDef_2204, e'⟩ := (poly_prop_of_coeff_lem_4.sep p c2.2.1 _ h.2.1.2).1 h2
  have matrixLinearDef_216 : ∀ T ∈ OptimalSubvarieties.absDef_574 g r, MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (OptimalSubvarieties.tau_2 T) = fun k => OptimalSubvarieties.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have absDef_436 : OptimalSubvarieties.tau_2 w = OptimalSubvarieties.tau_2 T := by
    rw [(((a.l.val_fld_3830 g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [OptimalSubvarieties.tau_2, OptimalSubvarieties.IsMatrixCoeffMatrixEqZeroPred]
  obtain ⟨v, m1, matrix_linear_eq_lem_12938⟩ := matrix_linear_exists_lem_880 a.G hg abelian_heights_eq_lem_2914 s1 (τ := OptimalSubvarieties.tau_2 x.1) (τ' := OptimalSubvarieties.tau_2 x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine matrix_linear_eq_lem_12252 (y := MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (OptimalSubvarieties.tau_2 T)) ?_ ?_
    · rw [matrixLinearDef_216 _ hx.1, matrixLinearDef_216 _ c1.2.1]; exact artin_galois_eq_lem_4236 _ c1.2.2
    · rw [← absDef_436, matrixLinearDef_216 _ g2.1, matrixLinearDef_216 _ h.2.1.1, e]; exact artin_galois_eq_lem_4236 _ ((((a.b.val_fld_5832 g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨SchemesCurvesNs872, t1, t2⟩ := y.artin_galois_eq_lem_6502 g _ _ _ B.sum_prod_eq_lem_184
  obtain ⟨u1, log_sum_prod_exists_lem, -⟩ := t2 σ _ _ v m1 matrix_linear_eq_lem_12938
  obtain ⟨z', core_arithmetic_eq_lem_20322, val_fld_1812, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl (f σ s).2).1 (B.IsMatrixLinearLePred x) (matrix_linear_mem_lem_328 hx)
  have val_fld_5106 := ((y.m0 _ (matrixLinearDef_1564 (S.C B.D)) σ _ _ u m).2.2.1 δ (core_arithmetic_le_lem_6248 abelian_heights_eq_lem_2914 coreArithmeticDef_2204)).1
  rw [← e'] at val_fld_5106
  exact sum_prod_mem_of_mvpoly_poly_lem y B.card_prod_le_lem_40 (P := matrixLinearDef_1564 (S.C B.E)) (y.mvpolyPolyIdealDef_138 g _ _ _ B.sum_prod_eq_lem_184 SchemesCurvesNs872 t1 _ _) (y.pc _ _ _ (S.C B.D)) log_sum_prod_exists_lem val_fld_5106 val_fld_1812
end MixedShimura.CoreArithmeticNs3696
end
