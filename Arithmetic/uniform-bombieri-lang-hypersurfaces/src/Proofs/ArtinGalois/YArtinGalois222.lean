import Proofs.PolynomialRings.YArtinGaloisNs2734
import Proofs.PolynomialRings.YMvpolyPolySupp
import Proofs.MatrixLinear.VArtinGaloisNs2080
import Proofs.PolynomialRings.YCoreArithmeticEq
import Proofs.PolynomialRings.WMvpolyPolyTot
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.PolynomialRingsNs1304.Y
open MvPolynomial IntermediateField Set
open DynamicalSetting (ArtinGaloisStruct462)

theorem artin_galois_prop_lem_222 (polynomial_rings_eq_lem_2708 : UniformPoints2.Y.IsMvpolyPolyCoeffIffPred6) (mvpoly_poly_tot_deg_le_lem_20 : UniformPoints2.Y.SubmoduleMatrixStruct6) (pow : UniformBounds.ArtinGaloisStruct596) (sub : UniformBounds.IsMatrixLinearEqPred912) (down : UniformBounds.MatrixLinearNs2428) (matrix_linear_eq_of_mvpoly_poly_lem_274 : MatrixLinearNs2212.IsMvpolyPolyDerivIffPred2) (matrixMatrixDef_114 : MatrixLinearNs2212.MatrixLinearNs502)
    (h_step_hyp_45510 : MatrixLinearNs2212.IsMvpolyPolyIdealExistsPred58) (ids : MatrixLinearNs2212.IsArtinGaloisMemPred30) : UniformPoints2.Y.IsPolynomialRingsExistsPred176 := by
  intro val_iff_lem_160 wp
  obtain ⟨C₁, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_2708⟩ := polynomial_rings_eq_lem_2708 val_iff_lem_160
  obtain ⟨C₂, polynomial_rings_eq_lem_4406, mvpoly_poly_tot_deg_le_lem_20⟩ := mvpoly_poly_tot_deg_le_lem_20
  refine ⟨_, fun _ => le_rfl, fun s => ?_⟩
  intro K ι _ _ _ _ _ N T η n hT matrix_linear_le_lem_2338 hd
  obtain ⟨_, L, _, _, ξ, a', b', W, hξ, -, -, hW, nb, gt⟩ := hd
  have le : W ≤ adjoin K (range ξ) := hW.trans_le (mvpoly_poly_ne_zero_lem_320 ξ a' b')
  clear hW
  obtain ⟨a, ha, a0, rfl⟩ := polynomial_rings_eq_lem_2708 s K ι N T η n hT L ξ hξ W le gt
  obtain ⟨B, g, G, hB, hg, hG, hC⟩ := core_arithmetic_lt_lem_330 PolynomialRingsNs1966.W.polynomial_rings_le_lem_1670 (mvpoly_poly_eq_lem_1986 s)
  obtain ⟨Ω, F, _, _, _, _, _, _, _, _, cl, al, _, e, core_arithmetic_eq_lem_17194, rfl⟩ := ArtinGaloisStruct12 η
  obtain ⟨R, M, _, _, _, _, _, _, _, _, _, _, ρ, j, q, d, t, y, z, θ, ω, w, e', rfl, top, hX, polynomial_rings_eq_lem_2166, fr, tt, h_step_hyp_18858, c1, c2, tb, matrix_linear_le_lem_842, h_step_hyp_15552,
    ⟨P, P0, coeffDef_30, coreArithmeticDef_660⟩, hw, eq, gt', tac_step⟩ := pre matrix_linear_eq_of_mvpoly_poly_lem_274 matrixMatrixDef_114 h_step_hyp_45510 ids down F core_arithmetic_eq_lem_17194 matrix_linear_le_lem_2338 n hT hξ ha a0 gt nb hB hg hG
  obtain ⟨r, abelianHeightsDef_526, h1, h2, -⟩ := ArtinGaloisNs1366.V.lead tb.1 P0 coeffDef_30 coreArithmeticDef_660
  obtain ⟨D, d', u, θ', P', d0, coreArithmeticDef_2922, core_arithmetic_eq_lem_19620, hx, p0, tensor_liouville_eq_lem, l⟩ := mvpoly_poly_tot_deg_le_lem_20 (MatrixLinearNs2212.U 3 G + 2) ArtinGaloisStruct462 Ω R F M (Fin d) (Fin (N + 1) ⊕ ι) j q t y ω w e' cl al polynomial_rings_eq_lem_2166 fr
    tt h_step_hyp_18858 ⟨c1, tb, matrix_linear_le_lem_842, θ, h_step_hyp_15552, r.1, fun z => abelianHeightsDef_526 (Subtype.ext z), ArtinGaloisNs1366.V.val_iff_lem_124.2 ⟨h1, Fin.forall_fin_one.2 h2⟩⟩ c2 hw eq gt' tac_step
  obtain ⟨ζ, h3, h4, h5⟩ := fin pow sub (fun E _ _ _ => CoreArithmeticNs510.Y.IsCoreArithmeticEqPred10 Ω K E) core_arithmetic_eq_lem_17194 top polynomial_rings_eq_lem_2166 D d0 core_arithmetic_eq_lem_19620 (ack_pos 8 _)
    fun L _ _ _ _ => polynomial_rings_prop_of_mvpoly_poly_lem_78 wp polynomial_rings_eq_lem_2166 tt coreArithmeticDef_2922 core_arithmetic_eq_lem_19620 hx p0 tensor_liouville_eq_lem l L
  exact ⟨_, hC _ (polynomial_rings_eq_lem_4406 _), ζ, fun i => (hX _).1 (h3 i), fun x h => h4 x fun i => (hX _).2 (h i), h5⟩
end UniformPoints2.PolynomialRingsNs1304.Y
