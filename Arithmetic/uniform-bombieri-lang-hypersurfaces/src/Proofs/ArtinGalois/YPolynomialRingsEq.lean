import Proofs.PolynomialRings.YArtinGaloisNs2734
import Proofs.CombinatoricsGraph.YFnCombinatoricsGraphNs812
import Proofs.PolynomialRings.WMvpolyPolyTot

set_option autoImplicit false
namespace UniformPoints2.CombinatoricsGraphFnNs.Y
open MvPolynomial Set IntermediateField
open DynamicalSetting (ArtinGaloisStruct462)
open MatrixLinearNs2212 (U)
open UniformPoints2.W (SchemesCurvesNs264 AbelianHeightsNs314)

theorem polynomial_rings_eq_lem_2708 (matrix_linear_eq_lem_6916 : UniformPoints2.S.IsMvpolyPolyTotDegExistsPred46) (polynomial_rings_eq_lem_4616 : UniformPoints2.S.IsMvpolyPolyIdealExistsPred138) (matrix_linear_le_lem_1930 : UniformPoints2.Y.IsSubmoduleIffPred6) (convexMeasureDef_422 : UniformPoints2.Y.IsFinrankEqPred26) (matrix_linear_eq_of_mvpoly_poly_lem_274 : MatrixLinearNs2212.IsMvpolyPolyDerivIffPred2) (matrixMatrixDef_114 : MatrixLinearNs2212.MatrixLinearNs502) (sub : UniformBounds.IsMatrixLinearEqPred912) : UniformPoints2.Y.IsMvpolyPolyCoeffIffPred6 := by
  intro va
  obtain ⟨C, c1, c2⟩ := convexMeasureDef_422
  refine ⟨SchemesCurvesNs264 7 (100 ^ 4), fun _ => le_rfl, fun s K ι _ _ _ _ _ N T κ c hT L _ _ ξ mvpolyPolySuppDef_90 W le gt => ?_⟩
  have := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 K).injective
  refine zmodZmodDef sub (fun L _ _ ξ mvpolyPolySuppDef_90 top W gt => ?_) ξ mvpolyPolySuppDef_90 W le gt
  let _ : Algebra ArtinGaloisStruct462 L := ((algebraMap K L).comp (algebraMap ArtinGaloisStruct462 K)).toAlgebra
  have : IsScalarTower ArtinGaloisStruct462 K L := .of_algebraMap_eq' rfl
  obtain ⟨d, cont_eq_lem_108, V, τ, p₀, k, hV, hτ, rfl, H⟩ := matrix_linear_prop_of_matrix_lem (κ := κ) matrix_linear_eq_of_mvpoly_poly_lem_274 matrixMatrixDef_114 hT mvpolyPolySuppDef_90 polynomial_rings_eq_lem_4616 matrix_linear_eq_lem_6916 va c top gt
  have b : AbelianHeightsNs314 7 12 s (SchemesCurvesNs264 7 12 s) := le_rfl
  have matrix_linear_eq_lem_4104 : AbelianHeightsNs314 7 (100 ^ 4) s (SchemesCurvesNs264 7 12 s) := b.mono
  have mvpoly_poly_eq_lem_1986 : AbelianHeightsNs314 7 (100 ^ 4) s (C (U 27 (SchemesCurvesNs264 7 12 s))) := (AbelianHeightsNs314.matrix_linear_exists_lem_20 (c1 _) (AbelianHeightsNs314.matrix_linear_exists_lem_20 (UniformPoints2.PolynomialRingsNs1966.W.polynomial_rings_le_lem_1670 27 _) b)).mono
  have polynomial_rings_eq_lem_4406 : AbelianHeightsNs314 7 (100 ^ 4) s 2 := AbelianHeightsNs314.mono (j := 1) .abelian_heights_le_lem_14
  obtain ⟨q, m, z, ir⟩ := ideal_prime_exists_lem_20 (S := {p | Sum.elim κ p ∈ {z | MatrixLinearNs2212.CoreArithmeticNs3798 (U 27 (SchemesCurvesNs264 7 12 s)) (Sum.elim κ p₀) z}}) (p := p₀) fun _ _ => Iff.rfl
  obtain ⟨p, s1, s2, witt_subspace_eq_lem_2272⟩ := c2 (U 27 (SchemesCurvesNs264 7 12 s)) K ι _ {z | MatrixLinearNs2212.CoreArithmeticNs3798 (U 27 (SchemesCurvesNs264 7 12 s)) (Sum.elim κ p₀) z} κ (k.trans (MatrixLinearNs2212.core_arithmetic_le_lem_1462 _ _)) (fun _ _ a b => MatrixLinearNs2212.CoreArithmeticNs3798.trans b a) q m
  obtain ⟨T', -, t⟩ := UniformPoints2.ArtinGaloisNs2448.S.matrix_linear_eq_of_matrix_lem_4 (k := K) τ (mvpolyPolyDef_504 V ξ) hτ
  have e := matrix_linear_le_lem_1930 K L _ V (Fin d) (mvpolyPolyDef_504 V ξ) (fun o l => .inl (o, l)) (UniformPoints2.ArtinGaloisNs2448.S.gen K _ τ) _ (top ▸ fg_adjoin_of_finite (finite_range ξ) : (⊤ : IntermediateField K L).FG) ir
    (fun p' a b => (t p' b).1 fun A r => a A (m.1.2 fun x y => (t x (H x y).1.1).2 (H x y).2 A r)) p₀ ⟨z, (H p₀ fun _ _ => Iff.rfl).1⟩ p ⟨fun A r => s2 r, (H p s1).1⟩ gt
  obtain ⟨a, a1, a2, a3⟩ := fin V cont_eq_lem_108 (fun l r => (hV l r).trans matrix_linear_eq_lem_4104) ξ (fun o l => p (.inl (o, l))) (H p s1).1.1 (Φ := UniformPoints2.Y.MatrixLinearNs2194 (SchemesCurvesNs264 7 (100 ^ 4) s) κ)
    ⟨X none, MatrixLinearNs2212.mvpoly_poly_eq_lem_2430 polynomial_rings_eq_lem_4406 _, aeval_X _ _, 1, (aeval_X _ _).trans_ne one_ne_zero⟩ fun o l => (witt_subspace_eq_lem_2272 _).imp fun P r => ⟨r.1.mono mvpoly_poly_eq_lem_1986, r.2⟩
  exact ⟨a, a1, a2, e.trans a3⟩
end UniformPoints2.CombinatoricsGraphFnNs.Y
