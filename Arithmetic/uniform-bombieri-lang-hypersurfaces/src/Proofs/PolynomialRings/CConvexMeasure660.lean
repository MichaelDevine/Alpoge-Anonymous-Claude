import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.MatrixLinear.CProdEqSubmodule
import Proofs.ArtinGalois.ArtinGaloisNs1160PolynomialRingsMem
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.MatrixLinearNs1764.C
open UniformBounds MvPowerSeries

theorem convexMeasureDef_660 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (sumDef_528 : UniformBounds.IsSumIffPred26) (matrix_det_eq_lem_252 : UniformBounds.IsArtinGaloisEqPred1990) : UniformPoints2.C.IsPolynomialRingsEqPred944 := by
  intro k K _ _ _ _ hg n t D τ U T fg b cp E q hq i p
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k E
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (hs.cardinalMk_eq_trdeg.trans hq)
  have hz := hs.comp_equiv e.symm
  have artinGaloisDef_1418 := prod_eq_of_submodule_lem (K := K) T.fg hz
  obtain ⟨D', f, -⟩ := (matrixLinearDef_1116 k E artinGaloisDef_1418 (Fin q) _ hz).1
  obtain ⟨τ', T'⟩ := (sumDef_528.1 k E artinGaloisDef_1418 (Fin q) _ D' f).1
  refine card_le_of_mvpoly_poly_lem_20 τ' T'.const (fg.pow i) (fun m u c => (sumDef_528.2 k E K T.fg hg q _ D' τ' U T' fg m u c).1) ?_
  rintro _ ⟨m, u, c, hu, rfl⟩ s0
  have sumZmodDef_10 : (coeffSumDef_2 τ' u c).order = (coeffSumDef_2 τ u fun i => algebraMap E K (c i)).order := ENat.eq_of_forall_natCast_le_iff fun N => (ArtinGaloisNs1160.artin_galois_iff_lem_222 matrix_det_eq_lem_252 T T' u c).trans (ArtinGaloisNs1160.artin_galois_iff_lem_222 matrix_det_eq_lem_252 T T u _).symm
  exact sumZmodDef_10 ▸ cp i p _ ⟨m, u, _, hu, rfl⟩ fun h => s0 (order_eq_top_iff.1 (sumZmodDef_10.trans (order_eq_top_iff.2 h)))
end UniformPoints2.MatrixLinearNs1764.C
