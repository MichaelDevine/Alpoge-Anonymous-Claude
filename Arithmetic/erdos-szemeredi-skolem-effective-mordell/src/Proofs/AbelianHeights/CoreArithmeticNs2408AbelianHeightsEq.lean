import Proofs.SchemesCurves.CoreArithmeticNs2408CoeffNeZero
import Proofs.ArtinGalois.DualArtinGalois184
import Proofs.WittSubspace.WittSubspacePointsNsPointsWittSubspaceNe
import Proofs.PolynomialRings.DualMvpolyPoly890

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual ArtinGaloisNs790

theorem abelian_heights_eq_lem_1228 : IsSchemesCurvesExistsPred144 := by
  intro K _ W _
  haveI : (W.baseChange AlgebraicNumbers).IsElliptic :=
    inferInstanceAs (WeierstrassCurve.map W (algebraMap K AlgebraicNumbers)).IsElliptic
  obtain ⟨hprime, h_mem_hyp_1406, hsmooth, h_eq_hyp_914⟩ := polynomial_rings_eq_lem_1828 (W.baseChange AlgebraicNumbers)
  obtain ⟨A, c, θ, -, hθ, hA⟩ := (ArtinGaloisNs2618.artin_galois_eq_of_mvpoly_poly_lem_130 hprime h_mem_hyp_1406 hsmooth).artin_galois_exists_lem_20
    (witt_subspace_eq_lem_1844 (W.baseChange AlgebraicNumbers) (fun P => P.point.out) fun P => (Quotient.out_eq P.point).symm)
  exact ⟨A, c, θ, ArtinGaloisNs2618.artin_galois_eq_of_card_lem A θ h_eq_hyp_914,
    fun R _ e y hy => (hA R e y hy).trans (ArtinGaloisNs2618.mvpoly_poly_prop_lem_108 hprime h_mem_hyp_1406 hsmooth e y),
    fun P => ⟨(θ P).point.out, hθ P, (Quotient.out_eq _).symm⟩⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
