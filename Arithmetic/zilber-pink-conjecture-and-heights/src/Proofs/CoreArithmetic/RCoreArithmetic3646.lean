import Proofs.CoreArithmetic.RCoreArithmetic2060
import Proofs.PolynomialRings.MixedShimuraBoundsArtinGaloisNs2926
import Proofs.ArtinGalois.CCombinatoricsGraphLe

set_option autoImplicit false
namespace MixedShimuraBounds.R
open PureShimura PureShimuraBounds PureShimuraBounds.ArtinGaloisNs2270
theorem core_arithmetic_prop_lem_3646 (matrix_linear_le_lem_378 : ∀ (S : WittSubspaceNs1120) D, H.IsPolynomialRingsLtPred34 (S.C D)) (artin_galois_eq_lem_9418 : PureShimuraBounds.H.IsCoreArithmeticExistsPred256) (sum_mem_of_ideal_lem_10 : IsCoreArithmeticExistsPred168) {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) {S : WittSubspaceNs1120}
    (h : ∀ D R, ArtinGaloisNs818 D R → PureShimuraBounds.H.ArtinGaloisNs846 S D (F R)) : IsWittSubspaceExistsPred94 (IsCombinatoricsGraphLePred60 F) S := fun D R s a a2 y y' k _ ξ p q => by
  have i := h D R s
  have abs_lt_lem_418 := i.mvpoly_poly_tot_deg_le_lem_236.matrix_linear_mem_of_mvpoly_poly_lem_134
  have u : F R ≤ A 20 (F R) := IsIdealAbsExistsPred le_rfl
  obtain ⟨ζ, al, z, e, m, b, matrix_linear_le_lem_2338⟩ := artin_galois_eq_lem_9418 D _ _ abs_lt_lem_418 i.r i.cl i.matrix_linear_le_lem_2338
  obtain ⟨c, l, w⟩ := IsMatrixLinearLePred (i := 380) (sum_mem_of_ideal_lem_10 S D ζ _ m ⟨i.mvpoly_poly_tot_deg_le_lem_236.up u, z, ⟨matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418, i.r.trans u, al, PureShimuraBounds.H.combinatorics_graph_le_lem_2430 i.cl u⟩, convexMeasureDef_642 i.artin_galois_le_lem_818, convexMeasureDef_642 i.norm_le_lem_740, e⟩
    (matrix_linear_le_lem_378 S D) (b.trans u) (convexMeasureDef_642 matrix_linear_le_lem_2338))
  have := pow_le_pow_right₀ (one_le_two.trans a2) (l.trans (core_arithmetic_le_lem_4370 g (by decide)))
  exact (w a a2 y y' k ξ p q).imp (H.U.polynomial_rings_eq_lem_1980 · this) (MixedShimura.R.C.combinatorics_graph_le_lem_994 · (fun _ => id) (add_le_add le_rfl this))
end MixedShimuraBounds.R
