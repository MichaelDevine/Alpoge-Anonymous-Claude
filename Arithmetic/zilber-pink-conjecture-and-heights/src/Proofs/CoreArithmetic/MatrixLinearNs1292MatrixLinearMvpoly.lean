import Proofs.ArtinGalois.MatrixLinearNs1292ArtinGaloisLe
import Proofs.ArtinGalois.CoreArithmeticNs98LinearRecurrenceNs128

set_option autoImplicit false
namespace PureShimuraBounds.MatrixLinearNs1292
open PureShimuraBounds.PolynomialRingsNs274
variable {F G : Sc}
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (h : ∀ R, A 9 R ≤ F R) : SumStruct4 F := fun _ _ _ _ _ _ _ => CoreArithmeticNs98.mvpoly_poly_abs_eq_lem_20 h
theorem schemes_curves_eq_lem_2204 (h : ArtinGaloisNs3068 F G) : IsTendstoEventuallyPred2 G := fun R σ _ _ b c => ⟨fun _ _ p u s => LinearRecurrenceNs128.mono ((mono_eq_lem_126 (by omega) R).trans (h.artin_galois_le_lem_2288 R)) (CoreArithmeticNs98.artin_galois_prop_of_mvpoly_poly_lem_436 b c p u s),
  fun _ _ _ m x0 e => polynomial_rings_le_lem_1476 (CoreArithmeticNs98.norm_le_of_matrix_abs_lem_2 b c m x0 e) ((PureShimuraBounds.K.core_arithmetic_le_lem_2526 h.1 (by omega) R).trans (h.mvpoly_poly_tot_deg_ne_zero_lem R 5))⟩
end PureShimuraBounds.MatrixLinearNs1292
