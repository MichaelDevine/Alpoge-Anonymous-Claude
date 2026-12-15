import Proofs.PolynomialRings.KArtinGaloisNs2186
import Proofs.MatrixLinear.MatrixLinearNs2648PolynomialRingsNs2058
import Proofs.PolynomialRings.MatrixLinearNs1586MvpolyPolyCard

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K.MatrixLinearNs1586
open MvPolynomial
theorem mvpoly_poly_submodule_le_lem_8 (k : Type) [Field k] : IsFinrankLePred12 k 16 (ack 4)^[3] := fun _ _ _ _ _ _ M l h1 h2 h3 x z => Submodule.span_mono
  (fun _ y => And.intro y.1 fun j => (y.2 j).trans ((MatrixLinearNs2648.matrix_linear_le_of_abs_lem_16 _ _ _ le_rfl l).trans (abs_le_lem_734 h1))) ((MatrixLinearNs2648.mvpoly_poly_submodule_exists_lem_12 h1 (MatrixLinearNs2648.matrix_det_card_exists_lem h2 M) h3).1 x z)
theorem polynomial_rings_prop_of_mvpoly_poly_lem_52 {k σ L : Type} [Field k] [CharZero k] [Fintype σ] {R b : ℕ} [Field L] [Algebra (MvPolynomial σ k) L] (η : L)
    (q : Polynomial (MvPolynomial σ k)) (r1 : 16 ≤ R) (r2 : Fintype.card σ ≤ R) (i : Function.Injective (algebraMap (MvPolynomial σ k) L))
    (m : q.Monic) (ir : Irreducible q) (matrix_linear_le_lem_238 : q.natDegree ≤ R) (matrix_linear_le_lem_1950 : ∀ i, (q.coeff i).totalDegree ≤ R) (z : q.aeval η = 0)
    (e : (ack 5)^[7] R ≤ b) (g : Fin q.natDegree → MvPolynomial σ k)
    (hg : IsIntegral (MvPolynomial σ k) ((∑ i, g i • η ^ (i : ℕ)) / q.derivative.aeval η)) :
    g ∈ Submodule.span (MvPolynomial σ k) {g | IsIntegral (MvPolynomial σ k) ((∑ i : Fin q.natDegree, g i • η ^ (i : ℕ)) /
      q.derivative.aeval η) ∧ ∀ i, (g i).totalDegree ≤ b} := Submodule.span_mono
  (fun _ y => And.intro y.1 fun j => (y.2 j).trans ((combinatorics_graph_le_lem_406 (m := 1) (c := 3) (fun _ => le_rfl) (by omega)).trans e))
  (polynomial_rings_prop_of_mvpoly_poly_lem_268 (mvpoly_poly_submodule_le_lem_8 k) η q r1 r2 i m ir matrix_linear_le_lem_238 matrix_linear_le_lem_1950 z g hg)
theorem norm : IsMatrixLinearIffPred134 := fun _ _ _ _ _ R η q b r2 i m ir matrix_linear_le_lem_238 matrix_linear_le_lem_1950 z => polynomial_rings_prop_of_mvpoly_poly_lem_52 η q (le_trans (by norm_num) b) r2 i m ir matrix_linear_le_lem_238 matrix_linear_le_lem_1950 z
  (((ack_mono_right 6).le_iterate_of_le (fun y => ack_mono_left y (by omega : 5 ≤ 6)) 7 R).trans
    (Function.monotone_iterate_of_id_le (f := ack 6) (fun n => (lt_ack_right 6 n).le) (by omega : 7 ≤ 9) R))

end PureShimuraBounds.K.MatrixLinearNs1586
