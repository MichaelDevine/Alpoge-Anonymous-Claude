import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15
import Proofs.MvPolynomial.MvpolyPolyMatrix106
import Proofs.MvPolynomial.MvpolyPolyMatrix202

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.K.AuxStruct196
open MvPolynomial
theorem aux_lem_28855 (k : Type) [Field k] : auxDef_3462 k 16 (ack 4)^[3] := fun _ _ _ _ _ _ M l h1 h2 h3 x z => Submodule.span_mono
  (fun _ y => And.intro y.1 fun j => (y.2 j).trans ((aux_sym_9913.aux_sym_5014 _ _ _ le_rfl l).trans (aux_le_lem_3308 h1))) ((aux_sym_9913.mvpoly_submodule_eq_zero_of_matrix_lem h1 (aux_sym_9913.of_matrix_card_lem_6 h2 M) h3).1 x z)
theorem mvpoly_poly_le_of_alg_hom_lem {k σ L : Type} [Field k] [CharZero k] [Fintype σ] {R b : ℕ} [Field L] [Algebra (MvPolynomial σ k) L] (η : L)
    (q : Polynomial (MvPolynomial σ k)) (r1 : 16 ≤ R) (r2 : Fintype.card σ ≤ R) (i : Function.Injective (algebraMap (MvPolynomial σ k) L))
    (m : q.Monic) (ir : Irreducible q) (aux_sym_1252 : q.natDegree ≤ R) (aux_sym_8663 : ∀ i, (q.coeff i).totalDegree ≤ R) (z : q.aeval η = 0)
    (e : (ack 5)^[7] R ≤ b) (g : Fin q.natDegree → MvPolynomial σ k)
    (hg : IsIntegral (MvPolynomial σ k) ((∑ i, g i • η ^ (i : ℕ)) / q.derivative.aeval η)) :
    g ∈ Submodule.span (MvPolynomial σ k) {g | IsIntegral (MvPolynomial σ k) ((∑ i : Fin q.natDegree, g i • η ^ (i : ℕ)) /
      q.derivative.aeval η) ∧ ∀ i, (g i).totalDegree ≤ b} := Submodule.span_mono
  (fun _ y => And.intro y.1 fun j => (y.2 j).trans ((aux_lem_4494 (m := 1) (c := 3) (fun _ => le_rfl) (by omega)).trans e))
  (mvpoly_poly_le_of_alg_hom_lem_4 (aux_lem_28855 k) η q r1 r2 i m ir aux_sym_1252 aux_sym_8663 z g hg)
theorem norm : auxDef_12942 := fun _ _ _ _ _ R η q b r2 i m ir aux_sym_1252 aux_sym_8663 z => mvpoly_poly_le_of_alg_hom_lem η q (le_trans (by norm_num) b) r2 i m ir aux_sym_1252 aux_sym_8663 z
  (((ack_mono_right 6).le_iterate_of_le (fun y => ack_mono_left y (by omega : 5 ≤ 6)) 7 R).trans
    (Function.monotone_iterate_of_id_le (f := ack 6) (fun n => (lt_ack_right 6 n).le) (by omega : 7 ≤ 9) R))

end aux_sym_4729.K.AuxStruct196
