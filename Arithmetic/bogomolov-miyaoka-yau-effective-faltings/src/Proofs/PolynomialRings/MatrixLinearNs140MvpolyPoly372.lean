import Proofs.PolynomialRings.ArtinGaloisNs2148Flat
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.MatrixLinearNs140

open Arithmetic2.CoreArithmeticNs3662

theorem mvpoly_poly_prop_lem_372 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    (hL : LinearRecurrenceNs64) (Q : Place k F) (v : Fin 2 → F) (p : Fin 2 → k) {m : ℤ}
    (hreg : ∀ i, Q.suppSumProdDef 0 (v i)) (core_arithmetic_eq_lem_15176 : ∀ i, Q.suppSumProdDef m (v i - algebraMap k F (p i)))
    (g : MvPolynomial (Fin 2) k) :
    Q.suppSumProdDef m (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) := by
  induction g using MvPolynomial.induction_on with
  | C c => exact Or.inl (by simp)
  | add g h hg hh =>
    have e : MvPolynomial.aeval v (g + h) - algebraMap k F (MvPolynomial.eval p (g + h)) =
        (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) +
          (MvPolynomial.aeval v h - algebraMap k F (MvPolynomial.eval p h)) := by
      simp only [map_add]; ring
    rw [e]
    exact hL.artinGaloisDef_482 k F Q m _ _ hg hh
  | mul_X g i hg =>
    have e : MvPolynomial.aeval v (g * MvPolynomial.X i) -
        algebraMap k F (MvPolynomial.eval p (g * MvPolynomial.X i)) =
        (MvPolynomial.aeval v g - algebraMap k F (MvPolynomial.eval p g)) * v i +
          algebraMap k F (MvPolynomial.eval p g) * (v i - algebraMap k F (p i)) := by
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]; ring
    rw [e]
    refine hL.artinGaloisDef_482 k F Q m _ _ ?_ ?_
    · simpa using Q.matrix_linear_le_lem_176 hL.val_eq_lem_308 hg (hreg i)
    · simpa using Q.matrix_linear_le_lem_176 hL.val_eq_lem_308 (Q.artin_galois_eq_lem_1500 hL.val_fld_270 _) (core_arithmetic_eq_lem_15176 i)

theorem mvpoly_poly_abs_eq_lem_64 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    (hL : LinearRecurrenceNs64) (Q : Place k F) (v : Fin 2 → F) (hreg : ∀ i, Q.suppSumProdDef 0 (v i))
    (g : MvPolynomial (Fin 2) k) : Q.suppSumProdDef 0 (MvPolynomial.aeval v g) := by
  have h := mvpoly_poly_prop_lem_372 hL Q v (fun _ => 0) hreg (fun i => by simpa using hreg i) g
  have e : MvPolynomial.aeval v g = (MvPolynomial.aeval v g -
      algebraMap k F (MvPolynomial.eval (fun _ => 0) g)) +
      algebraMap k F (MvPolynomial.eval (fun _ => 0) g) := by ring
  rw [e]
  exact hL.artinGaloisDef_482 k F Q 0 _ _ h (Q.artin_galois_eq_lem_1500 hL.val_fld_270 _)

noncomputable def polyMvpolyPolyDef_10 {k : Type} [Field k] (l : Fin 2) (g : MvPolynomial (Fin 2) k) :
    Polynomial (Polynomial k) :=
  MvPolynomial.aeval (fun i => if i = l then Polynomial.X else Polynomial.C Polynomial.X) g

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.MatrixLinearNs140
