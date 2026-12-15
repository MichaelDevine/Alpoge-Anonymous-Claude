import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs




namespace MatrixLinearNs66

open MvPolynomial

theorem log_card_sum_le_lem {A B M ι : Type} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M]
    [Module A M] [Module B M] [IsScalarTower A B M] [Fintype ι] [DecidableEq ι]
    (d : Derivation A B M) (x : ι → B) (p : MvPolynomial ι A) :
    d (aeval x p) = ∑ j, aeval x (pderiv j p) • d (x j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, smul_eq_mul, map_add,
      add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    simp [Pi.single_apply]

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
  (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n))

def matrixDef (q : MvPolynomial (Fin (n + 1)) A) : Matrix (Fin (n + 1)) (Fin (n + 1)) B :=
  (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) q P.relation i)).map (aeval P.val)

theorem det_eq_of_mvpoly_poly_lem (q : MvPolynomial (Fin (n + 1)) A) :
    aeval P.val (jacobianWith P.relation q) = (matrixDef P q).det := by
  rw [jacobianWith]
  exact RingHom.map_det (aeval (R := A) P.val).toRingHom _

theorem matrix_linear_eq_of_mvpoly_poly_lem_10 (p q : MvPolynomial (Fin (n + 1)) A) (v : Fin (n + 1) → B) :
    (matrixDef P p).updateRow 0 v = (matrixDef P q).updateRow 0 v := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [Matrix.updateRow_apply, matrixDef]

theorem matrix_linear_eventually_lem_2 (p q : MvPolynomial (Fin (n + 1)) A) (k : Fin (n + 1)) :
    (matrixDef P p).adjugate k 0 = (matrixDef P q).adjugate k 0 := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply, matrix_linear_eq_of_mvpoly_poly_lem_10]

variable {M : Type} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

theorem row (d : Derivation A B M) (p : MvPolynomial (Fin (n + 1)) A) (i : Fin (n + 1)) :
    ∑ k, matrixDef P p i k • d (P.val k) = if i = 0 then d (aeval P.val p) else 0 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [matrixDef, Matrix.map_apply, Matrix.of_apply, Fin.cons_zero, ite_true]
    rw [log_card_sum_le_lem]
  · simp only [matrixDef, Matrix.map_apply, Matrix.of_apply, Fin.cons_succ, Fin.succ_ne_zero,
      ite_false]
    rw [← log_card_sum_le_lem, P.aeval_val_relation, map_zero]

theorem sum_eq_lem_20 (d : Derivation A B M) (p : MvPolynomial (Fin (n + 1)) A) (j : Fin (n + 1)) :
    (matrixDef P p).det • d (P.val j) = (matrixDef P p).adjugate j 0 • d (aeval P.val p) := by
  have h : ∀ k, ((matrixDef P p).adjugate * matrixDef P p) j k = ((matrixDef P p).det • (1 : Matrix _ _ B)) j k := by
    intro k
    rw [Matrix.adjugate_mul]
  calc (matrixDef P p).det • d (P.val j)
      = ∑ k, ((matrixDef P p).det • (1 : Matrix _ _ B)) j k • d (P.val k) := by
        simp [Matrix.one_apply]
    _ = ∑ k, ∑ i, ((matrixDef P p).adjugate j i * matrixDef P p i k) • d (P.val k) := by
        simp only [← h, Matrix.mul_apply, Finset.sum_smul]
    _ = ∑ i, (matrixDef P p).adjugate j i • ∑ k, matrixDef P p i k • d (P.val k) := by
        rw [Finset.sum_comm]
        simp [Finset.smul_sum, mul_smul]
    _ = _ := by simp [row]

end MatrixLinearNs66

theorem core_arithmetic_eq_lem_1518 : IsArtinGaloisEqPred1724 := by
  intro _ A B _ _ _ δ ⟨n, P, hP⟩ M _ _ _ _ d u f
  classical
  obtain ⟨p, rfl⟩ := P.aeval_val_surjective u
  obtain ⟨q, rfl⟩ := P.aeval_val_surjective f
  rw [hP, hP, MatrixLinearNs66.det_eq_of_mvpoly_poly_lem, MatrixLinearNs66.det_eq_of_mvpoly_poly_lem, MatrixLinearNs66.log_card_sum_le_lem d P.val q, Finset.smul_sum,
    Matrix.det_eq_sum_mul_adjugate_row (MatrixLinearNs66.matrixDef P q) 0, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm, MatrixLinearNs66.sum_eq_lem_20, MatrixLinearNs66.matrix_linear_eventually_lem_2 P q p, ← mul_smul]
  simp [MatrixLinearNs66.matrixDef]

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
