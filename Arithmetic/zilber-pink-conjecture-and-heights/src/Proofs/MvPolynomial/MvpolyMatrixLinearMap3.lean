import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrix21
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

open scoped Kronecker

variable {g : ℕ}

private def matrixDef_277 (T : AuxNs196 g ℝ) : AuxNs196 g ℝ := -(Matrix.J (Fin g) ℝ * T)

private def matrixDef_49 (T : AuxNs196 g ℝ) : AuxNs196 g ℝ := -(T * Matrix.J (Fin g) ℝ)

private def aux_sym_1537 (i k : aux_sym_8611 g) : MvPolynomial (aux_sym_8611 g × aux_sym_8611 g) ℝ :=
  -∑ m, MvPolynomial.C (Matrix.J (Fin g) ℝ i m) * MvPolynomial.X (m, k)

private def mvpolyMatrixSumDef_14 (l j : aux_sym_8611 g) : MvPolynomial (aux_sym_8611 g × aux_sym_8611 g) ℝ :=
  -∑ m, MvPolynomial.X (l, m) * MvPolynomial.C (Matrix.J (Fin g) ℝ m j)

private def mvpolyDef_197 (a b : aux_sym_8611 g × aux_sym_8611 g) : MvPolynomial (aux_sym_8611 g × aux_sym_8611 g) ℝ :=
  aux_sym_1537 a.1 b.1 * mvpolyMatrixSumDef_14 b.2 a.2

private theorem aux_eq_lem_14848 (T : AuxNs196 g ℝ) :
    mvpolyMatrixDef_2 mvpolyDef_197 T = matrixDef_277 T ⊗ₖ (matrixDef_49 T)ᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [mvpolyMatrixDef_2, mvpolyDef_197, aux_sym_1537, mvpolyMatrixSumDef_14, of_apply, map_mul, map_neg, map_sum,
    MvPolynomial.eval_C, MvPolynomial.eval_X, kroneckerMap_apply, transpose_apply, matrixDef_277,
    matrixDef_49, Matrix.neg_apply, Matrix.mul_apply]

private def matrixDef_294 (g : ℕ) : aux_sym_5458 g →* Matrix (aux_sym_8611 g × aux_sym_8611 g) (aux_sym_8611 g × aux_sym_8611 g) ℤ where
  toFun γ := γ.1 ⊗ₖ (γ⁻¹).1ᵀ
  map_one' := by simp
  map_mul' γ δ := by
    rw [_root_.mul_inv_rev, Submonoid.coe_mul, Submonoid.coe_mul, transpose_mul, mul_kronecker_mul]

private def matrixLinearMapRingHomDef_14 (g : ℕ) : AuxNs196 g ℝ →ₗ[ℝ] Matrix (aux_sym_8611 g × aux_sym_8611 g) (aux_sym_8611 g × aux_sym_8611 g) ℝ where
  toFun a := a ⊗ₖ 1 - 1 ⊗ₖ aᵀ
  map_add' a b := by
    simp only [add_kronecker, transpose_add, kronecker_add]
    abel
  map_smul' r a := by
    simp only [smul_kronecker, transpose_smul, kronecker_smul, RingHom.id_apply, smul_sub]

private theorem aux_eq_lem_11889 (γ : aux_sym_5458 g) (b : AuxNs196 g ℤ) :
    matrixDef_294 g γ *ᵥ (fun e => b e.1 e.2) = fun e => (γ.1 * b * (γ⁻¹).1) e.1 e.2 := by
  funext e
  simp only [matrixDef_294, MonoidHom.coe_mk, OneHom.coe_mk, mulVec, dotProduct, kroneckerMap_apply,
    transpose_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem aux_eq_lem_5948 (a b : AuxNs196 g ℝ) :
    matrixLinearMapRingHomDef_14 g a *ᵥ (fun e => b e.1 e.2) = fun e => (a * b - b * a) e.1 e.2 := by
  funext e
  simp only [matrixLinearMapRingHomDef_14, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, Matrix.sub_apply,
    kroneckerMap_apply, transpose_apply, one_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    sub_mul, Finset.sum_sub_distrib, ite_mul, mul_ite, mul_one, one_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_irrel, Finset.mem_univ, ite_true, Finset.sum_const_zero]
  simp only [mul_comm]

private theorem aux_lem_9690 (T : AuxNs196 g ℝ) (hT : matrixDef_79 T) :
    (matrixDef_277 T ⊗ₖ (matrixDef_49 T)ᵀ).PosDef := by
  obtain ⟨hsq, -, hpos⟩ := hT
  have h_step_47541 : (matrixDef_277 T).PosDef := hpos
  have hmul : matrixDef_277 T * matrixDef_49 T = 1 := by
    simp only [matrixDef_277, matrixDef_49, neg_mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T, hsq, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, J_squared, neg_neg]
  rw [← Matrix.inv_eq_right_inv hmul]
  exact h_step_47541.kronecker h_step_47541.inv.transpose

private theorem aux_eq_lem_9199 (γ : aux_sym_5458 g) :
    (matrixDef_294 g γ).map (Int.cast : ℤ → ℝ) = aux_sym_2041 ℝ γ ⊗ₖ (aux_sym_2041 ℝ γ⁻¹)ᵀ := by
  ext a b
  simp [matrixDef_294, aux_sym_2041]

private theorem aux_mem_lem_669 (γ : aux_sym_5458 g) : aux_sym_2041 ℝ γ ∈ symplecticGroup (Fin g) ℝ := by
  have aux_sym_5952 : (Matrix.J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = Matrix.J (Fin g) ℝ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, one_apply]
  rw [SymplecticGroup.mem_iff]
  have h := congrArg (fun M => M.map (Int.cast : ℤ → ℝ)) (SymplecticGroup.mem_iff.mp γ.2)
  simpa [aux_sym_2041, Matrix.map_mul_intCast, transpose_map, aux_sym_5952] using h

private theorem aux_eq_lem_7322 (γ : aux_sym_5458 g) : aux_sym_2041 ℝ γ⁻¹ * aux_sym_2041 ℝ γ = 1 := by
  simp only [aux_sym_2041]
  rw [← Matrix.map_mul_intCast, ← Submonoid.coe_mul, inv_mul_cancel]
  simp

private theorem of_matrix_lem_342 (A C T : AuxNs196 g ℝ) (hCA : C * A = 1)
    (hA : Aᵀ * Matrix.J (Fin g) ℝ * A = Matrix.J (Fin g) ℝ)
    (hC : C * Matrix.J (Fin g) ℝ * Cᵀ = Matrix.J (Fin g) ℝ) :
    (A ⊗ₖ Cᵀ)ᵀ * (matrixDef_277 (A * T * C) ⊗ₖ (matrixDef_49 (A * T * C))ᵀ) * (A ⊗ₖ Cᵀ) =
      matrixDef_277 T ⊗ₖ (matrixDef_49 T)ᵀ := by
  rw [← kroneckerMap_transpose, transpose_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul]
  congr 1
  · simp only [matrixDef_277, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    rw [show Aᵀ * (Matrix.J (Fin g) ℝ * (A * T * C)) * A =
        Aᵀ * Matrix.J (Fin g) ℝ * A * T * (C * A) by simp only [Matrix.mul_assoc], hA, hCA,
      Matrix.mul_one]
  · rw [show C * (matrixDef_49 (A * T * C))ᵀ * Cᵀ = (C * matrixDef_49 (A * T * C) * Cᵀ)ᵀ by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]]
    congr 1
    simp only [matrixDef_49, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    rw [show C * (A * T * C * Matrix.J (Fin g) ℝ) * Cᵀ =
        C * A * T * (C * Matrix.J (Fin g) ℝ * Cᵀ) by simp only [Matrix.mul_assoc], hCA, hC,
      Matrix.one_mul]

private theorem aux_eq_lem_12738 (γ : aux_sym_5458 g) (T : AuxNs196 g ℝ) :
    ((matrixDef_294 g γ).map (Int.cast : ℤ → ℝ))ᵀ * mvpolyMatrixDef_2 mvpolyDef_197 (auxDef_13176 ℝ γ T) *
      (matrixDef_294 g γ).map (Int.cast : ℤ → ℝ) = mvpolyMatrixDef_2 mvpolyDef_197 T := by
  rw [aux_eq_lem_9199, aux_eq_lem_14848, aux_eq_lem_14848]
  exact of_matrix_lem_342 _ _ T (aux_eq_lem_7322 γ) (SymplecticGroup.mem_iff'.mp (aux_mem_lem_669 γ))
    (SymplecticGroup.mem_iff.mp (aux_mem_lem_669 γ⁻¹))

private theorem of_deriv_lem_7 (F : complexDef_360 g → AuxNs196 g ℝ) (v w : complexDef_360 g)
    (hF : ∀ a b, DifferentiableAt ℝ (fun y => F y a b) v) :
    aux_sym_1133 ℝ (fun y => matrixDef_277 (F y) ⊗ₖ (matrixDef_49 (F y))ᵀ) v w =
      matrixDef_277 (aux_sym_1133 ℝ F v w) ⊗ₖ (matrixDef_49 (F v))ᵀ + matrixDef_277 (F v) ⊗ₖ (matrixDef_49 (aux_sym_1133 ℝ F v w))ᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [aux_sym_1133, of_apply, kroneckerMap_apply, transpose_apply, matrixDef_277, matrixDef_49,
    Matrix.neg_apply, Matrix.mul_apply, Matrix.add_apply]
  have h1 : HasFDerivAt (fun y => -∑ m, Matrix.J (Fin g) ℝ i m * F y m k)
      (-∑ m, Matrix.J (Fin g) ℝ i m • fderiv ℝ (fun y => F y m k) v) v :=
    (HasFDerivAt.fun_sum fun m _ => (hF m k).hasFDerivAt.const_mul (Matrix.J (Fin g) ℝ i m)).neg
  have h2 : HasFDerivAt (fun y => -∑ m, F y l m * Matrix.J (Fin g) ℝ m j)
      (-∑ m, Matrix.J (Fin g) ℝ m j • fderiv ℝ (fun y => F y l m) v) v :=
    (HasFDerivAt.fun_sum fun m _ => (hF l m).hasFDerivAt.mul_const (Matrix.J (Fin g) ℝ m j)).neg
  rw [HasFDerivAt.fderiv (f := fun y => (-∑ m, Matrix.J (Fin g) ℝ i m * F y m k) *
    -∑ m, F y l m * Matrix.J (Fin g) ℝ m j) (h1.mul h2)]
  simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_eq_mul]
  simp only [mul_comm]
  ring

private theorem aux_lem_9272 (T D : AuxNs196 g ℝ) (hsq : T * T = -1) (hD : D * T + T * D = 0) :
    matrixDef_277 D ⊗ₖ (matrixDef_49 T)ᵀ + matrixDef_277 T ⊗ₖ (matrixDef_49 D)ᵀ =
      matrixDef_277 T ⊗ₖ (matrixDef_49 T)ᵀ * matrixLinearMapRingHomDef_14 g (-(T * D)) := by
  have h_step_21151 : matrixDef_277 T * -(T * D) = matrixDef_277 D := by
    simp only [matrixDef_277, neg_mul_neg, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T T D, hsq, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg]
  have h_step_41128 : -(T * D) * matrixDef_49 T = -matrixDef_49 D := by
    have h_step_24382 : D * T = -(T * D) := eq_neg_of_add_eq_zero_left hD
    simp only [matrixDef_49, neg_mul_neg, neg_neg]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D T, h_step_24382, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc T (T * D), ← Matrix.mul_assoc T T D, hsq, Matrix.neg_mul, Matrix.one_mul,
      Matrix.neg_mul, neg_neg]
  simp only [matrixLinearMapRingHomDef_14, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_sub, ← mul_kronecker_mul,
    Matrix.mul_one]
  rw [h_step_21151, ← transpose_mul, h_step_41128]
  ext a b
  simp [kroneckerMap_apply]

theorem aux_lem_19581 : auxDef_14005 := by
  intro _ hJ1 _ aux_sym_9446 aux_sym_10873 g
  refine ⟨{ ρ := matrixDef_294 g, aux_sym_9310 := matrixLinearMapRingHomDef_14 g, Hp := mvpolyDef_197, pos := ?_, inv := ?_, aux_sym_1508 := ?_ },
    aux_eq_lem_11889, aux_eq_lem_5948⟩
  · intro v aux_sym_6589
    rw [aux_eq_lem_14848]
    exact aux_lem_9690 _ (hJ1 g (sym v) aux_sym_6589).2.1
  · intro γ v aux_sym_6589
    rw [((aux_sym_9446 g).2.2 γ).2 v aux_sym_6589]
    exact aux_eq_lem_12738 γ (aux_sym_10930 v)
  · intro v aux_sym_6589 w
    obtain ⟨hI, hpp⟩ := aux_sym_10873 g v aux_sym_6589 w
    have hsq : aux_sym_10930 v * aux_sym_10930 v = -1 := (hJ1 g (sym v) aux_sym_6589).2.1.1
    have hD : aux_sym_1133 ℝ aux_sym_10930 v w * aux_sym_10930 v + aux_sym_10930 v * aux_sym_1133 ℝ aux_sym_10930 v w = 0 := by
      simpa [pp, LinearMap.mem_ker] using hpp
    have hdiff : ∀ a b, DifferentiableAt ℝ (fun y => aux_sym_10930 y a b) v := fun a b =>
      ((aux_sym_9446 g).2.1 a b v aux_sym_6589).differentiableAt
    simp_rw [aux_eq_lem_14848]
    rw [of_deriv_lem_7 aux_sym_10930 v w hdiff, hI]
    exact aux_lem_9272 _ _ hsq hD

end aux_sym_9078.aux_sym_5475
