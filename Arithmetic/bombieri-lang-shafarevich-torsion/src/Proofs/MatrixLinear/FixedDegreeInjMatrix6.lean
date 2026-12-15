import Proofs.WittSubspace.FixedDegreeDefsMatrixMatrix194

noncomputable section
namespace Arithmetic2.FixedDegree
namespace MatrixLinearNs336

variable {F : Type} [Field F] {s r : ℕ}

theorem inj_prop_of_matrix_lem_6 (x : Fin s ⊕ Fin r → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (hx : ∀ l, x l ≠ 0)
    (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0) :
    Function.Injective (matrixMatrixDef_194 x V).mulVec := by
  intro a b h
  funext j
  have h' := congrFun h (.inl j)
  simp only [Matrix.mulVec, dotProduct, matrixMatrixDef_194, hV, ite_div, one_div, zero_div, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
  exact mul_left_cancel₀ (inv_ne_zero (hx _)) h'

theorem matrix_eq_lem_92 (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    (C : Matrix (Fin s) (Fin s) F) (a : Fin s) (l : Fin s ⊕ Fin r) :
    Matrix.vecMul (fun b => C b a) V l / x l = (matrixMatrixDef_194 x V * C) l a := by
  simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, matrixMatrixDef_194, Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by ring

end MatrixLinearNs336

open MatrixLinearNs336 in
theorem matrix_linear_eq_lem_10180 : MatrixLinearNs336 := by
  intro artin_galois_exists_of_submodule_matrix_lem F _ _ k s r x V Φ S J _ hx hV h_step_hyp_57816 hns
  obtain ⟨C, L, hC, hmono, supp_coeff_le_of_mvpoly_poly_lem_80, hsum, h_eq_hyp_6964⟩ := artin_galois_exists_of_submodule_matrix_lem F (Fin s ⊕ Fin r) s (matrixMatrixDef_194 x V) Φ S
    (inj_prop_of_matrix_lem_6 x V hx hV) fun w => ⟨(h_step_hyp_57816 w).1, (h_step_hyp_57816 w).2.1, (h_step_hyp_57816 w).2.2.1⟩
  refine ⟨matrixMatrixDef_194 x V * C, L, ⟨⟨C, hC, rfl⟩, hmono, supp_coeff_le_of_mvpoly_poly_lem_80, hsum, h_eq_hyp_6964⟩, fun a => ?_⟩
  by_contra hle
  replace hle := not_lt.mp hle
  refine hns ⟨fun b => C b a, fun h0 => hC (Matrix.det_eq_zero_of_column_eq_zero a
    fun b => congrFun h0 b), fun w => (h_step_hyp_57816 w).2.2.2 _ fun l => ?_, fun w l => ?_⟩
  · have h_eq_hyp_9734 : (fun l => Matrix.vecMul (fun b => C b a) V l / x l) =
        fun l => (matrixMatrixDef_194 x V * C) l a := funext (matrix_eq_lem_92 x V C a)
    rw [h_eq_hyp_9734]
    exact (supp_coeff_le_of_mvpoly_poly_lem_80 l a).1 w
  · rw [matrix_eq_lem_92]
    exact ((supp_coeff_le_of_mvpoly_poly_lem_80 l a).2 w).trans (Real.exp_le_exp.mpr hle)

end Arithmetic2.FixedDegree
