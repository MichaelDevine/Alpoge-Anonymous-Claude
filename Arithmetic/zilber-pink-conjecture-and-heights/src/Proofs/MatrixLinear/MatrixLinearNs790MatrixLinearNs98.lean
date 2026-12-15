import Proofs.MatrixLinear.MatrixLinearNs790Matrix170

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs790
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def MatrixLinearNs98 {R : Type} [CommRing R] (P : Matrix (ι × ι) (ι × ι) R) : Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun x := of fun i j => (P *ᵥ polynomialRingsDef_562 x) (i, j)
  map_add' x y := by
    ext i j
    exact congrFun (mulVec_add P (polynomialRingsDef_562 x) (polynomialRingsDef_562 y)) (i, j)
  map_smul' c x := by
    ext i j
    exact congrFun (mulVec_smul P c (polynomialRingsDef_562 x)) (i, j)

omit [DecidableEq ι] in
theorem matrix_eq_lem_1184 (P : Matrix (ι × ι) (ι × ι) ℚ) (x : Matrix ι ι ℚ) : polynomialRingsDef_562 (submoduleMatrixMatrixDef_2 (MatrixLinearNs98 P x)) = submoduleMatrixMatrixDef_2 P *ᵥ polynomialRingsDef_562 (submoduleMatrixMatrixDef_2 x) := by
  ext p
  simp [polynomialRingsDef_562, submoduleMatrixMatrixDef_2, MatrixLinearNs98, mulVec, dotProduct]

omit [DecidableEq ι] in
theorem matrix_eq_lem_1994 (P : Matrix (ι × ι) (ι × ι) ℤ) (x : Matrix ι ι ℤ) : matrixMatrixDef_106 (MatrixLinearNs98 P x) = MatrixLinearNs98 (matrixMatrixDef_106 P) (matrixMatrixDef_106 x) := by
  ext i j
  simp [polynomialRingsDef_562, matrixMatrixDef_106, MatrixLinearNs98, mulVec, dotProduct]

omit [DecidableEq ι] in
theorem artin_galois_eq_of_mvpoly_poly_lem_38 (c : ℚ) (P : Matrix (ι × ι) (ι × ι) ℚ) (x : Matrix ι ι ℚ) : MatrixLinearNs98 (c • P) x = c • MatrixLinearNs98 P x := by
  ext i j
  exact congrFun (smul_mulVec c P (polynomialRingsDef_562 x)) (i, j)

omit [DecidableEq ι] in
theorem core_arithmetic_exists_lem_770 (x : Matrix ι ι ℚ) : ∃ (e : ℕ) (z : Matrix ι ι ℤ), 0 < e ∧ (e : ℚ) • x = matrixMatrixDef_106 z := by
  classical
  have h : ∀ i j, ∃ z : ℤ, ((∏ p : ι × ι, (x p.1 p.2).den : ℕ) : ℚ) * x i j = z := fun i j => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun p : ι × ι => (x p.1 p.2).den) (Finset.mem_univ (i, j))
    refine ⟨m * (x i j).num, ?_⟩
    rw [hm]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  choose z hz using h
  exact ⟨_, of z, Finset.prod_pos fun p _ => Rat.den_pos _, Matrix.ext hz⟩

def matrixLinearDef_486 {R : Type} (P : Matrix (ι × ι) (ι × ι) R) (j' j : ι) : Matrix ι ι R := of fun i' i => P (i', j') (i, j)

omit [DecidableEq ι] in
theorem sum_eq_of_matrix_lem_248 (P : Matrix (ι × ι) (ι × ι) ℤ) (x : Matrix ι ι ℤ) (i' j' : ι) :
    MatrixLinearNs98 P x i' j' = ∑ j, (matrixLinearDef_486 P j' j * x) i' j := by
  simp only [MatrixLinearNs98, matrixLinearDef_486, polynomialRingsDef_562, mulVec, dotProduct, mul_apply, Fintype.sum_prod_type, LinearMap.coe_mk, AddHom.coe_mk,
    of_apply]
  exact Finset.sum_comm

theorem matrix_linear_eq_of_matrix_lem_542 {J : Matrix ι ι ℝ} {P : Matrix (ι × ι) (ι × ι) ℝ} (h : IsMvpolyPolyCardExistsPred10 J * P = P * IsMvpolyPolyCardExistsPred10 J) (j' j : ι) :
    J * matrixLinearDef_486 P j' j = matrixLinearDef_486 P j' j * J := by
  ext i' i
  simpa [IsMvpolyPolyCardExistsPred10, matrixLinearDef_486, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type] using congrFun (congrFun h (i', j')) (i, j)

theorem matrix_linear_eq_lem_662 (combinatorics_graph_eq_lem_3330 : CoreArithmeticNs3312) (r1 : ArtinGaloisNs1956) (e1 : CoreArithmeticNs3744) : CoreArithmeticNs2568 := by
  intro ι _ _
  obtain ⟨c, e1⟩ := e1 (ι × ι)
  refine ⟨c, fun E J X C matrix_linear_eq_of_mvpoly_poly_lem_274 hE MatrixLinearNs766 matrix_eq_zero_lem_168 env => ?_⟩
  obtain ⟨W, ⟨⟨abelianHeightsDef_260, complexAnalyticDef_38, -⟩, -⟩, h_step_hyp_40694⟩ := env.least
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := e1 _ _ W X ((combinatorics_graph_eq_lem_3330 ι E J 0).2.1 matrix_linear_eq_of_mvpoly_poly_lem_274) ((combinatorics_graph_eq_lem_3330 ι E J 0).2.2.1 hE) (fun p q => by
    rw [IsMvpolyPolyCardExistsPred10, blockDiagonal_apply]
    split_ifs
    exacts [matrix_eq_zero_lem_168 _ _, abs_zero.trans_le MatrixLinearNs766]) abelianHeightsDef_260 complexAnalyticDef_38
  obtain ⟨e, Q, e0, hQ⟩ := core_arithmetic_exists_lem_770 P
  have fix : ∀ x ∈ C, MatrixLinearNs98 P x = x := fun x hx => matrix_eq_lem_520 (Matrix.ext fun i j =>
    congrFun ((matrix_eq_lem_1184 P x).trans (p2 _ ((h_step_hyp_40694 _).2 (Submodule.subset_span ⟨x, hx, rfl⟩)))) (i, j))
  have int : ∀ z, (e : ℚ) • MatrixLinearNs98 P (matrixMatrixDef_106 z) = matrixMatrixDef_106 (MatrixLinearNs98 Q z) := fun z => by rw [matrix_eq_lem_1994, ← hQ, artin_galois_eq_of_mvpoly_poly_lem_38]
  refine ⟨MatrixLinearNs98 P, e, e0, fun x => ((r1 ι (Subalgebra.toSubmodule C)).2.1 _).1 ((h_step_hyp_40694 _).1 (matrix_eq_lem_1184 P x ▸ p1 _)), fix,
    fun x y => ?_, fun i j a b => ?_, fun z => ⟨_, int z⟩, fun N u hu => ?_⟩
  · have := core_arithmetic_ne_zero_lem_70 (polynomialRingsDef_562 (submoduleMatrixMatrixDef_2 x)) (polynomialRingsDef_562 (submoduleMatrixMatrixDef_2 y))
    rw [← matrix_eq_lem_1184, ← matrix_eq_lem_1184, matrix_linear_eq_of_matrix_lem_958 combinatorics_graph_eq_lem_3330, matrix_linear_eq_of_matrix_lem_958 combinatorics_graph_eq_lem_3330] at this
    exact_mod_cast this
  · convert core_arithmetic_iff_lem_736 (a, b) (i, j)
    simp [MatrixLinearNs98, polynomialRingsDef_562, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and]
  · have c1 : IsMvpolyPolyCardExistsPred10 J * submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 Q) = submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 Q) * IsMvpolyPolyCardExistsPred10 J := by
      have : submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 Q) = (e : ℝ) • submoduleMatrixMatrixDef_2 P := by
        rw [← hQ]
        ext p q
        simp [submoduleMatrixMatrixDef_2]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, show IsMvpolyPolyCardExistsPred10 J * submoduleMatrixMatrixDef_2 P = _ from matrix_linear_le_lem_512]
    have witt_subspace_eq_lem_336 : MatrixLinearNs98 Q 1 = (e : ℤ) • 1 := matrix_eq_lem_362 (by rw [← int, matrix_eq_lem_2158, matrix_eq_lem_350, fix 1 C.one_mem, Int.cast_natCast])
    have val_iff_lem_160 : ∀ i j, (e : ℤ) * N ∣ (MatrixLinearNs98 Q u - (e : ℤ) • u) i j := fun i j => by
      have : ((e : ℤ) • u) i j = ∑ l, (u * matrixLinearDef_486 Q j l) i l := by
        rw [show (e : ℤ) • u = u * MatrixLinearNs98 Q 1 by rw [witt_subspace_eq_lem_336, Matrix.mul_smul, mul_one], mul_apply]
        simp only [sum_eq_of_matrix_lem_248, Matrix.mul_one]
        simp only [mul_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [Matrix.sub_apply, sum_eq_of_matrix_lem_248, this, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun l _ => dvd_sub_comm.1 (hu (matrixLinearDef_486 Q j l) (matrix_linear_eq_of_matrix_lem_542 c1 j l) i l)
    choose m hm using val_iff_lem_160
    refine ⟨of m, smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) ?_⟩
    beta_reduce
    rw [int, ← Int.cast_natCast, ← matrix_eq_lem_2158]
    congr 1
    ext i j
    have := hm i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, of_apply, smul_eq_mul] at this ⊢
    linear_combination this

end MatrixLinearNs790
