import Proofs.MatrixLinear.RCardLeMatrix
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq
import Proofs.CoreArithmetic.LDerivEqCont
set_option autoImplicit false

noncomputable section
namespace PureShimura.R
open Matrix PureShimura.L
open MatrixLinearNs2372 (matrixMatrixDef_80 ConvexMeasureNs1494)
open scoped Kronecker
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {y z : IsPolynomialRingsEqPred490 n ℝ}

def IsArtinGaloisLtPred84 : Prop := ∀ n (L : MatrixMatrixSumStruct n), ∀ y ∈ matrix_linear_nonempty_lem_12 L, ∀ y' ∈ matrix_linear_nonempty_lem_12 L,
  ∃ Y, ∃ z ∈ matrix_linear_nonempty_lem_12 L, matrixDef_210 L z = matrixDef_210 L y ∧ y' = NormedSpace.exp (ad L ℝ Y) *ᵥ z
theorem matrix_linear_eventually_of_mvpoly_poly_lem (h : y ∈ matrix_linear_nonempty_lem_12 L) : {z ∈ matrix_linear_nonempty_lem_12 L | matrixDef_210 L z = matrixDef_210 L y}.Finite := by
  have sq : ∀ z, matrixDef_210 L z = matrixDef_210 L y → ad L ℝ z * ad L ℝ z = ad L ℝ y * ad L ℝ y := fun z e => by
    rw [← pow_two, ← pow_two]; exact smul_right_injective _ (two_ne_zero' ℝ) (add_left_cancel e)
  have q : ∀ v, matrixDef_210 L y *ᵥ v = v → v ⬝ᵥ (-(matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L y)) *ᵥ v = -(ad L ℝ v * ad L ℝ v).trace := fun v e => by
    rw [neg_mulVec, ← mulVec_mulVec, e, dotProduct_neg, matrix_linear_eq_lem_12614]
  refine matrix_linear_finite_of_matrix_lem (Q := -(matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L y)) h.2 (fun z p => (q z (p.2 ▸ matrix_eq_lem_2460)).trans (by rw [sq z p.2]))
    fun z p w r d => by_contra fun ne => ?_
  have mvpolyPolyIdealDef_138 := h.2.dotProduct_mulVec_pos (sub_ne_zero.2 ne)
  have e := q (z - w) (by rw [mulVec_sub, show matrixDef_210 L y *ᵥ z = z from p.2 ▸ matrix_eq_lem_2460, ← r.2, matrix_eq_lem_2460])
  have c0 : ad L ℝ z *ᵥ w = 0 := by
    have : ad L ℝ z ^ 3 *ᵥ w = 0 := by
      rw [pow_succ', pow_two, sq z p.2, ← sq w r.2, ← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_zero_lem_986, mulVec_zero, mulVec_zero]
    rwa [p.1.1, neg_mulVec, neg_eq_zero] at this
  have c1 := matrix_linear_eq_lem_4996 (L := L) z w
  rw [c0, sum_eq_zero_lem_176, eq_comm, sub_eq_zero] at c1
  have c2 := (sq w r.2).trans (sq z p.2).symm
  have matrix_linear_eq_lem_12938 := p.1.1
  have polynomial_rings_prop_lem_1164 := r.1.1
  rw [matrix_linear_eq_lem_7996] at e
  generalize ad L ℝ z = A, ad L ℝ w = B at *
  have combinatoricsGraphDef_634 : A * (A * B) = -B := by rw [← mul_assoc, ← c2, ← polynomial_rings_prop_lem_1164, pow_three']
  obtain ⟨k, -, hk⟩ := card_le_of_matrix_lem_4 (e := (2 : ℝ)⁻¹ • (A * B - A * A)) (by
    have combinatoricsGraphDef_290 : ∀ X, B * (A * X) = A * (B * X) := fun X => by rw [← mul_assoc, ← c1, mul_assoc]
    rw [pow_three] at matrix_linear_eq_lem_12938
    simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc, combinatoricsGraphDef_290, c2, ← c1, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, mul_neg]
    module)
  rw [mul_sub, sub_mul, sub_mul, c2, ← c1] at e
  simp only [trace_sub, trace_smul, smul_eq_mul] at e hk
  have linear_recurrence_eq_lem_476 : (0 : ℝ) < k := by have := mvpolyPolyIdealDef_138.trans_eq e; linarith
  have linear_recurrence_eq_lem_486 : (1 : ℝ) ≤ k := by exact_mod_cast linear_recurrence_eq_lem_476
  linarith
theorem core_arithmetic_mem_lem_570 {g g' : CoreArithmeticNs1920 n ℝ} (a : MatrixLinearNs2814 L g) (e : g * g' = 1) (h : y ∈ matrix_linear_nonempty_lem_12 L) (p : g *ᵥ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L z) {x} (hx : x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L y) :
    g *ᵥ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L z := by
  rw [matrix_linear_prop_of_mvpoly_poly_lem_2, connectedComponentIn_eq p]
  have s : g.mulVec '' matrix_linear_nonempty_lem_12 L ⊆ matrix_linear_nonempty_lem_12 L := by rintro _ ⟨v, m, rfl⟩; exact a.matrix_linear_nonempty_lem_12 e m
  exact connectedComponentIn_mono _ s
    (ContinuousOn.image_connectedComponentIn_subset (f := g.mulVec)
      g.mulVecLin.continuous_of_finiteDimensional.continuousOn h ⟨x, hx, rfl⟩)
theorem core_arithmetic_mem_lem_732 {g g' : CoreArithmeticNs1920 n ℝ} (a : MatrixLinearNs2814 L g) (e : g * g' = 1) (h : y ∈ matrix_linear_nonempty_lem_12 L) (p : g *ᵥ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L z) {x}
    (hx : x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L z) : g' *ᵥ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L y :=
  core_arithmetic_mem_lem_570 (a.core_arithmetic_eq_lem_90 e) (mul_eq_one_comm.1 e) (a.matrix_linear_nonempty_lem_12 e h)
    (by rw [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]; exact mem_connectedComponentIn h)
    (by rwa [matrix_linear_prop_of_mvpoly_poly_lem_2, ← connectedComponentIn_eq p])
variable (L) in
def MatrixLinearNs540 (R : Type) [CommRing R] : Matrix (Fin n) (Fin n × Fin n) R := of fun k p => (L.c p.1 k p.2 : R)
theorem matrix_iff_lem_24 {R : Type} [CommRing R] {g : CoreArithmeticNs1920 n R} : MatrixLinearNs2814 L g ↔ g * MatrixLinearNs540 L R = MatrixLinearNs540 L R * (g ⊗ₖ g) := by
  have e1 : ∀ i k j, (g * ad L R (Pi.single i 1)) k j = (g * MatrixLinearNs540 L R) k (i, j) := fun i k j => by
    simp [ad, MatrixLinearNs540, mul_apply, Pi.single_apply]
  have e2 : ∀ i k j, (ad L R (g *ᵥ Pi.single i 1) * g) k j = (MatrixLinearNs540 L R * (g ⊗ₖ g)) k (i, j) := fun i k j => by
    simp [ad, MatrixLinearNs540, mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc, mul_left_comm]
  refine ⟨fun h => by ext k ⟨i, j⟩; rw [← e1, h, e2], fun h x => ?_⟩
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (by ext k j; rw [e1, h, e2])
theorem artin_galois_eq_lem_9362 {g : CoreArithmeticNs1920 n ℤ} (h : MatrixLinearNs2814 L g) : MatrixLinearNs2814 L (matrixMatrixDef_80 g) := matrix_iff_lem_24.2 (by
  ext k p; simpa [mul_apply, MatrixLinearNs540, matrixMatrixDef_80] using congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun (matrix_iff_lem_24.1 h) k) p))
theorem idealDef_134 (h : y ∈ matrix_linear_nonempty_lem_12 L) : (matrixDef_210 L y)ᵀ * matrix_linear_mem_lem_2370 L ℝ = matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L y := by
  rw [← mul_one (_ * matrix_linear_mem_lem_2370 L ℝ), ← matrix_linear_eq_lem_4560 h.1, ← mul_assoc, (matrix_linear_eq_lem_8440 h.1).matrix_linear_mem_lem_2370 (matrix_linear_eq_lem_4560 h.1)]
theorem abs_exists_lem_520 (witt_subspace_eq_lem_2272 : MatrixLinearNs2372.MatrixLinearNs2454) (witt_subspace_le_lem_560 : MatrixLinearNs2372.MatrixLinearNs1934) (D : PolynomialRingsNs280) {c : ℝ} (hc : 0 < c) :
    {β | ∃ P y, D.PolynomialRingsNs6 P c y ∧ β = P⁻¹.1 * MatrixLinearNs540 D.L ℤ * (P.1 ⊗ₖ P.1)}.Finite := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  have tensorKronecker : matrixMatrixDef_80 (matrix_linear_mem_lem_2370 D.L ℤ) = matrix_linear_mem_lem_2370 D.L ℝ := by ext; simp [matrixMatrixDef_80, matrix_linear_mem_lem_2370]
  have IsCoreArithmeticLePred110 : ∀ A : CoreArithmeticNs1920 D.n ℤ, matrixMatrixDef_80 (A ⊗ₖ A) = matrixMatrixDef_80 A ⊗ₖ matrixMatrixDef_80 A := fun A => by ext; simp [matrixMatrixDef_80]
  obtain ⟨d, K', d0, hK⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d ≠ 0 ∧ (matrix_linear_mem_lem_2370 D.L ℝ ⊗ₖ matrix_linear_mem_lem_2370 D.L ℝ) * matrixMatrixDef_80 K' = (d : ℝ) • 1 :=
    ⟨(matrix_linear_mem_lem_2370 D.L ℤ ⊗ₖ matrix_linear_mem_lem_2370 D.L ℤ).det, adjugate (matrix_linear_mem_lem_2370 D.L ℤ ⊗ₖ matrix_linear_mem_lem_2370 D.L ℤ), by
      have : (matrix_linear_mem_lem_2370 D.L ℤ).det ≠ 0 := fun e => det_ne_zero_lem_14 (R := ℝ) D.mem (by rw [← tensorKronecker, matrixMatrixDef_80, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← tensorKronecker, ← IsCoreArithmeticLePred110, ← matrix_det_abs_exists_lem, mul_adjugate]
      generalize (matrix_linear_mem_lem_2370 D.L ℤ ⊗ₖ matrix_linear_mem_lem_2370 D.L ℤ).det = e
      ext a b; simp only [matrixMatrixDef_80, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp⟩
  obtain ⟨A, hA⟩ : ∃ A, A = fromBlocks 0 (-(K' * (MatrixLinearNs540 D.L ℤ)ᵀ * matrix_linear_mem_lem_2370 D.L ℤ)) (d • MatrixLinearNs540 D.L ℤ) 0 := ⟨_, rfl⟩
  obtain ⟨C, H⟩ := polynomialRingsDef_692 witt_subspace_le_lem_560 ((Fin D.n × Fin D.n) ⊕ Fin D.n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|(matrixMatrixDef_80 A * matrixMatrixDef_80 A).trace| + 1))
  refine (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).subset ?_
  rintro _ ⟨P, y, ⟨hy, χ, w⟩, rfl⟩ i j
  have p := WittSubspaceNs26.matrix_mem_lem_114 hy
  have complexAnalyticDef_38 := ((witt_subspace_eq_lem_2272 _ _ c _ χ hc w).2 _ χ w).1
  have complexAnalyticDef_128 := ((witt_subspace_eq_lem_2272 _ _ _ _ _ m0 ((witt_subspace_eq_lem_2272 _ Unit _ _ _ (pow_pos hc 2) complexAnalyticDef_38).1 _ m0 (min_le_right _ _))).2 _ χ
    ((witt_subspace_eq_lem_2272 _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have q : D.exp_norm_exists_lem_6 y = -((matrixDef_210 D.L y)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ) := by rw [idealDef_134 p]; rfl
  have IsMatrixSumEqPred2 : (D.exp_norm_exists_lem_6 y)ᵀ = D.exp_norm_exists_lem_6 y := (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hy).1
  have a1 : ((d : ℝ) • MatrixLinearNs540 D.L ℝ)ᵀ * D.exp_norm_exists_lem_6 y = (D.exp_norm_exists_lem_6 y ⊗ₖ D.exp_norm_exists_lem_6 y) * -(matrixMatrixDef_80 K' * (MatrixLinearNs540 D.L ℝ)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ) := by
    rw [q, show ∀ X : CoreArithmeticNs1920 D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (matrixMatrixDef_80 K'),
      hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (MatrixLinearNs540 D.L ℝ), ← matrix_iff_lem_24.1 (matrix_linear_eq_lem_8440 p.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have := (H (fromBlocks (D.exp_norm_exists_lem_6 y ⊗ₖ D.exp_norm_exists_lem_6 y) 0 0 (D.exp_norm_exists_lem_6 y)) A (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1)
    (fromBlocks (P⁻¹.1 ⊗ₖ P⁻¹.1) 0 0 P⁻¹.1) _ _ (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, Units.mul_inv,
        one_kronecker_one, fromBlocks_one]) (by
      rw [show matrixMatrixDef_80 (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1) = fromBlocks (matrixMatrixDef_80 P.1 ⊗ₖ matrixMatrixDef_80 P.1) 0 0 (matrixMatrixDef_80 P.1) by
        ext (a | a) (b | b) <;> simp [matrixMatrixDef_80]]
      simpa only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, mul_kronecker_mul, kroneckerMap_transpose, matrixMatrixDef_80] using complexAnalyticDef_128) (by
      have := (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hy).det_pos
      rw [det_fromBlocks_zero₂₁, det_kronecker]; positivity) (by
      have a2 := congrArg transpose a1
      rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, IsMatrixSumEqPred2, transpose_transpose] at a2
      rw [show matrixMatrixDef_80 A = fromBlocks 0 (-(matrixMatrixDef_80 K' * (MatrixLinearNs540 D.L ℝ)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ)) ((d : ℝ) • MatrixLinearNs540 D.L ℝ) 0 by
        rw [hA, ← tensorKronecker]; ext (a | a) (b | b) <;> simp [matrixMatrixDef_80, MatrixLinearNs540, mul_apply, -zsmul_eq_mul]]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (lt_add_one _).le) (.inr i) (.inl j)).trans hN
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact abs_le.1 ((le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this)

end PureShimura.R
