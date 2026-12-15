import Proofs.MatrixLinear.MatrixLinearNs1270Matrix2
import Proofs.MatrixLinear.MatrixLinearNs1270MatrixLinearNs2716

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix Complex MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000
open scoped Kronecker
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def polynomialRingsDef_562 {R : Type} (Y : Matrix ι ι R) : Matrix (ι × ι) Unit R := Matrix.of fun p _ => Y p.1 p.2
theorem matrix_eq_lem_488 {R : Type} [CommRing R] (X Y : Matrix ι ι R) : (X ⊗ₖ (1 : Matrix ι ι R)) * polynomialRingsDef_562 Y = polynomialRingsDef_562 (X * Y) := by
  ext ⟨i, j⟩ u; simp [polynomialRingsDef_562, mul_apply, Fintype.sum_prod_type, one_apply]
omit [DecidableEq ι] in
theorem matrix_exists_lem_96 (X Y : Matrix ι ι ℚ) : ((polynomialRingsDef_562 Xᵀ)ᵀ * polynomialRingsDef_562 Y).trace = (X * Y).trace := by
  simp only [trace, diag, polynomialRingsDef_562, mul_apply, Fintype.sum_prod_type_right, transpose_apply, of_apply, Fintype.sum_unique]
theorem core_arithmetic_ne_zero_lem_632 (O : Subring (Matrix ι ι ℤ)) {N : ℕ} (hN : 0 < N) (h : ∀ x, N • x ∈ O) :
    ∃ (n : ℕ) (B : Matrix (ι × ι) (Fin n) ℚ) (B' : Matrix (Fin n) (ι × ι) ℚ), MatrixLinearNs2716 B ∧ B * B' = 1 ∧ B' * B = 1 ∧
      (∀ w ∈ O, MatrixLinearNs2716 (B' * (matrixMatrixDef_208 w ⊗ₖ (1 : Matrix ι ι ℚ)) * B)) ∧
      (∀ z : Matrix (Fin n) Unit ℚ, MatrixLinearNs2716 z → ∃ w ∈ O, B * z = polynomialRingsDef_562 (matrixMatrixDef_208 w)) ∧ MatrixLinearNs2716 (B' * polynomialRingsDef_562 1) := by
  let cur : (ι × ι → ℤ) →ₗ[ℤ] Matrix ι ι ℤ :=
    { toFun x := Matrix.of fun i j => x (i, j), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  obtain ⟨n, B, C, a, b, m⟩ := polynomial_rings_ne_zero_of_matrix_abs_lem ((AddSubgroup.toIntSubmodule O.toAddSubgroup).comap cur) N fun x => h (cur x)
  replace m : ∀ x, cur x ∈ O ↔ ∃ y, B *ᵥ y = x := m
  have MatrixLinearNs996 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have b' : ((N : ℚ)⁻¹ • matrixMatrixDef_208 C) * matrixMatrixDef_208 B = 1 := by
    rw [Matrix.smul_mul, ← matrix_eq_lem_2654, b, matrix_eq_lem_1084, matrix_eq_lem_88, inv_smul_smul₀ MatrixLinearNs996]
  have key : ∀ (μ : Type) (X : Matrix (ι × ι) μ ℤ), (∀ j, cur (fun p => X p j) ∈ O) → MatrixLinearNs2716 (((N : ℚ)⁻¹ • matrixMatrixDef_208 C) * matrixMatrixDef_208 X) :=
    fun μ X hX => by
      choose y hy using fun j => (m _).1 (hX j)
      have : X = B * (Matrix.of y)ᵀ := by ext p j; exact (congrFun (hy j) p).symm
      rw [this, matrix_eq_lem_2654, ← Matrix.mul_assoc, b', Matrix.one_mul]; exact matrix_exists_lem_32 _
  refine ⟨n, matrixMatrixDef_208 B, (N : ℚ)⁻¹ • matrixMatrixDef_208 C, matrix_exists_lem_32 _, ?_, b', fun w hw => ?_, fun z hz => ?_, ?_⟩
  · rw [Matrix.mul_smul, ← matrix_eq_lem_2654, a, matrix_eq_lem_1084, matrix_eq_lem_88, inv_smul_smul₀ MatrixLinearNs996]
  · have : matrixMatrixDef_208 w ⊗ₖ (1 : Matrix ι ι ℚ) = matrixMatrixDef_208 (w ⊗ₖ (1 : Matrix ι ι ℤ)) := by ext p q; simp [matrixMatrixDef_208, one_apply]
    rw [this, Matrix.mul_assoc, ← matrix_eq_lem_2654]
    refine key _ _ fun j => ?_
    have e : cur (fun p => ((w ⊗ₖ (1 : Matrix ι ι ℤ)) * B) p j) = w * cur fun         p => B p j := by
      ext r s; exact congrFun (congrFun (matrix_eq_lem_488 w (cur fun p => B p j)) (r, s))      ()
    rw [e]
    exact O.mul_mem hw ((m _).2 ⟨Pi.single j 1, by ext p; simp⟩)
  · obtain ⟨z, rfl⟩ := hz.ex
    exact ⟨_, (m _).2 ⟨fun i => z i (), rfl⟩, by rw [← matrix_eq_lem_2654]; rfl⟩
  · rw [← matrix_eq_lem_88]; exact key Unit (polynomialRingsDef_562 1) fun _ => O.one_mem

theorem matrix_eq_lem_2884 {G : ℕ} (f : artinGaloisDef_1040 G ≃ ι) {Q : Matrix ι (artinGaloisDef_1040 G) ℚ} {Q' : Matrix (artinGaloisDef_1040 G) ι ℚ} (h2 : Q' * Q = 1) {Ω : Matrix ι ι ℚ}
    (h_step_hyp_61992 : Ω.submatrix f f = J (Fin G) ℚ) (h : Qᵀ * Ω * Q = J (Fin G) ℚ) :
    ∃ α ∈ symplecticGroup (Fin G) ℚ, ∀ X : Matrix ι ι ℚ, α * X.submatrix f f * α⁻¹ = Q' * X * Q := by
  have a : Q'.submatrix id f * Q.submatrix f id = 1 := by rw [submatrix_mul_equiv, h2]; rfl
  have b : (Q.submatrix f id)ᵀ * J (Fin G) ℚ * Q.submatrix f id = J (Fin G) ℚ := by
    nth_rw 1 [← h_step_hyp_61992]
    rw [transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, h]; rfl
  refine ⟨Q'.submatrix id f, SymplecticGroup.mem_iff'.2 ?_, fun X => ?_⟩
  · nth_rw 1 [← b]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, mul_eq_one_comm.1 a, transpose_one, one_mul, mul_one]
  · rw [inv_eq_right_inv a, submatrix_mul_equiv, submatrix_mul_equiv]; rfl
end
variable {g : ℕ}
abbrev CoreArithmeticNs2718 (g : ℕ) := artinGaloisDef_1040 g × MonoAbsStruct
abbrev CoreArithmeticNs4008 (g : ℕ) := Fintype.card (Fin g × CoreArithmeticNs2718 g)
def tensor_liouville_eq_lem (g : ℕ) : Fin (CoreArithmeticNs4008 g) ≃ Fin g × CoreArithmeticNs2718 g := (Fintype.equivFin _).symm

theorem artin_galois_prop_lem_1194 (O : Subring (AbelianHeightsNs14 g ℤ)) {N : ℕ} (hN : 0 < N) (h : ∀ x, N • x ∈ O) :
    ∃ α ∈ symplecticGroup (Fin (CoreArithmeticNs4008 g)) ℚ,
      (∀ w ∈ O, J (Fin g) ℤ * wᵀ * -J (Fin g) ℤ ∈ O → MatrixLinearNs2716 (α * matrixDef_2 (complexAnalyticDef_42 (tensor_liouville_eq_lem g)) ℚ (combinatoricsGraphDef_32 w) * α⁻¹)) ∧
      (∀ Y, MatrixLinearNs2716 (α * matrixDef_2 (complexAnalyticDef_42 (tensor_liouville_eq_lem g)) ℚ Y * α⁻¹) → ∃ w ∈ O, combinatoricsGraphDef_32 w = Y) ∧
      ∀ A : AbelianHeightsNs14 g ℤ, ∃ A' : AbelianHeightsNs14 (CoreArithmeticNs4008 g) ℤ, ∀ Y, (combinatoricsGraphDef_32 A' * (α * matrixDef_2 (complexAnalyticDef_42 (tensor_liouville_eq_lem g)) ℚ Y * α⁻¹)).trace = (combinatoricsGraphDef_32 A * Y).trace := by
  obtain ⟨n, B, B', z, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := core_arithmetic_ne_zero_lem_632 O hN h
  have val_fld_2500 : ∀ {μ : Type} (X : Matrix (artinGaloisDef_1040 g × artinGaloisDef_1040 g) μ ℚ), B * (B' * X) = X := fun X => by
    rw [← Matrix.mul_assoc, mvpoly_poly_eq_lem_1986, Matrix.one_mul]
  obtain ⟨y₀, core_arithmetic_le_lem_4402, h_eq_hyp_6982⟩ : ∃ y₀ : Matrix (Fin n) Unit ℚ, MatrixLinearNs2716 y₀ ∧ B * y₀ = polynomialRingsDef_562 (1 : AbelianHeightsNs14 g ℚ) := ⟨_, core_arithmetic_le_lem_4402, val_fld_2500 _⟩
  have val_fld_2352 : ∀ {μ : Type} (X : Matrix (artinGaloisDef_1040 g × artinGaloisDef_1040 g) μ ℚ), B'ᵀ * (Bᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← transpose_mul, mvpoly_poly_eq_lem_1986, transpose_one, Matrix.one_mul]
  have km : ∀ {μ : Type} (X Y : AbelianHeightsNs14 g ℚ) (Z : Matrix (artinGaloisDef_1040 g × artinGaloisDef_1040 g) μ ℚ), (X ⊗ₖ (1 : AbelianHeightsNs14 g ℚ)) * ((Y ⊗ₖ (1 : AbelianHeightsNs14 g ℚ)) * Z) =
      ((X * Y) ⊗ₖ (1 : AbelianHeightsNs14 g ℚ)) * Z := fun X Y Z => by rw [← Matrix.mul_assoc, ← mul_kronecker_mul, mul_one]
  obtain ⟨G, Q, Q', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, p, i, zp, core_arithmetic_eq_of_matrix_lem_184, polynomial_rings_eq_lem_2634, -⟩ := matrix_linear_eq_zero_of_mvpoly_poly_lem_66 (Bᵀ * (J (Fin g) ℚ ⊗ₖ (1 : AbelianHeightsNs14 g ℚ)) * B)
    (B' * ((-J (Fin g) ℚ) ⊗ₖ (1 : AbelianHeightsNs14 g ℚ)) * B'ᵀ) ((z.mvpoly_poly_eq_lem_4.mul ((show MatrixLinearNs2716 (J (Fin g) ℚ) by rw [← matrix_abs_lt_lem_38]; exact matrix_exists_lem_32 _).tensorKronecker matrix_eq_lem_1486)).mul z)
    (by
      have : (-J (Fin g) ℚ) ⊗ₖ (1 : AbelianHeightsNs14 g ℚ) = -(J (Fin g) ℚ ⊗ₖ (1 : AbelianHeightsNs14 g ℚ)) := by ext i j; simp
      rw [transpose_mul, transpose_mul, transpose_transpose, matrix_exists_lem_38, J_transpose, transpose_one, this, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc])
    (by simp only [Matrix.mul_assoc, val_fld_2352, km, neg_mul, J_squared, neg_neg, one_kronecker_one, Matrix.one_mul, polynomial_rings_eq_lem_4406])
  have r : ∀ (C : Matrix (Fin n) (artinGaloisDef_1040 g × artinGaloisDef_1040 g) ℚ) (R : Matrix (artinGaloisDef_1040 G) (Fin n × MonoAbsStruct) ℚ)
      (X : Matrix (artinGaloisDef_1040 g × artinGaloisDef_1040 g) (artinGaloisDef_1040 g × artinGaloisDef_1040 g) ℚ),
      R * (C ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) * (X ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) * ((B ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) * Q) =
        R * ((C * X * B) ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) * Q := fun C R X => by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc R, Matrix.mul_assoc R, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, mul_one]
  obtain rfl : G = CoreArithmeticNs4008 g := by
    have t1 := trace_mul_comm Q Q'
    have t2 := trace_mul_comm B B'
    rw [witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, trace_one, trace_one, Nat.cast_inj] at t1
    rw [mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, trace_one, trace_one, Nat.cast_inj] at t2
    simp only [CoreArithmeticNs4008, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at t1 t2 ⊢
    rw [← t2] at t1; nlinarith
  have d : ∀ Y : AbelianHeightsNs14 g ℚ, ((Y ⊗ₖ (1 : AbelianHeightsNs14 g ℚ)) ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)).submatrix
      ((complexAnalyticDef_42 (tensor_liouville_eq_lem g)).trans (Equiv.prodAssoc _ _ _).symm) ((complexAnalyticDef_42 (tensor_liouville_eq_lem g)).trans (Equiv.prodAssoc _ _ _).symm) =
        matrixDef_2 (complexAnalyticDef_42 (tensor_liouville_eq_lem g)) ℚ Y := fun Y => by
    rw [matrix_eq_lem_1230, ← one_kronecker_one (m := artinGaloisDef_1040 g) (n := MonoAbsStruct)]; ext a b; exact mul_assoc _ _ _
  obtain ⟨α, a1, a2⟩ := matrix_eq_lem_2884 ((complexAnalyticDef_42 (tensor_liouville_eq_lem g)).trans (Equiv.prodAssoc _ _ _).symm) (Q := (B ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) * Q)
    (Q' := Q' * (B' ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ))) (by
      have := r B' Q' 1
      rwa [one_kronecker_one, Matrix.mul_one, Matrix.mul_one, polynomial_rings_eq_lem_4406, one_kronecker_one, Matrix.mul_one, core_arithmetic_exists_lem_182] at this)
    ((d _).trans (matrix_linear_mem_lem_1696 _ _)) (by rw [transpose_mul, matrix_exists_lem_38, transpose_one, r, matrix_linear_ne_zero_lem_334])
  have a3 : ∀ Y, α * matrixDef_2 (complexAnalyticDef_42 (tensor_liouville_eq_lem g)) ℚ Y * α⁻¹ = Q' * ((B' * (Y ⊗ₖ (1 : AbelianHeightsNs14 g ℚ)) * B) ⊗ₖ (1 : Matrix MonoAbsStruct MonoAbsStruct ℚ)) * Q :=
    fun Y => by rw [← d, a2, r]
  have polynomial_rings_le_lem_1128 : ∀ Y : AbelianHeightsNs14 g ℚ, B * (p * (α * matrixDef_2 (complexAnalyticDef_42 (tensor_liouville_eq_lem g)) ℚ Y * α⁻¹) * i * y₀) = polynomialRingsDef_562 Y := fun Y => by
    rw [a3, polynomial_rings_eq_lem_2634]; simp only [Matrix.mul_assoc, val_fld_2500, h_eq_hyp_6982, matrix_eq_lem_488, mul_one]
  refine ⟨α, a1, fun w abelianHeightsDef_260 complexAnalyticDef_38 => ?_, fun Y y => ?_, fun A => ?_⟩
  · rw [a3]
    refine core_arithmetic_exists_lem_1208 _ (polynomial_rings_eq_lem_3516 w abelianHeightsDef_260) ?_
    have := (polynomial_rings_eq_lem_3516 _ complexAnalyticDef_38).mvpoly_poly_eq_lem_4
    rw [matrix_eq_lem_2654, matrix_eq_lem_2654, matrix_eq_lem_1848, matrix_abs_lt_lem_38, show matrixMatrixDef_208 wᵀ = (combinatoricsGraphDef_32 w)ᵀ from rfl] at this
    simpa only [transpose_mul, matrix_exists_lem_38, transpose_one, transpose_neg, J_transpose, neg_neg, transpose_transpose,
      Matrix.mul_assoc, val_fld_2500, km] using this
  · obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := polynomial_rings_exists_lem_690 _ (((zp.mul y).mul core_arithmetic_eq_of_matrix_lem_184).mul core_arithmetic_le_lem_4402)
    rw [polynomial_rings_le_lem_1128] at complexAnalyticDef_38
    exact ⟨w, abelianHeightsDef_260, by ext a b; exact (congrFun (congrFun complexAnalyticDef_38 (a, b)) ()).symm⟩
  · have zmodZmodDef_140 : MatrixLinearNs2716 (polynomialRingsDef_562 (combinatoricsGraphDef_32 A)ᵀ)ᵀ := fun _ _ => matrix_exists_lem_32 A _ _
    obtain ⟨A', e⟩ := ((core_arithmetic_eq_of_matrix_lem_184.mul core_arithmetic_le_lem_4402).mul (zmodZmodDef_140.mul (z.mul zp))).ex
    refine ⟨A', fun Y => ?_⟩
    rw [← matrix_exists_lem_96 (combinatoricsGraphDef_32 A), ← polynomial_rings_le_lem_1128 Y, show combinatoricsGraphDef_32 A' = _ from e, Matrix.mul_assoc (i * _), trace_mul_comm]
    simp only [Matrix.mul_assoc]

end PureShimura.MatrixLinearNs1270
