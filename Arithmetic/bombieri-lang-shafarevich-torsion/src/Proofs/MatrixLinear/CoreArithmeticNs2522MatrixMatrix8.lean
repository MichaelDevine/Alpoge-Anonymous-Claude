import Proofs.CoreArithmetic.CoreArithmeticNs2488MatrixLinearNs1466
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixMatrix220

namespace CoreArithmeticNs2522

open Matrix CoreArithmeticNs2488

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {N : ℕ}

section
variable {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]

private def matrixMatrixDef_8 (M : Matrix ι ι (Matrix κ κ S)) : Matrix (κ × ι) (κ × ι) S := of fun p q => M p.2 q.2 p.1 q.1

omit [DecidableEq κ] [DecidableEq ι] in
private theorem matrix_bij_eq_lem_2 (M M' : Matrix ι ι (Matrix κ κ S)) : matrixMatrixDef_8 (M * M') = matrixMatrixDef_8 M * matrixMatrixDef_8 M' := by
  ext p q
  simp [matrixMatrixDef_8, mul_apply, Fintype.sum_prod_type_right, Matrix.sum_apply]

omit [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [CommRing S] in
private theorem matrix_bij_eq_lem : Function.Bijective (matrixMatrixDef_8 : Matrix ι ι (Matrix κ κ S) → _) :=
  ⟨fun _ _ e => by ext i k a b; exact congrFun₂ e (a, i) (b, k),
    fun T => ⟨of fun i k => of fun a b => T (a, i) (b, k), rfl⟩⟩

omit [Fintype κ] [DecidableEq κ] [Fintype ι] in
private theorem matrix_linear_eq_of_matrix_lem_1096 (A : Matrix κ κ S) :
    matrixMatrixDef_8 (diagonal fun _ : ι => A) = blockDiagonal fun _ => A := by
  ext p q
  simp only [matrixMatrixDef_8, of_apply, diagonal_apply, blockDiagonal_apply]
  split_ifs <;> rfl

private theorem matrix_linear_iff_of_matrix_lem_30 {T : Matrix κ κ ℤ} :
    T ∈ matrixMatrixDef_220 j ↔ j * T.map ((↑) : ℤ → ℝ) = T.map ((↑) : ℤ → ℝ) * j := by
  simp only [matrixMatrixDef_220, Subring.mem_comap, Subring.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  rfl

private theorem matrix_linear_iff_of_matrix_lem_28 {M : Matrix ι ι (Matrix κ κ ℤ)} :
    matrixMatrixDef_8 M ∈ matrixMatrixDef_220 (blockDiagonal fun _ : ι => j) ↔ ∀ i k, M i k ∈ matrixMatrixDef_220 j := by
  have e : (matrixMatrixDef_8 M).map ((↑) : ℤ → ℝ) = matrixMatrixDef_8 (M.map fun A => A.map (↑)) := rfl
  rw [matrix_linear_iff_of_matrix_lem_30, e, ← matrix_linear_eq_of_matrix_lem_1096, ← matrix_bij_eq_lem_2, ← matrix_bij_eq_lem_2, matrix_bij_eq_lem.1.eq_iff, ← ext_iff]
  simp only [diagonal_mul, mul_diagonal, map_apply, matrix_linear_iff_of_matrix_lem_30]

omit [DecidableEq κ] in
private theorem sum_eq_of_matrix_lem_86 {P : Matrix κ κ ℝ} (h : P.PosDef) : (blockDiagonal fun _ : ι => P).PosDef := by
  refine .of_dotProduct_mulVec_pos (isHermitian_blockDiagonal_iff.2 fun _ => h.1) fun x hx => ?_
  have e : star x ⬝ᵥ (blockDiagonal fun _ : ι => P) *ᵥ x =
      ∑ i, star (fun a => x (a, i)) ⬝ᵥ P *ᵥ fun a => x (a, i) := by
    simp [dotProduct, mulVec, Fintype.sum_prod_type_right, blockDiagonal_apply]
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hx
  rw [e]
  exact Finset.sum_pos' (fun _ _ => h.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨p.2, Finset.mem_univ _, h.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p.1, hp⟩)⟩

private theorem MatrixLinearNs54.power_2 (h : MatrixLinearNs54 j E) :
    MatrixLinearNs54 (blockDiagonal fun _ : ι => j) (blockDiagonal fun _ : ι => E) where
  square := by
    rw [← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
    simp only [h.square]
    rfl
  alternating := by
    rw [blockDiagonal_transpose, ← blockDiagonal_neg]
    simp only [h.alternating]
    rfl
  positive := by
    rw [blockDiagonal_transpose, blockDiagonal_map _ _ Int.cast_zero, ← blockDiagonal_mul]
    exact sum_eq_of_matrix_lem_86 h.positive
  matrix_eq_fld := by
    rw [det_blockDiagonal]
    exact IsUnit.prod_univ_iff.2 fun _ => h.matrix_eq_fld

end

private theorem MatrixLinearNs54.matrix_linear_prop_of_matrix_det_lem_2 (h : MatrixLinearNs54 j E) {F Γ : Matrix κ κ ℤ} {d : ℕ} (hd : d ≠ 0)
    (hΓ : Γ ∈ matrixMatrixDef_220 j) (hF : IsUnit F.det) (alt : Fᵀ = -F) (e : d • F = Γᵀ * E * Γ) : MatrixLinearNs54 j F := by
  refine ⟨h.square, alt, ?_, hF⟩
  have diff_det_eq_of_matrix_lem_6 : Γ.det ≠ 0 := fun h0 => by
    have := congrArg det e
    rw [det_mul, h0, mul_zero, ← Nat.cast_smul_eq_nsmul ℤ, det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hd)) hF.ne_zero this
  have hinj : Function.Injective (Γ.map ((↑) : ℤ → ℝ)).mulVec := by
    refine mulVec_injective_of_det_ne_zero ?_
    rw [← Int.cast_det]
    exact Int.cast_ne_zero.2 diff_det_eq_of_matrix_lem_6
  have e' : (d : ℝ) • F.map ((↑) : ℤ → ℝ) = (Γ.map (↑))ᵀ * E.map (↑) * Γ.map (↑) := by
    ext a b
    have := congrArg (Int.cast : ℤ → ℝ) (congrFun₂ e a b)
    simpa [mul_apply] using this
  have hpos := (h.positive.conjTranspose_mul_mul_same hinj).smul (inv_pos.2 (Nat.cast_pos.2 hd.bot_lt : (0 : ℝ) < d))
  rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, matrix_linear_iff_of_matrix_lem_30.1 hΓ, transpose_mul,
    mul_assoc jᵀ, mul_assoc jᵀ, ← e', Matrix.mul_smul, inv_smul_smul₀ (Nat.cast_ne_zero.2 hd)] at hpos

theorem MatrixLinearNs2098.matrix_linear_prop_lem_2224 {ι : Type} [Fintype ι] [DecidableEq ι] (h : MatrixLinearNs54 j E) [StarRing (matrixMatrixDef_220 j)]
    (hs : ∀ x : matrixMatrixDef_220 j, E * (star x).1 = x.1ᵀ * E) (hN : MatrixLinearNs2098 (blockDiagonal fun _ : ι => j) N) :
    CoreArithmeticNs2442 (matrixMatrixDef_220 j) ι N := by
  intro q hq
  let Ψ : Matrix ι ι (matrixMatrixDef_220 j) → Matrix (κ × ι) (κ × ι) ℤ := fun x => matrixMatrixDef_8 (x.map (matrixMatrixDef_220 j).subtype)
  have hP : MatrixLinearNs54 (blockDiagonal fun _ : ι => j) (blockDiagonal fun _ : ι => E) := h.power_2
  set D : Matrix (κ × ι) (κ × ι) ℤ := blockDiagonal fun _ : ι => E with hD
  have hmul : ∀ x y, Ψ (x * y) = Ψ x * Ψ y := fun x y => by simp only [Ψ, Matrix.map_mul, matrix_bij_eq_lem_2]
  have matrix_linear_le_lem_796 : Ψ 1 = 1 := by
    simp only [Ψ, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (matrix_linear_eq_of_matrix_lem_1096 1).trans blockDiagonal_one
  have hmem : ∀ x, Ψ x ∈ matrixMatrixDef_220 (blockDiagonal fun _ : ι => j) := fun x => matrix_linear_iff_of_matrix_lem_28.2 fun i k => (x i k).2
  have h_eq_hyp_2502 : ∀ x, D * Ψ xᴴ = (Ψ x)ᵀ * D := fun x => by
    have e : (Ψ x)ᵀ = matrixMatrixDef_8 (of fun i k => (x k i).1ᵀ) := rfl
    rw [e, hD, ← matrix_linear_eq_of_matrix_lem_1096, ← matrix_bij_eq_lem_2, ← matrix_bij_eq_lem_2]
    congr 1
    ext1 i k
    rw [diagonal_mul, mul_diagonal]
    exact hs (x k i)
  obtain ⟨a, b, hab, U, hU, e⟩ := hN (fun k => D * Ψ (q k)) fun k => by
    obtain ⟨hu, hh, d, γ, hd, e⟩ := hq k
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    refine hP.matrix_linear_prop_of_matrix_det_lem_2 hd (hmem γ) ?_ ?_ ?_
    · rw [det_mul]
      refine hP.matrix_eq_fld.mul (IsUnit.of_mul_eq_one (Ψ y).det ?_)
      rw [← det_mul, ← hmul, hy, matrix_linear_le_lem_796, det_one]
    · rw [transpose_mul, hP.alternating, Matrix.mul_neg, ← h_eq_hyp_2502, hh]
    · rw [← h_eq_hyp_2502, mul_assoc, ← hmul, ← e, ← mul_smul_comm]
      rfl
  obtain ⟨M, rfl⟩ := matrix_bij_eq_lem.2 U
  let u : Matrix ι ι (matrixMatrixDef_220 j) := of fun i k => ⟨M i k, matrix_linear_iff_of_matrix_lem_28.1 hU i k⟩
  refine ⟨a, b, hab, u, ?_⟩
  rw [show matrixMatrixDef_8 M = Ψ u from rfl, ← mul_assoc, ← h_eq_hyp_2502, mul_assoc, mul_assoc, ← hmul, ← hmul,
    ((isUnit_iff_isUnit_det D).2 hP.matrix_eq_fld).mul_right_inj, ← mul_assoc] at e
  exact map_injective Subtype.val_injective (matrix_bij_eq_lem.1 e)

end CoreArithmeticNs2522
