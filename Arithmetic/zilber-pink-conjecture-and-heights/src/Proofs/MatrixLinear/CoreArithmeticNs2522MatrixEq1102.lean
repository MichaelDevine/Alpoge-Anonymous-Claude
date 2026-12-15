import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixMatrix124
import Proofs.MatrixLinear.KMatrixLinearEqPart3

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Y : Matrix ν ν ℝ}

theorem matrix_eq_lem_1102 (U W : GL ν ℤ) (Y : Matrix ν ν ℝ) : matrixMatrixDef_124 (U * W) Y = matrixMatrixDef_124 W (matrixMatrixDef_124 U Y) := by
  have h : ((U * W : GL ν ℤ) : Matrix ν ν ℤ).map ((↑) : ℤ → ℝ) =
      (U : Matrix ν ν ℤ).map (↑) * (W : Matrix ν ν ℤ).map (↑) := by
    rw [Units.val_mul]
    exact Matrix.map_mul (f := Int.castRingHom ℝ)
  simp only [matrixMatrixDef_124, h, transpose_mul, Matrix.mul_assoc]

theorem matrix_eq_lem_2222 (h : Y.PosDef) (U : GL ν ℤ) : (matrixMatrixDef_124 U Y).PosDef := by
  have hU : IsUnit ((U : Matrix ν ν ℤ).map ((↑) : ℤ → ℝ)) :=
    U.isUnit.map (Int.castRingHom ℝ).mapMatrix
  simpa [matrixMatrixDef_124, conjTranspose_eq_transpose_of_trivial] using
    h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hU)

private theorem matrix_linear_eq_of_matrix_lem_1396 (U : GL ν ℤ) (Y : Matrix ν ν ℝ) (i : ν) :
    matrixMatrixDef_124 U Y i i = (fun a => (U a i : ℝ)) ⬝ᵥ Y *ᵥ fun a => (U a i : ℝ) := by
  rw [matrixMatrixDef_124, Matrix.mul_assoc, Matrix.mul_apply]
  simp [dotProduct, mulVec, Matrix.mul_apply]

omit [DecidableEq ν] in
private theorem abs_le_lem_1888 (h : Y.PosDef) (R : ℝ) :
    {c : ν → ℤ | ((fun a => (c a : ℝ)) ⬝ᵥ Y *ᵥ fun a => (c a : ℝ)) ≤ R}.Finite := by
  obtain ⟨e, he, hY⟩ := abs_sum_le_of_matrix_lem h
  obtain ⟨N, hN⟩ := exists_nat_ge (R / e + 1)
  refine (Set.Finite.pi' fun _ : ν => Set.finite_Icc (-(N : ℤ)) N).subset fun c hc a => ?_
  have h1 : |(c a : ℝ)| ≤ ∑ i, |(c i : ℝ)| :=
    Finset.single_le_sum (f := fun i => |(c i : ℝ)|) (fun i _ => abs_nonneg _) (Finset.mem_univ a)
  have h2 : (∑ i, |(c i : ℝ)|) ^ 2 ≤ R / e := by
    rw [le_div_iff₀' he]
    exact (hY _).trans hc
  have h3 : |(c a : ℝ)| ≤ N := by nlinarith [sq_nonneg (∑ i, |(c i : ℝ)| - 1), sq_nonneg (∑ i, |(c i : ℝ)|)]
  exact abs_le.1 (by exact_mod_cast h3)

theorem matrix_linear_le_lem_2122 (h : Y.PosDef) (k : ν) :
    ∃ U : GL ν ℤ, ∀ (W : GL ν ℤ) i, matrixMatrixDef_124 U Y k k ≤ matrixMatrixDef_124 W Y i i := by
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : GL ν ℤ, U₀ = 1 := ⟨1, rfl⟩
  set q : (ν → ℤ) → ℝ := fun c => (fun a => (c a : ℝ)) ⬝ᵥ Y *ᵥ fun a => (c a : ℝ) with hq
  have hfin : {c | (∃ W : GL ν ℤ, c = fun a => W a k) ∧ q c ≤ q fun a => U₀ a k}.Finite :=
    (abs_le_lem_1888 h _).subset fun c hc => hc.2
  obtain ⟨c, ⟨⟨U, rfl⟩, hU⟩, artin_galois_exists_of_submodule_matrix_lem⟩ := Set.exists_min_image _ q hfin ⟨_, ⟨U₀, rfl⟩, le_rfl⟩
  refine ⟨U, fun W i => ?_⟩
  rw [matrix_linear_eq_of_matrix_lem_1396, matrix_linear_eq_of_matrix_lem_1396]
  change q (fun a => U a k) ≤ q fun a => W a i
  by_cases hW : q (fun a => W a i) ≤ q fun a => U₀ a k
  · refine artin_galois_exists_of_submodule_matrix_lem _ ⟨⟨W * GeneralLinearGroup.swap ℤ k i, funext fun a => ?_⟩, hW⟩
    exact (mul_swap_apply_left k i a (W : Matrix ν ν ℤ)).symm
  · exact hU.trans (not_le.1 hW).le

end CoreArithmeticNs2522
