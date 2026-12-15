import Proofs.MatrixLinear.CoreArithmeticNs170SubmoduleAbsMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs806.CoreArithmeticNs170
open Matrix Module PureShimura.L PureShimura.PolynomialRingsNs280
variable {D : PolynomialRingsNs280}

theorem matrix_eq_lem_1324 {m n k : ℕ} (A : CombinatoricsGraphNs978 m n ℤ) (B : CombinatoricsGraphNs978 n k ℤ) : matrixMatrixDef_106 (A * B) = matrixMatrixDef_106 A * matrixMatrixDef_106 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_eq_lem_362 {m n : ℕ} {A B : CombinatoricsGraphNs978 m n ℤ} (h : matrixMatrixDef_106 A = matrixMatrixDef_106 B) : A = B := Matrix.map_injective Int.cast_injective h
theorem core_arithmetic_eq_lem_19866 (x : IsPolynomialRingsEqPred490 D.n ℤ) : matrixMatrixDef_106 (ad D.L ℤ x) = ad D.L ℚ (submoduleDef_248 x) := matrix_eq_lem_2750 D.L (Int.castRingHom ℚ) x

theorem matrix_linear_mem_lem_14 : IsMatrixExistsPred68 := fun D D' β h => by
  have im : (submoduleMatrixMatrixDef_2 β).mulVec '' D.X = D'.X := (Set.image_subset_iff.2 h.2.2.2).antisymm (bij_subset_lem h).2
  refine ⟨im, fun M p => ?_⟩
  obtain ⟨β', i, i'⟩ := complex_analytic_prop_lem_94 h.1 h.2.1
  obtain ⟨d, A, -, q, a, -⟩ := core_arithmetic_exists_lem_184 β β
  obtain ⟨d', B, -, q', b, -⟩ := core_arithmetic_exists_lem_184 β' β'
  have o : ∀ {n : ℕ} (c : ℕ) (Z : CoreArithmeticNs1920 n ℤ), matrixMatrixDef_106 (1 + (c : ℤ) • Z) = 1 + (c : ℚ) • matrixMatrixDef_106 Z := fun c Z => by
    ext i j; simp [one_apply, -zsmul_eq_mul, -natCast_zsmul]
  have k : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * (d * d')), ∃ G : CoreArithmeticNs1920 D'.n ℤ, MatrixLinearNs774 M G 1 ∧ matrixMatrixDef_106 G = β * submoduleDef_162 γ * β' := fun γ g => by
    choose Z z using (((card_abs_eq_lem_4 D _).1 γ).1 g).2
    refine ⟨1 + (M : ℤ) • (A * of Z * B), fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl, ?_⟩
    have : submoduleDef_162 γ = matrixMatrixDef_106 (1 + ((M * (d * d') : ℕ) : ℤ) • of Z) := congrArg matrixMatrixDef_106 (eq_add_of_sub_eq' (Matrix.ext z))
    rw [this, o, o, matrix_eq_lem_1324, matrix_eq_lem_1324, a, b]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, i, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul,
      mul_comm (d : ℚ)]
  refine ⟨_, Nat.mul_pos p (Nat.mul_pos q q'), Dvd.intro _ rfl, fun γ g => ?_⟩
  obtain ⟨G, c, f⟩ := k γ g
  obtain ⟨G', -, f'⟩ := k _ (inv_mem g)
  have s : matrixMatrixDef_106 G * β = β * submoduleDef_162 γ := by rw [f, Matrix.mul_assoc, i', Matrix.mul_one]
  have gg : G * G' = 1 := matrix_eq_lem_362 (by
    rw [matrix_eq_lem_1324, f', ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_assoc β, show submoduleDef_162 γ * submoduleDef_162 γ⁻¹ = 1 from (matrix_linear_eq_lem_8980 γ).1,
      Matrix.mul_one, i]
    exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  have artinGaloisDef_260 := (((card_abs_eq_lem_4 D _).1 γ).1 g).1
  refine ⟨⟨G, G', gg, mul_eq_one_comm.1 gg⟩, ((card_abs_eq_lem_4 D' M).1 _).2 ⟨⟨fun x => matrix_eq_lem_362 ?_, ?_⟩, c⟩, s⟩
  · rw [matrix_eq_lem_1324, matrix_eq_lem_1324, core_arithmetic_eq_lem_19866, core_arithmetic_eq_lem_19866, matrix_linear_eq_of_matrix_lem_974, f]
    exact combinatorics_graph_le_lem_412 (matrix_linear_eq_lem_14086 h.2.2.1 i i') (combinatorics_graph_le_lem_412 ((card_abs_eq_lem_4 D M).2 γ artinGaloisDef_260).2.2.1 h.2.2.1) _
  · refine (congrArg _ im.symm).trans (.trans ?_ ((congrArg _ artinGaloisDef_260.2).trans im))
    rw [Set.image_image, Set.image_image, ← WittSubspaceNs26.matrix_linear_eq_lem_8040, ← WittSubspaceNs26.matrix_linear_eq_lem_8040]
    refine Set.image_congr fun x _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, ← s]; rfl

end PureShimura.MatrixLinearNs806.CoreArithmeticNs170
