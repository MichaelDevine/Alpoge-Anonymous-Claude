import Proofs.PolynomialRings.CoreArithmeticNs2522CoreArithmeticNs2912
import Proofs.MatrixLinear.CoreArithmeticNs2522FinrankLe108

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix SchemesCurvesGaloisNs4

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {g q : ℕ} (F : SchemesCurvesNs684 A e g)

private theorem MatrixLinearNs2484.matrix_linear_eq_of_matrix_lem_298 {P : Matrix (Fin g) (ConvexMeasureNs60 g) ℂ} {j B C : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℝ} (h : MatrixLinearNs2484 P j)
    (e : P * B.map ((↑) : ℝ → ℂ) = P * C.map ((↑) : ℝ → ℂ)) : B = C := by
  ext u v
  exact congrFun (h.2.1 (a₁ := fun u => B u v) (a₂ := fun u => C u v) (funext fun i => congrFun₂ e i v)) u

private theorem matrix_linear_eq_of_matrix_lem_324 (B C : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℝ) :
    (B * C).map ((↑) : ℝ → ℂ) = B.map ((↑) : ℝ → ℂ) * C.map ((↑) : ℝ → ℂ) := Matrix.map_mul (f := Complex.ofRealHom)

private theorem matrix_linear_eq_of_matrix_lem_988 (B C : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) :
    (B * C).map ((↑) : ℤ → ℝ) = B.map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem matrix_linear_eq_of_matrix_lem_348 (C : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) :
    (C.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = C.map ((↑) : ℤ → ℂ) := by
  ext
  simp

private theorem mvpoly_poly_eq_lem_366 (C : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ) : (Cᵀ * -J (Fin g) ℤ * C).map ((↑) : ℤ → ℝ) =
    (C.map ((↑) : ℤ → ℝ))ᵀ * (-J (Fin g) ℤ).map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := by
  rw [matrix_linear_eq_of_matrix_lem_988, matrix_linear_eq_of_matrix_lem_988, transpose_map]

private theorem inj_prop_of_matrix_lem_24 {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ}
    (hP : N * (matrixMatrixDef_136 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y h => F.val_fld_1082.2.1 (by
  have cast (x : ConvexMeasureNs60 g → ℝ) : (C.map ((↑) : ℤ → ℂ) *ᵥ fun i => (x i : ℂ)) =
      fun i => ((C.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := funext fun i => by simp [mulVec, dotProduct]
  simp only [← hP, ← mulVec_mulVec, cast, h])

private theorem matrix_linear_exists_of_matrix_lem_6 {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ}
    (hP : N * (matrixMatrixDef_136 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    ∃ T, F.IsForm Ω N T (Cᵀ * -J (Fin g) ℤ * C) := by
  let T : (ConvexMeasureNs60 g → ℝ) ≃ₗ[ℝ] V (Fin g) := (LinearEquiv.ofInjectiveEndo (C.map ((↑) : ℤ → ℝ)).mulVecLin
    (inj_prop_of_matrix_lem_24 F hP)).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)
  have hT (x) : T x = ((C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inl, (C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inr) := rfl
  refine ⟨T, fun x => ?_, fun m => ⟨((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr), ?_⟩, fun x y => ?_⟩
  · rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, convex_measure_exists_lem_240]
    congr 3 <;> exact funext fun i => by simp [hT, artinGaloisDef_132, mulVec, dotProduct]
  · ext <;> simp [hT, polynomial_rings_ne_zero_of_matrix_abs_lem, mulVec, dotProduct]
  · rw [mvpoly_poly_eq_lem_366, Matrix.map_neg _ Int.cast_neg, show (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ from
      map_J _ (Int.castRingHom ℝ), ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [hT, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem matrix_linear_eq_of_matrix_lem_1354 (Ω : Matrix (Fin g) (Fin g) ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem l) = matrixMatrixDef_136 Ω *ᵥ fun i => ((Sum.elim l.1 l.2 i : ℤ) : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, convex_measure_exists_lem_240]
  congr 2

theorem SchemesCurvesNs684.matrix_linear_exists_of_matrix_det_lem_14 {Γ} (X : CombinatoricsGraphNs30 g q (ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))) Γ) {N : Matrix (Fin g) (Fin g) ℂ}
    (hN : N.det ≠ 0) (map : ∀ a, X.map a = F.exp (N *ᵥ convex_measure_exists_lem_240 X.Ω a)) :
    ∃ T E, F.IsForm X.Ω N T E ∧ MatrixLinearNs780 F.complex E (q * q).factorial := by
  obtain ⟨P, hper⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
  obtain ⟨j, hj, matrix_linear_le_of_mvpoly_poly_lem_30⟩ := matrix_linear_exists_of_matrix_lem_58 X.absDef_314
  have first (u : ConvexMeasureNs60 g) : ∃ c : ConvexMeasureNs60 g → ℤ, N *ᵥ (matrixMatrixDef_136 X.Ω *ᵥ fun i => (c i : ℂ)) = F.period.col u := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ F.period.col u)
    have e : N *ᵥ convex_measure_exists_lem_240 X.Ω a = F.period.col u := by
      rw [← hper, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]
    obtain ⟨l, rfl⟩ := X.integral a (by
      rw [map, e]
      exact (F.kernel _).2 ⟨Pi.single u 1, by ext i; simp [mulVec, dotProduct, Pi.single_apply]⟩)
    exact ⟨_, matrix_linear_eq_of_matrix_lem_1354 X.Ω l ▸ e⟩
  have second (u : ConvexMeasureNs60 g) : ∃ d : ConvexMeasureNs60 g → ℤ,
      (F.period *ᵥ fun i => (d i : ℂ)) = (q • (N * matrixMatrixDef_136 X.Ω)).col u := by
    have := X.exponent ((Pi.single u 1 : ConvexMeasureNs60 g → ℤ) ∘ Sum.inl, (Pi.single u 1 : ConvexMeasureNs60 g → ℤ) ∘ Sum.inr)
    rw [map_nsmul, map, ← map_nsmul, matrix_linear_eq_of_matrix_lem_1354, Sum.elim_comp_inl_inr] at this
    refine ((F.kernel _).1 this).imp fun d hd => hd.symm.trans ?_
    rw [mulVec_mulVec]
    generalize N * matrixMatrixDef_136 X.Ω = B
    ext i
    simp [mulVec, dotProduct, Pi.single_apply]
  choose c hc using first
  choose d hd using second
  obtain ⟨C, hC⟩ : ∃ C : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ, N * (matrixMatrixDef_136 X.Ω * C.map ((↑) : ℤ → ℂ)) = F.period :=
    ⟨(of c)ᵀ, Matrix.ext fun i u => congrFun (hc u) i⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ, F.period * D.map ((↑) : ℤ → ℂ) = q • (N * matrixMatrixDef_136 X.Ω) :=
    ⟨(of d)ᵀ, Matrix.ext fun i u => congrFun (hd u) i⟩
  have cancel {B B' : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℝ} (h : N * (matrixMatrixDef_136 X.Ω * B.map ((↑) : ℝ → ℂ)) =
      N * (matrixMatrixDef_136 X.Ω * B'.map ((↑) : ℝ → ℂ))) : B = B' := hj.matrix_linear_eq_of_matrix_lem_298 (by
    simpa only [nonsing_inv_mul_cancel_left _ _ hN.isUnit] using congrArg (N⁻¹ * ·) h)
  have scalar : ((q • 1 : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ).map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = q • 1 := by
    ext u v
    simp only [map_apply, Matrix.smul_apply, one_apply]
    split_ifs <;> simp
  have MatrixLinearNs1104 : C * D = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (cancel (by
    dsimp only
    rw [scalar, matrix_linear_eq_of_matrix_lem_988, matrix_linear_eq_of_matrix_lem_324, matrix_linear_eq_of_matrix_lem_348, matrix_linear_eq_of_matrix_lem_348, ← Matrix.mul_assoc (matrixMatrixDef_136 _),
      ← Matrix.mul_assoc, hC, hD, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]))
  have IsArtinGaloisEqPred1512 : D * C = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (F.val_fld_1082.matrix_linear_eq_of_matrix_lem_298 (by
    dsimp only
    rw [scalar, matrix_linear_eq_of_matrix_lem_988, matrix_linear_eq_of_matrix_lem_324, matrix_linear_eq_of_matrix_lem_348, matrix_linear_eq_of_matrix_lem_348, ← Matrix.mul_assoc, hD, Matrix.smul_mul,
      Matrix.mul_assoc, hC, Matrix.mul_smul, Matrix.mul_one]))
  have comm : C.map ((↑) : ℤ → ℝ) * F.complex = j * C.map ((↑) : ℤ → ℝ) := cancel (by
    rw [matrix_linear_eq_of_matrix_lem_324, matrix_linear_eq_of_matrix_lem_324, matrix_linear_eq_of_matrix_lem_348, ← Matrix.mul_assoc (matrixMatrixDef_136 _), ← Matrix.mul_assoc, hC,
      F.val_fld_1082.1, ← Matrix.mul_assoc (matrixMatrixDef_136 _), hj.1, Matrix.smul_mul, Matrix.mul_smul, hC])
  obtain ⟨T, hT⟩ := matrix_linear_exists_of_matrix_lem_6 F hC
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.mul_pos (Nat.pos_of_ne_zero X.ne_zero) (Nat.pos_of_ne_zero X.ne_zero)) le_rfl
  refine ⟨T, _, hT, ?_, ?_, m • (D * J (Fin g) ℤ * Dᵀ), ?_⟩
  · rw [transpose_mul, transpose_mul, matrix_linear_le_of_mvpoly_poly_lem_30.alternating, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, mul_assoc]
  · have := matrix_linear_le_of_mvpoly_poly_lem_30.positive.conjTranspose_mul_mul_same (inj_prop_of_matrix_lem_24 F hC)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← comm, transpose_mul, mul_assoc,
      mul_assoc, ← mul_assoc (C.map _)ᵀ, ← mvpoly_poly_eq_lem_366] at this
  · rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ Dᵀ, ← transpose_mul, MatrixLinearNs1104, transpose_smul, transpose_one,
      mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc, mul_assoc D, mul_neg, J_squared, neg_neg, mul_one, IsArtinGaloisEqPred1512,
      smul_smul, smul_smul, hm, mul_assoc, mul_comm]

theorem SchemesCurvesNs684.det_exists_of_matrix_lem_8 {E : Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ} (alt : Eᵀ = -E)
    (pos : (F.complexᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) : ∃ Ω N T, MatrixLinearNs1282 Ω ∧ N.det ≠ 0 ∧ F.IsForm Ω N T E := by
  obtain ⟨Ω, N, C, h_step_hyp_61992, hN, hP, rfl⟩ := matrix_det_exists_lem_32 F.val_fld_1082 alt pos
  obtain ⟨T, hT⟩ := matrix_linear_exists_of_matrix_lem_6 F hP
  exact ⟨Ω, N, T, h_step_hyp_61992, hN, hT⟩

end CoreArithmeticNs2522
