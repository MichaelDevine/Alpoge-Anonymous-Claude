import Proofs.ArtinGalois.MatrixLinearNs790CoreArithmeticNs3878

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs790
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev matrixDef_170 : Matrix ι ι ℤ →+* Matrix ι ι ℚ := (Int.castRingHom ℚ).mapMatrix
abbrev matrixDef_730 : Matrix ι ι ℚ →+* Matrix ι ι ℝ := (Rat.castHom ℝ).mapMatrix
theorem matrix_eq_lem_1324 (x y : Matrix ι ι ℤ) : matrixMatrixDef_106 (x * y) = matrixMatrixDef_106 x * matrixMatrixDef_106 y := matrixDef_170.map_mul x y
theorem matrix_eq_lem_684 (x y : Matrix ι ι ℤ) : matrixMatrixDef_106 (x + y) = matrixMatrixDef_106 x + matrixMatrixDef_106 y := matrixDef_170.map_add x y
theorem matrix_eq_lem_896 (x : Matrix ι ι ℤ) : matrixMatrixDef_106 (-x) = -matrixMatrixDef_106 x := matrixDef_170.map_neg x
theorem matrix_eq_lem_350 : matrixMatrixDef_106 (1 : Matrix ι ι ℤ) = 1 := matrixDef_170.map_one
theorem matrix_eq_lem_2850 (x y : Matrix ι ι ℚ) : submoduleMatrixMatrixDef_2 (x * y) = submoduleMatrixMatrixDef_2 x * submoduleMatrixMatrixDef_2 y := matrixDef_730.map_mul x y
omit [Fintype ι] [DecidableEq ι] in
theorem matrix_eq_lem_2158 (n : ℤ) (x : Matrix ι ι ℤ) : matrixMatrixDef_106 (n • x) = (n : ℚ) • matrixMatrixDef_106 x := by
  ext i j
  simp [matrixMatrixDef_106]
omit [Fintype ι] [DecidableEq ι] in
theorem matrix_eq_lem_362 {x y : Matrix ι ι ℤ} (h : matrixMatrixDef_106 x = matrixMatrixDef_106 y) : x = y := map_injective Int.cast_injective h
omit [Fintype ι] [DecidableEq ι] in
theorem matrix_eq_lem_520 {x y : Matrix ι ι ℚ} (h : submoduleMatrixMatrixDef_2 x = submoduleMatrixMatrixDef_2 y) : x = y := map_injective Rat.cast_injective h
omit [DecidableEq ι] in
theorem matrix_eq_lem_2728 (x : Matrix ι ι ℤ) : (matrixMatrixDef_106 x).trace = (x.trace : ℤ) := by simp [matrixMatrixDef_106, Matrix.trace]
omit [DecidableEq ι] in
theorem matrix_eq_lem_1640 (x : Matrix ι ι ℚ) : (submoduleMatrixMatrixDef_2 x).trace = (x.trace : ℚ) := by simp [submoduleMatrixMatrixDef_2, Matrix.trace]
theorem matrix_eq_lem_242 {R : Type} [CommRing R] (x y : Matrix ι ι R) : IsMvpolyPolyCardExistsPred10 x *ᵥ polynomialRingsDef_562 y = polynomialRingsDef_562 (x * y) := by
  ext ⟨i, j⟩
  simp [IsMvpolyPolyCardExistsPred10, polynomialRingsDef_562, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type, mul_apply]
omit [Fintype ι] [DecidableEq ι] in
theorem matrix_eq_lem_2726 (a : Matrix ι ι ℤ) : artinGaloisDef_98 (polynomialRingsDef_562 a) = polynomialRingsDef_562 (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 a)) := by
  ext p
  simp [artinGaloisDef_98, polynomialRingsDef_562, submoduleMatrixMatrixDef_2, matrixMatrixDef_106]
theorem matrix_linear_eq_of_matrix_lem_958 (combinatorics_graph_eq_lem_3330 : CoreArithmeticNs3312) (E : Matrix ι ι ℤ) (x y : Matrix ι ι ℚ) :
    artinGaloisDef_26 (IsMvpolyPolyCardExistsPred10 E) (polynomialRingsDef_562 (submoduleMatrixMatrixDef_2 x)) (polynomialRingsDef_562 (submoduleMatrixMatrixDef_2 y)) = ((xᵀ * matrixMatrixDef_106 E * y).trace : ℚ) := by
  rw [((combinatorics_graph_eq_lem_3330 ι E 0 0).1 _ _).1, ← matrix_eq_lem_1640, matrix_eq_lem_2850, matrix_eq_lem_2850]
  rfl
theorem matrix_card_abs_le_lem_4 {p : ℝ} (hp : 2 ≤ p) (n : ℕ) : n ≤ p ^ n :=
  le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hp n)

theorem matrix_card_le_of_abs_lem (combinatorics_graph_eq_lem_3330 : CoreArithmeticNs3312) {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {X : ℝ} (hE : Std E) (matrix_eq_zero_lem_168 : ∀ i j, |J i j| ≤ X) :
    matrixNormSumDef (IsMvpolyPolyCardExistsPred10 E) (IsMvpolyPolyCardExistsPred10 J) (artinGaloisDef_98 (polynomialRingsDef_562 (2 • (1 : Matrix ι ι ℤ)))) ≤ 4 * Fintype.card ι ^ 2 * X := by
  have e : submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 (2 • (1 : Matrix ι ι ℤ))) = 2 • 1 := by
    change matrixDef_730 (matrixDef_170 _) = _
    rw [map_nsmul, map_nsmul, map_one, map_one]
  rw [matrixNormSumDef, matrix_eq_lem_2726, matrix_eq_lem_242, ((combinatorics_graph_eq_lem_3330 ι E 0 0).1 _ _).1, e]
  have : (Jᵀ * submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 E)).trace ≤ Fintype.card ι ^ 2 * X := by
    simp only [Matrix.trace, diag_apply, mul_apply, transpose_apply]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.sum_le_card_nsmul _ _ X fun j _ =>
      (le_abs_self _).trans ?_).trans_eq (by simp only [Finset.card_univ, nsmul_eq_mul]; ring)
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (matrix_eq_zero_lem_168 _ _)
    simp only [submoduleMatrixMatrixDef_2, matrixMatrixDef_106, map_apply, Rat.cast_intCast]
    exact_mod_cast hE.2 j i
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, transpose_smul, trace_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linarith

theorem matrix_linear_eq_lem_9940 (P : FinrankSubmoduleMatrixStruct6) (combinatorics_graph_eq_lem_3330 : CoreArithmeticNs3312) : PolynomialRingsNs606 := by
  intro ι _ _
  obtain ⟨c, P⟩ := P (ι × ι)
  refine ⟨(4 * Fintype.card ι ^ 2 + Fintype.card ι + 1 + 1) * c, ?_⟩
  intro E J θ k _ η X C 𝒪 N' T D hE MatrixLinearNs766 matrix_eq_zero_lem_168 env MatrixLinearNs996 hN h1 G
  have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have val_fld_3528 := D.nonneg
  have p2 : 2 ≤ Module.finrank ℚ k + η + X + 2 := by linarith
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, Nat.cast_one.trans_le (one_le_pow₀ (by linarith)), fun _ _ _ _ _ _ => ⟨0, by simp [Matrix.trace]⟩⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨W, hW, h_step_hyp_40694⟩ := env.least
    let φ : Matrix ι ι ℤ →+ (ι × ι → ℤ) := AddMonoidHom.mk' (fun a => polynomialRingsDef_562 (2 • a)) fun a b => by
      rw [smul_add]
      rfl
    have T' := (combinatorics_graph_eq_lem_3330 ι E J θ).2.2.2.1 T
    have ne : polynomialRingsDef_562 (2 • (1 : Matrix ι ι ℤ)) ≠ 0 := fun h => by
      have : 2 • (1 : Matrix ι ι ℤ) i i = 0 := congrFun h (i, i)
      simp at this
    obtain ⟨δ, δ0, hδ, H⟩ := P _ _ _ k _ (𝒪.map φ) (2 * N') (polynomialRingsDef_562 (2 • 1)) W T' ((combinatorics_graph_eq_lem_3330 ι E J θ).2.2.2.2.1 k η D) (by omega)
      (fun a => ⟨_, hN (of fun i j => a (i, j)), by rw [mul_smul]; rfl⟩) (by rintro _ ⟨a, -, rfl⟩; exact ⟨polynomialRingsDef_562 a, rfl⟩)
      ⟨1, h1, rfl⟩ ne (fun σ hσ N MatrixLinearNs996 => by
        obtain ⟨u, matrix_linear_eq_lem_2250, hu⟩ := G σ hσ N MatrixLinearNs996
        refine ⟨_, (combinatorics_graph_eq_lem_3330 ι E J θ).2.2.2.2.2 N σ u matrix_linear_eq_lem_2250, ?_⟩
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨_, hu a ha, ((matrix_eq_lem_242 u (2 • a)).trans (by rw [Matrix.mul_smul]; rfl)).symm⟩) hW
    have du : ∀ w : Matrix ι ι ℚ, (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * matrixMatrixDef_106 E * matrixMatrixDef_106 a).trace = z) →
        Dual (IsMvpolyPolyCardExistsPred10 E) (𝒪.map φ) (polynomialRingsDef_562 (submoduleMatrixMatrixDef_2 w)) := by
      rintro w h _ ⟨a, ha, rfl⟩
      obtain ⟨z, hz⟩ := h _ (nsmul_mem ha 2)
      exact ⟨z, by rw [show φ a = polynomialRingsDef_562 (2 • a) from rfl, matrix_eq_lem_2726, matrix_linear_eq_of_matrix_lem_958 combinatorics_graph_eq_lem_3330, hz, Rat.cast_intCast]⟩
    refine ⟨δ, δ0, hδ.trans ?_, fun w hw w' hw' h h' => ?_⟩
    · have n0 := (T'.matrix_linear_eq_of_mvpoly_poly_lem_274.pos (artinGaloisDef_98 (polynomialRingsDef_562 (2 • (1 : Matrix ι ι ℤ)))) fun h => ne (funext fun p => by
        exact_mod_cast (show ((polynomialRingsDef_562 (2 • (1 : Matrix ι ι ℤ)) p : ℤ) : ℝ) = 0 from congrFun h p))).le
      have n1 := matrix_card_le_of_abs_lem combinatorics_graph_eq_lem_3330 hE matrix_eq_zero_lem_168
      have polynomial_rings_not_lem_24 := matrix_card_abs_le_lem_4 p2 (4 * Fintype.card ι ^ 2 + Fintype.card ι + 1)
      have c0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      clear P H hδ
      generalize matrixNormSumDef (IsMvpolyPolyCardExistsPred10 E) (IsMvpolyPolyCardExistsPred10 J) _ = s at n0 n1 ⊢
      rw [pow_mul]
      refine pow_le_pow_left₀ (by positivity) ?_ c
      rw [pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right polynomial_rings_not_lem_24 (by linarith))
      push_cast
      nlinarith [mul_nonneg c0 d0, mul_nonneg c0 MatrixLinearNs766, mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) d0,
        mul_nonneg (sq_nonneg (Fintype.card ι : ℝ)) val_fld_3528, sq_nonneg (Fintype.card ι : ℝ)]
    · obtain ⟨z, hz⟩ := H _ ((h_step_hyp_40694 _).2 (Submodule.subset_span ⟨w, hw, rfl⟩)) _
        ((h_step_hyp_40694 _).2 (Submodule.subset_span ⟨w', hw', rfl⟩)) (du w h) (du w' h')
      rw [matrix_linear_eq_of_matrix_lem_958 combinatorics_graph_eq_lem_3330] at hz
      exact ⟨z, by exact_mod_cast hz⟩

end MatrixLinearNs790
