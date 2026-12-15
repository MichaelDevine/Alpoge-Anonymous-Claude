import Proofs.MatrixLinear.MatrixLinearNs1270MatrixLinear860
import Proofs.ArtinGalois.MatrixLinearNs1270PolynomialRings2
import Proofs.MatrixLinear.RCardLeMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix MatrixLinearNs2372 MatrixLinearNs2372.CoreArithmeticNs4000
open scoped Kronecker
variable {g : ℕ}
section
variable {R : Type} [CommRing R] {x y : AbelianHeightsNs14 g R}
def matrix_linear_le_lem_12 (x : AbelianHeightsNs14 g R) : AbelianHeightsNs14 g R := -J (Fin g) R * xᵀ * J (Fin g) R
theorem core_arithmetic_eq_lem_18068 (x : AbelianHeightsNs14 g R) : xᵀ * J (Fin g) R = J (Fin g) R * matrix_linear_le_lem_12 x := by
  rw [matrix_linear_le_lem_12, ← mul_assoc, ← mul_assoc, mul_neg, J_squared, neg_neg, one_mul]
theorem finrank_lt_lem_72 (h : xᵀ * J (Fin g) R = J (Fin g) R * y) : matrix_linear_le_lem_12 x = y := by
  rw [matrix_linear_le_lem_12, mul_assoc, h, ← mul_assoc, neg_mul, J_squared, neg_neg, one_mul]
theorem zmod_eq_lem_358 (x y : AbelianHeightsNs14 g R) : matrix_linear_le_lem_12 (x * y) = matrix_linear_le_lem_12 y * matrix_linear_le_lem_12 x :=
  finrank_lt_lem_72 (by rw [transpose_mul, mul_assoc, core_arithmetic_eq_lem_18068, ← mul_assoc, core_arithmetic_eq_lem_18068, mul_assoc])
theorem polynomial_rings_lt_lem_178 : matrix_linear_le_lem_12 (1 : AbelianHeightsNs14 g R) = 1 := finrank_lt_lem_72 (by simp)
theorem core_arithmetic_eq_lem_4198 (x : AbelianHeightsNs14 g R) : matrix_linear_le_lem_12 (-x) = -matrix_linear_le_lem_12 x := by simp [matrix_linear_le_lem_12]
theorem core_arithmetic_eq_lem_14624 (x : AbelianHeightsNs14 g R) : matrix_linear_le_lem_12 (matrix_linear_le_lem_12 x) = x := finrank_lt_lem_72 (by
  simpa [J_transpose] using (congrArg transpose (core_arithmetic_eq_lem_18068 x)).symm)
theorem matrix_linear_iff_lem_166 : PolynomialRingsNs660 x ↔ matrix_linear_le_lem_12 x = -x :=
  ⟨fun h => finrank_lt_lem_72 (by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left h), fun h => by rw [PolynomialRingsNs660, core_arithmetic_eq_lem_18068, h, mul_neg, neg_add_cancel]⟩
theorem matrix_linear_iff_lem_1086 {Γ : Subring R} (h : x ∈ Γ.matrix) : matrix_linear_le_lem_12 x ∈ Γ.matrix := by
  have : J (Fin g) R ∈ Γ.matrix := by
    rw [← Matrix.map_J _ (Int.castRingHom R)]; exact fun i j => intCast_mem Γ _
  exact mul_mem (mul_mem (neg_mem this) fun i j => h j i) this
theorem matrix_linear_eq_lem_2252 {a a' b b' : AbelianHeightsNs14 g R} (h : x * a = b * x) (p : matrix_linear_le_lem_12 a = a') (q : matrix_linear_le_lem_12 b = b') : matrix_linear_le_lem_12 x * b' = a' * matrix_linear_le_lem_12 x := by
  rw [← p, ← q, ← zmod_eq_lem_358, ← h, zmod_eq_lem_358]
end
theorem matrix_mem_lem_208 (K : Type) [Field K] [CharZero K] (x : AbelianHeightsNs14 g ℚ) : matrix_linear_prop_lem_860 K (matrix_linear_le_lem_12 x) = matrix_linear_le_lem_12 (matrix_linear_prop_lem_860 K x) := by
  rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, map_mul, map_mul, map_neg, ← Matrix.map_J _ (Rat.castHom K)]; rfl
theorem matrix_linear_eq_lem_5886 (l1 : coefficientNorm) {τ₁ τ₂ : ArtinGaloisNs1088 g} (h₁ : τ₁ ∈ absDef_314 g) (h₂ : τ₂ ∈ absDef_314 g) {ψ : AbelianHeightsNs14 g ℝ} (h : ψ * artinGaloisDef_132 τ₁ = artinGaloisDef_132 τ₂ * ψ) :
    ψᵀ * matrixMatrixDef_250 τ₂ = matrixMatrixDef_250 τ₁ * matrix_linear_le_lem_12 ψ := by
  have := matrix_linear_eq_lem_2252 h (matrix_linear_iff_lem_166.1 ((l1 g).1 _ h₁).2.1) (matrix_linear_iff_lem_166.1 ((l1 g).1 _ h₂).2.1)
  rw [matrixMatrixDef_250, matrixMatrixDef_250, ← mul_neg, ← mul_neg, ← mul_assoc, core_arithmetic_eq_lem_18068, mul_assoc, this, mul_assoc]
def MatrixLinearNs1120 (δ : ℕ) (τ₁ τ₂ : ArtinGaloisNs1088 g) : Prop := ∃ 𝔞 : Submodule ℚ (AbelianHeightsNs14 g ℚ), (∃ φ ∈ 𝔞, IsUnit φ) ∧
  (∀ φ ∈ 𝔞, matrix_linear_prop_lem_860 ℝ φ * artinGaloisDef_132 τ₁ = artinGaloisDef_132 τ₂ * matrix_linear_prop_lem_860 ℝ φ) ∧ ∀ T, MatrixLinearNs2716 T → ∃ φ ∈ 𝔞, MatrixLinearNs2716 ((δ : ℚ) • φ) ∧ ∀ ψ ∈ 𝔞, (matrix_linear_le_lem_12 ψ * φ).trace = (matrix_linear_le_lem_12 ψ * T).trace
theorem MatrixLinearNs1120.arithmeticAction (sqrtNormIntegralDef : ArtinGaloisNs94) {δ : ℕ} {τ₁ τ₂ : ArtinGaloisNs1088 g} (h₁ : τ₁ ∈ absDef_314 g) (h₂ : τ₂ ∈ absDef_314 g) (h : MatrixLinearNs1120 δ τ₁ τ₂) (γ₁ γ₂ : IsMultiplicativeSpectrumPoint g) :
    MatrixLinearNs1120 δ (MatrixLinearNs2372.arithmeticAction γ₁.1 τ₁) (MatrixLinearNs2372.arithmeticAction γ₂.1 τ₂) := by
  obtain ⟨𝔞, ⟨φ, a, u⟩, b, c⟩ := h
  have k : ∀ γ : IsMultiplicativeSpectrumPoint g, ∃ x : AbelianHeightsNs14 g ℚ, MatrixLinearNs2716 x ∧ MatrixLinearNs2716 (matrix_linear_le_lem_12 x) ∧ matrix_linear_le_lem_12 x * x = 1 ∧ ∀ τ ∈ absDef_314 g, matrix_linear_prop_lem_860 ℝ x * artinGaloisDef_132 τ = artinGaloisDef_132 (MatrixLinearNs2372.arithmeticAction γ.1 τ) * matrix_linear_prop_lem_860 ℝ x :=
    fun γ => ⟨combinatoricsGraphDef_32 γ.1, matrix_exists_lem_32 _, matrix_linear_iff_lem_1086 (Γ := (Int.castRingHom ℚ).range) (matrix_exists_lem_32 _), by
      rw [matrix_linear_le_lem_12, mul_assoc, mul_assoc, ← mul_assoc _ᵀ, SymplecticGroup.mem_iff'.1 ((sqrtNormIntegralDef g).2.1 γ).1, neg_mul, J_squared, neg_neg],
      fun τ m => by rw [(sqrtNormIntegralDef g).1]; exact (matrix_linear_eq_lem_13876 sqrtNormIntegralDef ((sqrtNormIntegralDef g).2.1 γ).1 m).2⟩
  obtain ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩ := k γ₁
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50⟩ := k γ₂
  have core_arithmetic_le_lem_2382 := mul_eq_one_comm.1 core_arithmetic_le_lem_5916
  refine ⟨𝔞.map (LinearMap.mulLeft ℚ y ∘ₗ LinearMap.mulRight ℚ (matrix_linear_le_lem_12 x)), ⟨_, ⟨φ, a, rfl⟩, (IsUnit.of_mul_eq_one_right _ h_val_hyp_172).mul
    (u.mul (.of_mul_eq_one _ core_arithmetic_le_lem_5916))⟩, ?_, fun T z => ?_⟩
  · rintro _ ⟨φ, a, rfl⟩
    refine ((IsUnit.of_mul_eq_one_right _ core_arithmetic_le_lem_5916).map (matrix_linear_prop_lem_860 ℝ)).mul_right_cancel ?_
    change matrix_linear_prop_lem_860 ℝ (y * (φ * matrix_linear_le_lem_12 x)) * _ * _ = _ * matrix_linear_prop_lem_860 ℝ (y * (φ * matrix_linear_le_lem_12 x)) * _
    rw [mul_assoc, ← core_arithmetic_le_lem_306 _ h₁, ← mul_assoc, mul_assoc (artinGaloisDef_132 _), ← map_mul, mul_assoc y, mul_assoc φ, core_arithmetic_le_lem_5916, mul_one, map_mul, mul_assoc,
      b φ a, ← mul_assoc, IsWittSubspaceLtPred50 _ h₂, mul_assoc]
  · obtain ⟨φ, a, d, e⟩ := c _ (y2.mul (z.mul x1))
    refine ⟨_, ⟨φ, a, rfl⟩, by simpa using core_arithmetic_le_lem_1694.mul (d.mul core_arithmetic_le_lem_5742), ?_⟩
    rintro _ ⟨ψ, m, rfl⟩
    change (matrix_linear_le_lem_12 (y * (ψ * matrix_linear_le_lem_12 x)) * (y * (φ * matrix_linear_le_lem_12 x))).trace = (matrix_linear_le_lem_12 (y * (ψ * matrix_linear_le_lem_12 x)) * T).trace
    simp only [zmod_eq_lem_358, core_arithmetic_eq_lem_14624, mul_assoc, ← mul_assoc (matrix_linear_le_lem_12 y) y, h_val_hyp_172, one_mul]
    rw [trace_mul_comm x, trace_mul_comm x]
    simp only [mul_assoc, core_arithmetic_le_lem_5916, mul_one, e ψ m]
theorem count_2 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (red : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (s1 : ArtinGaloisNs46) (witt_subspace_eq_lem_2272 : MatrixLinearNs2454) (witt_subspace_eq_lem_3180 : PolynomialRingsNs136) (witt_subspace_le_lem_560 : MatrixLinearNs1934) (g : ℕ) : ∃ c : ℕ, ∀ δ, 0 < δ →
    ∀ τ₁ ∈ absDef_314 g, ∃ F : Finset (ArtinGaloisNs1088 g), F.card ≤ (δ + 2) ^ c ∧ ∀ τ₂ ∈ absDef_314 g, MatrixLinearNs1120 δ τ₁ τ₂ → ∃ γ : IsMultiplicativeSpectrumPoint g, MatrixLinearNs2372.arithmeticAction γ.1 τ₂ ∈ F := by
  obtain ⟨c₀, c0, red⟩ := red g
  obtain ⟨c₁, c1, witt_subspace_eq_lem_3180⟩ := witt_subspace_eq_lem_3180 g c₀ c0
  obtain ⟨c₂, c2, s1⟩ := s1 (artinGaloisDef_1040 g) c₁ c1
  have matrix_linear_eq_lem_12938 := lt_min c1 c2
  obtain ⟨C, polynomialRingsDef_692⟩ := PureShimura.R.polynomialRingsDef_692 witt_subspace_le_lem_560 (artinGaloisDef_1040 g × artinGaloisDef_1040 g) (pow_pos matrix_linear_eq_lem_12938 2)
  obtain ⟨A, hA⟩ := exists_nat_ge C
  obtain ⟨c, hc⟩ := polynomialRingsDef_2 (((2 * (Polynomial.C A * (Polynomial.X * (Polynomial.X * Polynomial.C (Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g))) + 1)) + 1) ^
    Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) ^ Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one] at hc
  refine ⟨c, fun δ d0 τ₁ h₁ => ?_⟩
  obtain ⟨γ₁, r₁⟩ := red τ₁ h₁
  suffices H : ConvexMeasureNs1758 _ fun τ => CombinatoricsGraphNs10 c₀ τ ∧ MatrixLinearNs1120 δ (MatrixLinearNs2372.arithmeticAction γ₁.1 τ₁) τ by
    obtain ⟨F, a, b⟩ := H
    exact ⟨F, a.trans (hc δ), fun τ₂ h₂ i => (red τ₂ h₂).imp fun γ r => b _ ⟨r, i.arithmeticAction sqrtNormIntegralDef h₁ h₂ _ _⟩⟩
  generalize MatrixLinearNs2372.arithmeticAction γ₁.1 τ₁ = τ₁ at r₁
  generalize hX : A * (δ * (δ * Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) + 1) = X
  have : ∀ τ, CombinatoricsGraphNs10 c₀ τ ∧ MatrixLinearNs1120 δ τ₁ τ → ∃ M : Matrix (artinGaloisDef_1040 g × artinGaloisDef_1040 g) (artinGaloisDef_1040 g × artinGaloisDef_1040 g) ℤ, (∀ p q, M p q ∈ Finset.Icc (-X : ℤ) X) ∧
      (∀ T w, matrixMatrixDef_80 M *ᵥ w = polynomial_rings_eq_lem_2610 T → T * artinGaloisDef_132 τ₁ = artinGaloisDef_132 τ * T) ∧ ∃ φ w, IsUnit φ ∧ matrixMatrixDef_80 M *ᵥ w = polynomial_rings_eq_lem_2610 φ := by
    rintro τ ⟨r, 𝔞, ⟨φ₀, a, u⟩, b, e⟩
    choose φ e1 e2 matrix_linear_eq_lem_9940 using fun q : artinGaloisDef_1040 g × artinGaloisDef_1040 g => e (matrixMatrixDef_208 (single q.1 q.2 1)) (matrix_exists_lem_32 _)
    choose Z IsConvexMeasureExistsPred82 using fun q => (e2 q).ex
    obtain ⟨P, hP⟩ : ∃ P : Matrix (artinGaloisDef_1040 g × artinGaloisDef_1040 g) (artinGaloisDef_1040 g × artinGaloisDef_1040 g) ℝ, P = Matrix.of fun p q => polynomial_rings_eq_lem_2610 (matrix_linear_prop_lem_860 ℝ (φ q)) p := ⟨_, rfl⟩
    have m1 : matrixMatrixDef_80 (Matrix.of fun p q : artinGaloisDef_1040 g × artinGaloisDef_1040 g => Z q p.1 p.2) = (δ : ℝ) • P := by
      ext p q
      simpa [matrixMatrixDef_80, matrixMatrixDef_208, hP, polynomial_rings_eq_lem_2610] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (IsConvexMeasureExistsPred82 q) p.1) p.2)
    have p1 := ((l1 g).1 _ r₁.1).2.2.1
    have w := ((witt_subspace_eq_lem_2272 _ (artinGaloisDef_1040 g) _ _ _ matrix_linear_eq_lem_12938 ((witt_subspace_eq_lem_2272 _ (artinGaloisDef_1040 g) _ _ _ c1 (witt_subspace_eq_lem_3180 τ r).1).1 _ matrix_linear_eq_lem_12938 (min_le_left _ _))).2 _ _
      ((witt_subspace_eq_lem_2272 _ (artinGaloisDef_1040 g) _ _ _ c2 (s1 _ _ (witt_subspace_eq_lem_3180 τ₁ r₁).1).2).1 _ matrix_linear_eq_lem_12938 (min_le_right _ _))).1
    have mvpoly_poly_eq_lem_222 := ((l1 g).1 _ r.1).2.2.1.kronecker p1.inv
    have k : ∀ ψ ∈ 𝔞, polynomial_rings_eq_lem_2610 (matrix_linear_prop_lem_860 ℝ ψ) ᵥ* (matrixMatrixDef_250 τ ⊗ₖ (matrixMatrixDef_250 τ₁)⁻¹ * P) = polynomial_rings_eq_lem_2610 (matrix_linear_prop_lem_860 ℝ ψ) ᵥ* (matrixMatrixDef_250 τ ⊗ₖ (matrixMatrixDef_250 τ₁)⁻¹) := fun ψ m => funext fun q => by
      have := matrix_linear_eq_of_matrix_lem_1428 p1 (matrix_linear_eq_lem_5886 l1 r₁.1 r.1 (b ψ m))
      rw [hP]
      refine (this (matrix_linear_prop_lem_860 ℝ (φ q))).trans ?_
      rw [← matrix_mem_lem_208, ← map_mul, matrix_eq_lem_108, matrix_linear_eq_lem_9940 q ψ m, ← matrix_eq_lem_108, map_mul, matrix_mem_lem_208, ← this,
        show polynomial_rings_eq_lem_2610 (matrix_linear_prop_lem_860 ℝ (matrixMatrixDef_208 (single q.1 q.2 1))) = Pi.single q 1 by
          ext p
          by_cases o : q = p
          · subst o; simp [polynomial_rings_eq_lem_2610, matrixMatrixDef_208]
          · have n : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun k => o (Prod.ext k.1 k.2)
            simp [polynomial_rings_eq_lem_2610, matrixMatrixDef_208, single_apply, n, Pi.single_eq_of_ne' o], mulVec_single_one]
      rfl
    generalize matrixMatrixDef_250 τ ⊗ₖ (matrixMatrixDef_250 τ₁)⁻¹ = G at w mvpoly_poly_eq_lem_222 k
    have s : Gᵀ = G := mvpoly_poly_eq_lem_222.1
    have linear_recurrence_eq_lem_486 : Pᵀ * (G * P) = Pᵀ * G := Matrix.ext fun p q => by
      have := congrFun (k _ (e1 p)) q
      rw [hP] at this ⊢; exact this
    have linear_recurrence_eq_lem_500 : Pᵀ * G = G * P := by
      have := congrArg transpose linear_recurrence_eq_lem_486
      rwa [transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc, linear_recurrence_eq_lem_486, transpose_mul, s, transpose_transpose] at this
    obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := PureShimura.R.card_le_of_matrix_lem_4 (mvpoly_poly_eq_lem_222.isUnit.mul_left_cancel (by rw [← mul_assoc, ← linear_recurrence_eq_lem_500, mul_assoc, linear_recurrence_eq_lem_486]) : P * P = P)
    have linear_recurrence_eq_lem_320 : P * P = P := mvpoly_poly_eq_lem_222.isUnit.mul_left_cancel (by rw [← mul_assoc, ← linear_recurrence_eq_lem_500, mul_assoc, linear_recurrence_eq_lem_486])
    have d1 : (δ : ℝ) ≠ 0 := by positivity
    refine ⟨Matrix.of fun p q => Z q p.1 p.2, fun p q => Finset.mem_Icc.2 (abs_le.1 ?_), fun T v h => ?_, _,
      (δ : ℝ)⁻¹ • polynomial_rings_eq_lem_2610 (matrix_linear_prop_lem_860 ℝ φ₀), u.map (matrix_linear_prop_lem_860 ℝ), ?_⟩
    · have := polynomialRingsDef_692 G _ 1 1 _ (δ * (δ * Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g)) + 1) (one_mul 1) (by simpa [matrixMatrixDef_80] using w) mvpoly_poly_eq_lem_222.det_pos.ne'
        (by rw [m1, transpose_smul, smul_mul_assoc, linear_recurrence_eq_lem_500, mul_smul_comm]) (by positivity) (by
          rw [m1, smul_mul_assoc, mul_smul_comm, linear_recurrence_eq_lem_320, trace_smul, trace_smul, core_arithmetic_eq_lem_9840, smul_eq_mul, smul_eq_mul]
          refine le_trans ?_ (le_add_of_nonneg_right zero_le_one); gcongr) p q
      rw [one_mul, mul_one] at this
      rw [← hX]
      exact_mod_cast this.trans (mul_le_mul_of_nonneg_right hA (by positivity))
    · have : T = ∑ q, (δ * v q) • matrix_linear_prop_lem_860 ℝ (φ q) := Matrix.ext fun a b => (congrFun h (a, b)).symm.trans (by
        simp only [m1, hP, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, polynomial_rings_eq_lem_2610, smul_eq_mul, mul_right_comm])
      simp only [this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, b _ (e1 _)]
    · rw [m1, smul_mulVec, mulVec_smul, smul_inv_smul₀ d1]
      have := k φ₀ a
      rw [← linear_recurrence_eq_lem_500, ← vecMul_vecMul, vecMul_transpose] at this
      exact vecMul_injective_of_isUnit mvpoly_poly_eq_lem_222.isUnit this
  choose! f f1 f2 linear_recurrence_eq_lem_228 using this
  refine matrix_linear_prop_lem_1556 (matrix_linear_eq_of_card_lem_12 fun _ => matrix_linear_eq_of_card_lem_12 fun _ => ⟨Finset.Icc (-X : ℤ) X, by rw [Int.card_Icc]; omega, fun _ => id⟩) f f1
    fun τ τ' a b e => (l1 g).2.1 a.1.1 b.1.1 ?_
  obtain ⟨φ, w, u, k⟩ := linear_recurrence_eq_lem_228 τ a
  exact u.mul_right_cancel ((f2 τ a φ w k).symm.trans (f2 τ' b φ w (e ▸ k)))

end PureShimura.MatrixLinearNs1270
