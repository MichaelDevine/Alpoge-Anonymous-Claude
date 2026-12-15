import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.MatrixLinear.KMatrixLinearEqPart6
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.CoreArithmetic.RCoreArithmeticEqPart3
import Proofs.CoreArithmetic.MatrixLinearNs2372SumEq958

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736
open PureShimura PureShimura.PolynomialRingsNs280 PureShimura.L PureShimura.R Matrix
open MatrixLinearNs2372 (matrixMatrixDef_80 ConvexMeasureNs1494)
open scoped Kronecker

theorem matrix_linear_eq_of_matrix_lem_1198 {κ : Type} [Fintype κ] {c c' : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ} (h : ConvexMeasureNs1494 c Q χ) (l : c' ≤ c) : ConvexMeasureNs1494 c' Q χ := by
  obtain ⟨s, p, b, m⟩ := h
  refine ⟨s, p, fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (b i j), fun v => le_trans ?_ (m v)⟩
  exact mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun i _ => mul_nonneg (p i).le (sq_nonneg _))

theorem abs_le_of_matrix_det_lem_4 (polynomialRingsDef_692 : matrix_linear_exists_lem_1118) {κ : Type} [Fintype κ] [DecidableEq κ] {R : ℕ} (B : ContainsSpecialLinear R) (c : Fintype.card κ ≤ R) (Q : Matrix κ κ ℝ)
    (Y P P' : Matrix κ κ ℤ) (χ : κ → ℝ) (ν : ℝ) (e : P * P' = 1) (w : ConvexMeasureNs1494 (1 / R) ((matrixMatrixDef_80 P)ᵀ * Q * matrixMatrixDef_80 P) χ)
    (d : Q.det ≠ 0) (s : (matrixMatrixDef_80 Y)ᵀ * Q = Q * matrixMatrixDef_80 Y) (h0 : 0 < ν) (t : (matrixMatrixDef_80 Y * matrixMatrixDef_80 Y).trace ≤ ν) (i j : κ) :
    |((P' * Y * P) i j : ℝ)| ≤ A 1 R * ν :=
  polynomialRingsDef_692 κ R B c Q (matrixMatrixDef_80 Y) (matrixMatrixDef_80 P) (matrixMatrixDef_80 P') (P' * Y * P) χ ν
    (by rw [← matrix_det_abs_exists_lem, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one) (by rw [matrix_det_abs_exists_lem, matrix_det_abs_exists_lem]) w d s h0 t i j

theorem matrix_linear_exists_lem_1244 {k a a' : ℕ} (h : a ≤ a') : A k a ≤ A k a' := (ack_mono_right 6).iterate k h

theorem matrix_linear_exists_lem_536 (h_step_hyp_50536 : IsComplexAnalyticExistsPred50) {D : PolynomialRingsNs280} {R b : ℕ} (s : ArtinGaloisNs818 D R) (l : A 1 R ≤ b) : ∀ y ∈ D.X, ∃ P, D.PolynomialRingsNs6 P (1 / b) y := fun y hy => by
  obtain ⟨P, χ, w⟩ := h_step_hyp_50536 D.n R s.1 s.2.1.1 (D.exp_norm_exists_lem_6 y) (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hy)
  have a0 : (0 : ℝ) < A 1 R := by exact_mod_cast (lt_of_lt_of_le (by decide) (ArtinGaloisNs2270.IsIdealAbsExistsPred (j := 1) s.1))
  exact ⟨P, hy, χ, matrix_linear_eq_of_matrix_lem_1198 w (one_div_le_one_div_of_le a0 (by exact_mod_cast l))⟩

theorem matrix_linear_prop_lem_1044 {D : PolynomialRingsNs280} {b₁ b : ℕ} (z : IsNormAbsEqZeroPred D b₁) (mvpoly_poly_eq_lem_1986 : 1 ≤ b₁) (l : D.n * (b₁ * (1 + b₁) ^ 2) ≤ b) (matrix_linear_eq_lem_4104 : 0 < b) :
    D.PolynomialRingsNs6 1 (1 / b) D.y₀ := by
  have hy : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := (z.1 _ hy)
  have yb := z.2.1
  have e : ((1 : matrixLinearDef_768 D.n).1.map (Int.cast : ℤ → ℝ)) = 1 := by simp
  have h_le_hyp_9428 : (0 : ℝ) < b := by exact_mod_cast matrix_linear_eq_lem_4104
  have lR : (D.n : ℝ) * (b₁ * (1 + b₁) ^ 2) ≤ b := by exact_mod_cast l
  have h_le_hyp_11424 : (1 : ℝ) ≤ b₁ := by exact_mod_cast mvpoly_poly_eq_lem_1986
  have K : (b₁ : ℝ) * (1 + ‖D.y₀‖) ^ 2 ≤ b₁ * (1 + b₁) ^ 2 := by gcongr
  have K0 : (0 : ℝ) < b₁ * (1 + ‖D.y₀‖) ^ 2 := by positivity
  refine ⟨hy, fun _ => 1, ?_⟩
  rw [e, transpose_one, Matrix.one_mul, Matrix.mul_one]
  refine ⟨(WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hy).1, fun _ => one_pos, fun i j => ?_, fun m => ?_⟩
  · have n1 : (1 : ℝ) ≤ D.n := by exact_mod_cast Fin.pos i
    rw [one_div, inv_mul_le_iff₀ h_le_hyp_9428, mul_one]
    have := matrix_linear_ne_zero_lem_38 i j
    nlinarith
  · have q0 := matrix_linear_mem_lem_1776 m
    have hs : ∑ i, (1 : ℝ) * m i ^ 2 ≤ D.n * ‖m‖ ^ 2 := by
      have : ∀ i, (1 : ℝ) * m i ^ 2 ≤ ‖m‖ ^ 2 := fun i => by
        have := norm_le_pi_norm m i
        rw [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (m i), sq_abs (m i)]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => this i).trans ?_
      simp [Finset.card_univ, nsmul_eq_mul]
    have witt_subspace_eq_lem_336 : 0 ≤ m ⬝ᵥ D.exp_norm_exists_lem_6 D.y₀ *ᵥ m := by nlinarith [sq_nonneg ‖m‖]
    rw [one_div, inv_mul_le_iff₀ h_le_hyp_9428]
    have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left K n0, mul_le_mul_of_nonneg_left q0 n0, mul_le_mul_of_nonneg_right lR witt_subspace_eq_lem_336,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left K n0) witt_subspace_eq_lem_336]


theorem det_ne_zero_lem_120 {n : ℕ} (P : matrixLinearDef_768 n) : ((P.1.map (Int.cast : ℤ → ℝ))).det ≠ 0 := det_ne_zero_of_right_inverse (matrix_linear_eq_lem_8980 (R := ℝ) P).1

theorem matrix_linear_prop_lem_100 (polynomialRingsDef_692 : matrix_linear_exists_lem_1118) {D : PolynomialRingsNs280} {R b : ℕ} (s : ArtinGaloisNs818 D R) (l : A 1 (2 * R) * (2 * D.n + 1) ≤ b) :
    ∀ P P' y, D.PolynomialRingsNs6 P (1 / R) y → D.PolynomialRingsNs6 P' (1 / R) y → MatrixLinearNs1282 b (P⁻¹ * P') := fun P P' y ⟨hy, χ, w⟩ ⟨_, χ', w'⟩ => by
  have SchemesCurvesNs650 : ContainsSpecialLinear (2 * R) := by have := s.1; unfold ContainsSpecialLinear at this ⊢; omega
  have c2 : Fintype.card (Fin D.n ⊕ Fin D.n) ≤ 2 * R := by
    rw [Fintype.card_sum, Fintype.card_fin]; have := s.2.1.1; omega
  have MatrixLinearNs1918 : (0 : ℝ) < R := by have := s.1; unfold ContainsSpecialLinear at this; exact_mod_cast (show 0 < R by omega)
  have hc : (0 : ℝ) < 1 / R := by positivity
  have IsFinrankHasSumSumExistsPred := ((MatrixLinearNs2372.core_arithmetic_eq_lem_17102 (Fin D.n) (Fin D.n) _ _ _ hc w).2 _ _ w').2
  have h_lt_hyp_1676 := matrix_linear_eq_of_matrix_lem_1198 IsFinrankHasSumSumExistsPred (show (1 : ℝ) / ((2 * R : ℕ) : ℝ) ≤ 1 / R from one_div_le_one_div_of_le MatrixLinearNs1918 (by push_cast; linarith))
  set a := P.1.map (Int.cast : ℤ → ℝ)
  set a' := P'.1.map (Int.cast : ℤ → ℝ)
  set polynomial_rings_eq_lem_3548 := P⁻¹.1.map (Int.cast : ℤ → ℝ)
  set h_eq_hyp_7474 := P'⁻¹.1.map (Int.cast : ℤ → ℝ)
  set M := D.exp_norm_exists_lem_6 y
  have core_arithmetic_le_lem_4728 : a * polynomial_rings_eq_lem_3548 = 1 := (matrix_linear_eq_lem_8980 (R := ℝ) P).1
  have core_arithmetic_le_lem_2850 : a' * h_eq_hyp_7474 = 1 := (matrix_linear_eq_lem_8980 (R := ℝ) P').1
  have e1 : ∀ X, h_eq_hyp_7474ᵀ * (a'ᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, ← transpose_mul, core_arithmetic_le_lem_2850, transpose_one, Matrix.one_mul]
  have e2 : ∀ X, a * (polynomial_rings_eq_lem_3548 * X) = X := fun X => by rw [← Matrix.mul_assoc, core_arithmetic_le_lem_4728, Matrix.one_mul]
  have matrix_linear_eq_lem_9940 : ∀ X, polynomial_rings_eq_lem_3548ᵀ * (aᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, ← transpose_mul, core_arithmetic_le_lem_4728, transpose_one, Matrix.one_mul]
  have matrix_linear_eq_lem_662 : ∀ X, a' * (h_eq_hyp_7474 * X) = X := fun X => by rw [← Matrix.mul_assoc, core_arithmetic_le_lem_2850, Matrix.one_mul]
  have hG : (P⁻¹ * P').1.map (Int.cast : ℤ → ℝ) = polynomial_rings_eq_lem_3548 * a' := matrix_eq_lem_940 _ _
  have hH : (P⁻¹ * P')⁻¹.1.map (Int.cast : ℤ → ℝ) = h_eq_hyp_7474 * a := by
    rw [show (P⁻¹ * P')⁻¹ = P'⁻¹ * P by group]; exact matrix_eq_lem_940 _ _
  set G := (P⁻¹ * P').1.map (Int.cast : ℤ → ℝ) with h_eq_hyp_7670
  set H := (P⁻¹ * P')⁻¹.1.map (Int.cast : ℤ → ℝ) with h_step_hyp_52890
  have MvpolyPolyDerivStruct48 : G * H = 1 := (matrix_linear_eq_lem_8980 (R := ℝ) (P⁻¹ * P')).1
  have MatrixLinearNs1216 : H * G = 1 := (matrix_linear_eq_lem_8980 (R := ℝ) (P⁻¹ * P')).2
  let Y : Matrix (Fin D.n ⊕ Fin D.n) (Fin D.n ⊕ Fin D.n) ℤ := fromBlocks 0 (P⁻¹ * P').1 (P⁻¹ * P')⁻¹.1 0
  have artinGaloisDef_682 : matrixMatrixDef_80 Y = fromBlocks 0 G H 0 := by
    ext (i | i) (j | j) <;> simp [matrixMatrixDef_80, Y, G, H]
  have t1 : matrixMatrixDef_80 (1 : Matrix (Fin D.n ⊕ Fin D.n) (Fin D.n ⊕ Fin D.n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have mvpoly_poly_det_exists_lem_2 : (fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a')).det ≠ 0 := by
    rw [det_fromBlocks_zero₂₁, det_mul, det_mul, det_transpose, det_mul, det_mul, det_transpose]
    have m0 := (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hy).det_pos.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (det_ne_zero_lem_120 P) m0) (det_ne_zero_lem_120 P)) (mul_ne_zero (mul_ne_zero (det_ne_zero_lem_120 P') m0) (det_ne_zero_lem_120 P'))
  have sa' : (matrixMatrixDef_80 Y)ᵀ * fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a') = fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a') * matrixMatrixDef_80 Y := by
    rw [artinGaloisDef_682, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [hG, hH]
    simp only [transpose_mul, Matrix.mul_assoc, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
  have tr : (matrixMatrixDef_80 Y * matrixMatrixDef_80 Y).trace ≤ ((2 * D.n + 1 : ℕ) : ℝ) := by
    rw [artinGaloisDef_682, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, MvpolyPolyDerivStruct48, MatrixLinearNs1216, fromBlocks_one, trace_one, Fintype.card_sum,
      Fintype.card_fin]
    push_cast; linarith
  have key := abs_le_of_matrix_det_lem_4 polynomialRingsDef_692 SchemesCurvesNs650 c2 _ Y 1 1 (Sum.elim χ χ') _ (mul_one 1)
    (by rw [t1, transpose_one, Matrix.one_mul, Matrix.mul_one]; exact h_lt_hyp_1676) mvpoly_poly_det_exists_lem_2 sa' (by positivity) tr
  have lR : ((A 1 (2 * R) : ℕ) : ℝ) * ((2 * D.n + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast l
  refine fun i j => ⟨?_, ?_⟩
  · have := (key (.inl i) (.inr j)).trans lR
    simp only [Matrix.one_mul, Matrix.mul_one, Y, fromBlocks_apply₁₂] at this
    exact_mod_cast this
  · have := (key (.inr i) (.inl j)).trans lR
    simp only [Matrix.one_mul, Matrix.mul_one, Y, fromBlocks_apply₂₁] at this
    exact_mod_cast this

section
variable {l m o ι : Type} [Fintype m] [Fintype ι]
theorem abs_le_of_matrix_card_lem {X : Matrix l m ℤ} {Y : Matrix m o ℤ} {a b c : ℕ} (hc : Fintype.card m ≤ c) (u : ∀ i j, |X i j| ≤ a)
    (v : ∀ i j, |Y i j| ≤ b) (i : l) (k : o) : |(X * Y) i k| ≤ (c * (a * b) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((a * b : ℕ) : ℤ) fun j _ => ?_).trans ?_)
  · rw [abs_mul]; push_cast; exact mul_le_mul (u i j) (v j k) (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [Finset.card_univ, nsmul_eq_mul]; push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
theorem matrix_det_card_le_lem_6 {X : Matrix ι ι ℤ} {a c : ℕ} (h : ∀ i j, |X i j| ≤ a) (hc : Fintype.card ι ≤ c) : |X.trace| ≤ (c * a : ℕ) := by
  unfold Matrix.trace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a : ℤ) fun j _ => h j j).trans ?_)
  rw [Finset.card_univ, nsmul_eq_mul]; push_cast
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
variable [DecidableEq ι]
theorem det_card_le_of_matrix_lem_4 {X : Matrix ι ι ℤ} {x : ℕ} (h : ∀ i j, |X i j| ≤ x) :
    |X.det| ≤ ((Fintype.card ι).factorial * x ^ Fintype.card ι : ℕ) := by
  have := Matrix.det_le (A := X) (abv := AbsoluteValue.abs) (x := (x : ℤ)) fun i j => h i j
  simpa [nsmul_eq_mul] using this
theorem card_abs_le_of_matrix_lem_10 {X : Matrix ι ι ℤ} {x : ℕ} (h : ∀ i j, |X i j| ≤ x) (h1 : 1 ≤ x) (i j : ι) :
    |X.adjugate i j| ≤ ((Fintype.card ι).factorial * x ^ Fintype.card ι : ℕ) := by
  rw [adjugate_apply]
  refine det_card_le_of_matrix_lem_4 fun k l => ?_
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simp; exact_mod_cast h1
    · simp
  · exact h k l
end

theorem abs_le_lem_724 (polynomialRingsDef_692 : matrix_linear_exists_lem_1118) {D : PolynomialRingsNs280} {R : ℕ} (s : ArtinGaloisNs818 D R) : ∃ N : ℕ, N ≤ A 17 R ∧
    ∀ (P : matrixLinearDef_768 D.n) y, D.PolynomialRingsNs6 P (1 / R) y → ∀ i j, |(P⁻¹.1 * MatrixLinearNs540 D.L ℤ * (P.1 ⊗ₖ P.1)) i j| ≤ N := by
  have B := s.1
  have nR : D.n ≤ R := s.2.1.1
  have matrixDef_284 := s.2.1.2
  have ArtinGaloisNs1956 : (1 : ℝ) ≤ R := by have := s.1; unfold ContainsSpecialLinear at this; exact_mod_cast (show 1 ≤ R by omega)
  have tensorKronecker : matrixMatrixDef_80 (matrix_linear_mem_lem_2370 D.L ℤ) = matrix_linear_mem_lem_2370 D.L ℝ := by ext; simp [matrixMatrixDef_80, matrix_linear_mem_lem_2370]
  have IsCoreArithmeticLePred110 : ∀ X : CoreArithmeticNs1920 D.n ℤ, matrixMatrixDef_80 (X ⊗ₖ X) = matrixMatrixDef_80 X ⊗ₖ matrixMatrixDef_80 X := fun X => by ext; simp [matrixMatrixDef_80]
  have hc' : ∀ i j k, |D.L.c i j k| ≤ (R : ℤ) := matrixDef_284
  have hk : ∀ i j, |matrix_linear_mem_lem_2370 D.L ℤ i j| ≤ (D.n * (D.n * (R * R)) : ℕ) := fun i j => by
    show |(((D.L.c i * D.L.c j).trace : ℤ) : ℤ)| ≤ _
    exact matrix_det_card_le_lem_6 (fun a b => abs_le_of_matrix_card_lem (c := D.n) (by rw [Fintype.card_fin]) (hc' i) (hc' j) a b) (by rw [Fintype.card_fin])
  set mvpolyPolyDef_862 := D.n * (D.n * (R * R)) with h_le_hyp_12408
  have h_subset_hyp_216 : ∀ i j, |(matrix_linear_mem_lem_2370 D.L ℤ ⊗ₖ matrix_linear_mem_lem_2370 D.L ℤ) i j| ≤ (mvpolyPolyDef_862 * mvpolyPolyDef_862 + 1 : ℕ) := fun i j => by
    rw [kroneckerMap_apply, abs_mul]; push_cast
    nlinarith [hk i.1 j.1, hk i.2 j.2, abs_nonneg (matrix_linear_mem_lem_2370 D.L ℤ i.1 j.1), abs_nonneg (matrix_linear_mem_lem_2370 D.L ℤ i.2 j.2)]
  set eK := (D.n * D.n).factorial * (mvpolyPolyDef_862 * mvpolyPolyDef_862 + 1) ^ (D.n * D.n) with h_le_hyp_2834
  have h_card_hyp_120 : Fintype.card (Fin D.n × Fin D.n) = D.n * D.n := by rw [Fintype.card_prod, Fintype.card_fin]
  have hd : |(matrix_linear_mem_lem_2370 D.L ℤ ⊗ₖ matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ eK := by have := det_card_le_of_matrix_lem_4 h_subset_hyp_216; rwa [h_card_hyp_120] at this
  have hK' : ∀ i j, |(matrix_linear_mem_lem_2370 D.L ℤ ⊗ₖ matrix_linear_mem_lem_2370 D.L ℤ).adjugate i j| ≤ eK := fun i j => by
    have := card_abs_le_of_matrix_lem_10 h_subset_hyp_216 (by omega) i j; rwa [h_card_hyp_120] at this
  have hB : ∀ i j, |MatrixLinearNs540 D.L ℤ i j| ≤ (R : ℤ) := fun i j => hc' _ _ _
  have hBt : ∀ i j, |(MatrixLinearNs540 D.L ℤ)ᵀ i j| ≤ (R : ℤ) := fun i j => hc' _ _ _
  obtain ⟨d, K', d0, hK, h_det_mem_hyp, hKK'⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d ≠ 0 ∧ (matrix_linear_mem_lem_2370 D.L ℝ ⊗ₖ matrix_linear_mem_lem_2370 D.L ℝ) * matrixMatrixDef_80 K' = (d : ℝ) • 1 ∧
      |d| ≤ eK ∧ ∀ i j, |K' i j| ≤ eK :=
    ⟨(matrix_linear_mem_lem_2370 D.L ℤ ⊗ₖ matrix_linear_mem_lem_2370 D.L ℤ).det, adjugate (matrix_linear_mem_lem_2370 D.L ℤ ⊗ₖ matrix_linear_mem_lem_2370 D.L ℤ), by
      have : (matrix_linear_mem_lem_2370 D.L ℤ).det ≠ 0 := fun e => det_ne_zero_lem_14 (R := ℝ) D.mem (by rw [← tensorKronecker, matrixMatrixDef_80, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← tensorKronecker, ← IsCoreArithmeticLePred110, ← matrix_det_abs_exists_lem, mul_adjugate]
      generalize (matrix_linear_mem_lem_2370 D.L ℤ ⊗ₖ matrix_linear_mem_lem_2370 D.L ℤ).det = e
      ext a b; simp only [matrixMatrixDef_80, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp, hd, hK'⟩
  set e1 := D.n * D.n * (eK * R) with he1
  have h1 : ∀ i j, |(K' * (MatrixLinearNs540 D.L ℤ)ᵀ) i j| ≤ e1 := abs_le_of_matrix_card_lem (by rw [h_card_hyp_120]) hKK' hBt
  set e2 := D.n * (e1 * mvpolyPolyDef_862) with matrix_linear_eq_lem_6442
  have h2 : ∀ i j, |(K' * (MatrixLinearNs540 D.L ℤ)ᵀ * matrix_linear_mem_lem_2370 D.L ℤ) i j| ≤ e2 := abs_le_of_matrix_card_lem (by rw [Fintype.card_fin]) h1 hk
  set e := e2 + eK * R with he
  obtain ⟨Ab, hA⟩ : ∃ Ab, Ab = fromBlocks 0 (-(K' * (MatrixLinearNs540 D.L ℤ)ᵀ * matrix_linear_mem_lem_2370 D.L ℤ)) (d • MatrixLinearNs540 D.L ℤ) 0 := ⟨_, rfl⟩
  have h_step_hyp_12108 : ∀ i j, |Ab i j| ≤ e := by
    rw [hA]; rintro (i | i) (j | j)
    · simp
    · rw [fromBlocks_apply₁₂, neg_apply, abs_neg]; exact (h2 i j).trans (Nat.cast_le.2 (Nat.le_add_right _ _))
    · rw [fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul, abs_mul]
      refine le_trans ?_ (Nat.cast_le.2 (Nat.le_add_left (eK * R) e2))
      push_cast; exact mul_le_mul h_det_mem_hyp (hB i j) (abs_nonneg _) (Nat.cast_nonneg _)
    · simp
  have h_eq_hyp_3782 : Fintype.card ((Fin D.n × Fin D.n) ⊕ Fin D.n) = D.n * D.n + D.n := by
    rw [Fintype.card_sum, h_card_hyp_120, Fintype.card_fin]
  set T := (D.n * D.n + D.n) * ((D.n * D.n + D.n) * (e * e)) with hT
  have h_le_hyp_5486 : |(matrixMatrixDef_80 Ab * matrixMatrixDef_80 Ab).trace| ≤ (T : ℝ) := by
    have t1 := matrix_det_card_le_lem_6 (abs_le_of_matrix_card_lem (c := D.n * D.n + D.n) (le_of_eq h_eq_hyp_3782) h_step_hyp_12108 h_step_hyp_12108) (le_of_eq h_eq_hyp_3782)
    have t2 : (matrixMatrixDef_80 Ab * matrixMatrixDef_80 Ab).trace = (((Ab * Ab).trace : ℤ) : ℝ) := by
      rw [← matrix_det_abs_exists_lem]; simp [matrixMatrixDef_80, Matrix.trace]
    rw [t2, ← Int.cast_abs]; exact_mod_cast t1

  have h_step_hyp_52294 : A 1 (2 * R ^ 2) * (T + 1) ≤ A 17 R := by
    have n0 : D.n ≤ A 0 R := nR
    have abelianHeightsDef_526 : R ≤ A 0 R := le_rfl
    have witt_subspace_eq_lem_336 : R * R ≤ A 1 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B abelianHeightsDef_526 abelianHeightsDef_526
    have core_arithmetic_exists_lem_182 : D.n * (R * R) ≤ A 2 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.up n0) witt_subspace_eq_lem_336
    have matrix_linear_ne_zero_lem_334 : mvpolyPolyDef_862 ≤ A 3 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.up n0) core_arithmetic_exists_lem_182
    have core_arithmetic_exists_lem_1208 : mvpolyPolyDef_862 * mvpolyPolyDef_862 ≤ A 4 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B matrix_linear_ne_zero_lem_334 matrix_linear_ne_zero_lem_334
    have polynomial_rings_eq_lem_2634 : mvpolyPolyDef_862 * mvpolyPolyDef_862 + 1 ≤ A 5 R := ArtinGaloisNs2270.ad B core_arithmetic_exists_lem_1208 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide))
    have artinGaloisDef_94 : D.n * D.n ≤ A 1 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B n0 n0
    have core_arithmetic_eq_lem_8902 : (mvpolyPolyDef_862 * mvpolyPolyDef_862 + 1) ^ (D.n * D.n) ≤ A 6 R := ArtinGaloisNs2270.tensorPower B polynomial_rings_eq_lem_2634 (ArtinGaloisNs2270.up artinGaloisDef_94)
    have h_le_hyp_9824 : (D.n * D.n).factorial ≤ A 6 R := ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B (ArtinGaloisNs2270.up artinGaloisDef_94)
    have core_arithmetic_exists_lem_160 : eK ≤ A 7 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B h_le_hyp_9824 core_arithmetic_eq_lem_8902
    have h_le_hyp_1460 : eK * R ≤ A 8 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B core_arithmetic_exists_lem_160 (ArtinGaloisNs2270.up abelianHeightsDef_526)
    have h_le_hyp_12198 : e1 ≤ A 9 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.up artinGaloisDef_94) h_le_hyp_1460
    have h_step_hyp_6782 : e1 * mvpolyPolyDef_862 ≤ A 10 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B h_le_hyp_12198 (ArtinGaloisNs2270.up matrix_linear_ne_zero_lem_334)
    have h_step_hyp_14968 : e2 ≤ A 11 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.up n0) h_step_hyp_6782
    have h_step_hyp_50530 : e ≤ A 12 R := ArtinGaloisNs2270.ad B h_step_hyp_14968 (ArtinGaloisNs2270.up h_le_hyp_1460)
    have h_eq_hyp_6822 : e * e ≤ A 13 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B h_step_hyp_50530 h_step_hyp_50530
    have qc : D.n * D.n + D.n ≤ A 2 R := ArtinGaloisNs2270.ad B artinGaloisDef_94 (ArtinGaloisNs2270.up n0)
    have h_step_hyp_50260 : (D.n * D.n + D.n) * (e * e) ≤ A 14 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.up qc) h_eq_hyp_6822
    have h_le_hyp_11170 : T ≤ A 15 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.up qc) h_step_hyp_50260
    have h_le_hyp_9444 : T + 1 ≤ A 16 R := ArtinGaloisNs2270.ad B h_le_hyp_11170 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide))
    have matrixDef_730 : 2 * R ^ 2 ≤ A 2 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) (ArtinGaloisNs2270.tensorPower B abelianHeightsDef_526 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)))
    have matrix_linear_prop_lem_860 : A 1 (2 * R ^ 2) ≤ A 3 R := (matrix_linear_exists_lem_1244 matrixDef_730).trans_eq ArtinGaloisNs2270.core_arithmetic_le_lem_2860
    exact ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.up matrix_linear_prop_lem_860) h_le_hyp_9444

  have MatrixLinearNs2072 : ContainsSpecialLinear (2 * R ^ 2) := by unfold ContainsSpecialLinear at B ⊢; nlinarith
  have cc : Fintype.card ((Fin D.n × Fin D.n) ⊕ Fin D.n) ≤ 2 * R ^ 2 := by rw [h_eq_hyp_3782]; nlinarith [Nat.mul_le_mul nR nR, Nat.le_mul_self R]
  refine ⟨A 1 (2 * R ^ 2) * (T + 1), h_step_hyp_52294, ?_⟩
  rintro P y ⟨hy, χ, w⟩ i j
  have abelianHeightsDef_526 : (0 : ℝ) < R := by linarith
  have hc : (0 : ℝ) < 1 / R := by positivity
  have m0 : 0 < min (1 / (R : ℝ)) ((1 / R) ^ 2) := by positivity
  have low : (1 : ℝ) / ((2 * R ^ 2 : ℕ) : ℝ) ≤ min (1 / (R : ℝ)) ((1 / R) ^ 2) := by
    refine le_min (one_div_le_one_div_of_le abelianHeightsDef_526 (by push_cast; nlinarith)) ?_
    rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (pow_pos abelianHeightsDef_526 2) (by push_cast; nlinarith)
  have p := WittSubspaceNs26.matrix_mem_lem_114 hy
  have complexAnalyticDef_38 := ((MatrixLinearNs2372.core_arithmetic_eq_lem_17102 _ _ _ _ χ hc w).2 _ χ w).1
  have complexAnalyticDef_128 := ((MatrixLinearNs2372.core_arithmetic_eq_lem_17102 _ _ _ _ _ m0 ((MatrixLinearNs2372.core_arithmetic_eq_lem_17102 _ Unit _ _ _ (pow_pos hc 2) complexAnalyticDef_38).1 _ m0 (min_le_right _ _))).2 _ χ
    ((MatrixLinearNs2372.core_arithmetic_eq_lem_17102 _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have q : D.exp_norm_exists_lem_6 y = -((matrixDef_210 D.L y)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ) := by rw [idealDef_134 p]; rfl
  have IsMatrixSumEqPred2 : (D.exp_norm_exists_lem_6 y)ᵀ = D.exp_norm_exists_lem_6 y := (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hy).1
  have a1 : ((d : ℝ) • MatrixLinearNs540 D.L ℝ)ᵀ * D.exp_norm_exists_lem_6 y = (D.exp_norm_exists_lem_6 y ⊗ₖ D.exp_norm_exists_lem_6 y) * -(matrixMatrixDef_80 K' * (MatrixLinearNs540 D.L ℝ)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ) := by
    rw [q, show ∀ X : CoreArithmeticNs1920 D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (matrixMatrixDef_80 K'),
      hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (MatrixLinearNs540 D.L ℝ), ← matrix_iff_lem_24.1 (matrix_linear_eq_lem_8440 p.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have := (abs_le_of_matrix_det_lem_4 polynomialRingsDef_692 MatrixLinearNs2072 cc (fromBlocks (D.exp_norm_exists_lem_6 y ⊗ₖ D.exp_norm_exists_lem_6 y) 0 0 (D.exp_norm_exists_lem_6 y)) Ab (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1)
    (fromBlocks (P⁻¹.1 ⊗ₖ P⁻¹.1) 0 0 P⁻¹.1) _ ((T + 1 : ℕ) : ℝ) (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, Units.mul_inv,
        one_kronecker_one, fromBlocks_one]) (by
      rw [show matrixMatrixDef_80 (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1) = fromBlocks (matrixMatrixDef_80 P.1 ⊗ₖ matrixMatrixDef_80 P.1) 0 0 (matrixMatrixDef_80 P.1) by
        ext (a | a) (b | b) <;> simp [matrixMatrixDef_80]]
      simpa only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, mul_kronecker_mul, kroneckerMap_transpose, matrixMatrixDef_80] using matrix_linear_eq_of_matrix_lem_1198 complexAnalyticDef_128 low) (by
      have := (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 hy).det_pos
      rw [det_fromBlocks_zero₂₁, det_kronecker]; positivity) (by
      have a2 := congrArg transpose a1
      rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, IsMatrixSumEqPred2, transpose_transpose] at a2
      rw [show matrixMatrixDef_80 Ab = fromBlocks 0 (-(matrixMatrixDef_80 K' * (MatrixLinearNs540 D.L ℝ)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ)) ((d : ℝ) • MatrixLinearNs540 D.L ℝ) 0 by
        rw [hA, ← tensorKronecker]; ext (a | a) (b | b) <;> simp [matrixMatrixDef_80, MatrixLinearNs540, mul_apply, -zsmul_eq_mul]]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (h_le_hyp_5486.trans (Nat.cast_le.2 (Nat.le_succ T)))) (.inr i) (.inl j)).trans
    (Nat.cast_mul (A 1 (2 * R ^ 2)) (T + 1)).ge
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this

theorem card_eq_lem_184 {n N : ℕ} : (Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n × Fin n =>
    Finset.Icc (-(N : ℤ)) N).card = ((2 * N + 1) ^ (n * n)) ^ n := by
  rw [Fintype.card_piFinset, Finset.prod_const, Fintype.card_piFinset, Finset.prod_const]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Int.card_Icc]
  congr 2; omega
theorem card_zmod_eq_lem_6 {n M : ℕ} [NeZero M] : (Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n =>
    (Finset.univ : Finset (ZMod M))).card = (M ^ n) ^ n := by
  rw [Fintype.card_piFinset, Finset.prod_const, Fintype.card_piFinset, Finset.prod_const]
  simp only [Finset.card_univ, ZMod.card, Fintype.card_fin]

theorem matrix_linear_le_lem_1220 {n R N M b b₁ : ℕ} (B : ContainsSpecialLinear R) (nR : n ≤ R) (hN : N ≤ A 17 R) (submodule_iff_lem_122 : M ≤ R) (l : A 22 R * b₁ ≤ b) :
    ((2 * N + 1) ^ (n * n)) ^ n * (b₁ * (M ^ n) ^ n) ≤ b := by
  have n0 : n ≤ A 0 R := nR
  have q0 : 2 * N ≤ A 18 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) hN
  have witt_subspace_eq_lem_336 : 2 * N + 1 ≤ A 19 R := ArtinGaloisNs2270.ad B q0 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide))
  have artinGaloisDef_94 : n * n ≤ A 1 R := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B n0 n0
  have core_arithmetic_exists_lem_182 : (2 * N + 1) ^ (n * n) ≤ A 20 R := ArtinGaloisNs2270.tensorPower B witt_subspace_eq_lem_336 (ArtinGaloisNs2270.up artinGaloisDef_94)
  have matrix_linear_ne_zero_lem_334 : ((2 * N + 1) ^ (n * n)) ^ n ≤ A 21 R := ArtinGaloisNs2270.tensorPower B core_arithmetic_exists_lem_182 (ArtinGaloisNs2270.up n0)
  have injDef_100 : M ^ n ≤ A 1 R := ArtinGaloisNs2270.tensorPower B (submodule_iff_lem_122 : M ≤ A 0 R) n0
  have h_le_hyp_11188 : (M ^ n) ^ n ≤ A 2 R := ArtinGaloisNs2270.tensorPower B injDef_100 (ArtinGaloisNs2270.up n0)
  have core_arithmetic_exists_lem_1208 := ArtinGaloisNs2270.core_arithmetic_le_lem_90 B matrix_linear_ne_zero_lem_334 (ArtinGaloisNs2270.up h_le_hyp_11188 : _ ≤ A 21 R)
  calc ((2 * N + 1) ^ (n * n)) ^ n * (b₁ * (M ^ n) ^ n) = ((2 * N + 1) ^ (n * n)) ^ n * (M ^ n) ^ n * b₁ := by ring
    _ ≤ A 22 R * b₁ := Nat.mul_le_mul_right _ core_arithmetic_exists_lem_1208
    _ ≤ b := l

theorem matrix_linear_mem_lem_1286 (polynomialRingsDef_692 : matrix_linear_exists_lem_1118) {D : PolynomialRingsNs280} {R b b₁ : ℕ} (s : ArtinGaloisNs818 D R) (submoduleDef_176 : IsNcardAbsLePred20 D b₁) (l : A 22 R * b₁ ≤ b) (matrix_linear_eq_lem_4104 : 0 < b) :
    ∀ M, 0 < M → M ≤ R → ∃ f : matrixLinearDef_768 D.n → Fin b,
      ∀ P P' y y', D.PolynomialRingsNs6 P (1 / R) y → D.PolynomialRingsNs6 P' (1 / R) y' → f P = f P' → P' * P⁻¹ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M := by
  intro M m0 submodule_iff_lem_122
  haveI : NeZero M := ⟨m0.ne'⟩
  obtain ⟨N, hN, str⟩ := abs_le_lem_724 polynomialRingsDef_692 s
  obtain ⟨β, hβ⟩ : ∃ β : matrixLinearDef_768 D.n → Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ, β = fun P => P⁻¹.1 * MatrixLinearNs540 D.L ℤ * (P.1 ⊗ₖ P.1) :=
    ⟨_, rfl⟩
  have hm : ∀ a c, β a = β c → MatrixLinearNs2814 D.L (a * c⁻¹).1 := fun a c e => matrix_iff_lem_24.2 (by
    have := congrArg (fun X => a.1 * X * (c⁻¹.1 ⊗ₖ c⁻¹.1)) e
    simp only [hβ, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  obtain ⟨Q, h_step_hyp_9322, h_le_hyp_5894⟩ : ∃ Q : matrixLinearDef_768 D.n → matrixLinearDef_768 D.n, (∀ P, β (Q P) = β P) ∧ ∀ P P', β P = β P' → Q P = Q P' :=
    ⟨fun P => Function.invFun β (β P), fun P => Function.invFun_eq ⟨P, rfl⟩, fun P P' e => by simp only [e]⟩
  have h1 : ∀ P, MatrixLinearNs2814 D.L (matrixMatrixDef_80 (Q P * P⁻¹).1) := fun P => artin_galois_eq_lem_9362 (hm _ _ (h_step_hyp_9322 P))
  choose Y z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 using fun P => core_arithmetic_eq_lem_21286 _ _ _ D.mem _ ((h1 P).matrix_linear_nonempty_lem_12 (matrix_linear_eq_lem_8980 _).1 D.mem)
  have polynomialRingsDef_754 := fun P => (matrix_linear_mem_lem_616 P).symm ▸ cont_mem_lem_18 (Y P) (mem_connectedComponentIn (matrix_linear_mem_lem_1776 P))
  have h_step_hyp_32264 : ∀ P y, D.PolynomialRingsNs6 P (1 / R) y → ∀ i j, |β P i j| ≤ N := by rw [hβ]; exact str
  let cl : matrixLinearDef_768 D.n → Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ × (Fin D.n → ℝ) × (Fin D.n → Fin D.n → ZMod M) :=
    fun P => (β P, z P, fun i j => ((P.1 i j : ℤ) : ZMod M))
  have IsConvexMeasureExistsPred82 : {z ∈ matrix_linear_nonempty_lem_12 D.L | matrixDef_210 D.L z = matrixDef_210 D.L D.y₀}.Finite := matrix_linear_eventually_of_mvpoly_poly_lem D.mem
  let T1 : Finset (Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N
  let PolynomialRingsNs1402 : Finset (Fin D.n → Fin D.n → ZMod M) := Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.univ
  let T := T1 ×ˢ (IsConvexMeasureExistsPred82.toFinset ×ˢ PolynomialRingsNs1402)
  have mem : ∀ P y, D.PolynomialRingsNs6 P (1 / R) y → cl P ∈ T := fun P y h => by
    exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2
      (abs_le.1 (h_step_hyp_32264 P y h i j)), Finset.mem_product.2 ⟨IsConvexMeasureExistsPred82.mem_toFinset.2 ⟨matrix_linear_mem_lem_1776 P, matrix_linear_ne_zero_lem_38 P⟩,
        Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_univ _⟩⟩
  have convexMeasureDef_830 : T.card ≤ b := by
    have c1 : T1.card = ((2 * N + 1) ^ (D.n * D.n)) ^ D.n := card_eq_lem_184
    have c2 : IsConvexMeasureExistsPred82.toFinset.card ≤ b₁ := by rw [← Set.ncard_eq_toFinset_card _ IsConvexMeasureExistsPred82]; exact submoduleDef_176
    have matrix_linear_eq_lem_12938 : PolynomialRingsNs1402.card = (M ^ D.n) ^ D.n := card_zmod_eq_lem_6
    simp only [T, Finset.card_product, c1, matrix_linear_eq_lem_12938]
    exact (Nat.mul_le_mul le_rfl (Nat.mul_le_mul_right _ c2)).trans (matrix_linear_le_lem_1220 s.1 s.2.1.1 hN submodule_iff_lem_122 l)
  let f : matrixLinearDef_768 D.n → Fin b := fun P => if h : cl P ∈ T then Fin.castLE convexMeasureDef_830 (T.equivFin ⟨cl P, h⟩) else ⟨0, matrix_linear_eq_lem_4104⟩
  refine ⟨f, fun P P' y y' hP hP' e => ?_⟩
  have e' : cl P = cl P' := by
    simp only [f, dif_pos (mem P y hP), dif_pos (mem P' y' hP'), Fin.castLE_inj] at e
    exact congrArg Subtype.val (T.equivFin.injective e)
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ : β P = β P' ∧ z P = z P' ∧ (fun i j => ((P.1 i j : ℤ) : ZMod M)) = fun i j => ((P'.1 i j : ℤ) : ZMod M) := by
    simpa only [cl, Prod.mk.injEq] using e'
  have a := hm P' P e1.symm
  have i := (matrix_linear_eq_lem_8980 (R := ℝ) (P' * P⁻¹)).1
  have m : artinGaloisDef_1108 ℝ (P' * P⁻¹) *ᵥ D.y₀ ∈ D.X := by
    have := core_arithmetic_mem_lem_732 (h1 P') (matrix_linear_eq_lem_8980 _).1 D.mem (polynomialRingsDef_754 P') (e2 ▸ polynomialRingsDef_754 P)
    rw [h_le_hyp_5894 P' P e1.symm] at this
    rwa [mulVec_mulVec, matrixMatrixDef_80, ← matrix_eq_lem_940, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  have artinGaloisDef_260 : IsMatrixLinearEqPred634 D.L D.y₀ (P' * P⁻¹) := ⟨a, Set.Subset.antisymm
    (Set.image_subset_iff.2 fun _ h => core_arithmetic_mem_lem_570 (artin_galois_eq_lem_9362 a) i D.mem m h) fun v h =>
      ⟨_, core_arithmetic_mem_lem_732 (artin_galois_eq_lem_9362 a) i D.mem m h, by rw [arithmeticAction, mulVec_mulVec, i, one_mulVec]⟩⟩
  refine Subgroup.subset_closure ⟨artinGaloisDef_260, fun p q => ?_⟩
  rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 (congrFun (congrFun matrix_linear_eq_lem_9940 p) k)) _

theorem matrix_linear_eq_lem_11002 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (h_step_hyp_50536 : IsComplexAnalyticExistsPred50) (polynomialRingsDef_692 : matrix_linear_exists_lem_1118) (schemesCurvesDef_654 : IsDedekindZetaDiffOnDiffExistsPred F) (card_prod_le_lem_38 : IsAbsNeZeroPred26 F) : IsDetIffPred8 (IsCombinatoricsGraphLePred60 F) := by
  intro D R b s l
  have sz : IsNormAbsEqZeroPred D (F R) := card_prod_le_lem_38 D R (F R) s le_rfl
  have submoduleDef_176 : IsNcardAbsLePred20 D (F R) := schemesCurvesDef_654 D R (F R) s le_rfl
  have B := s.1
  have nR : D.n ≤ R := s.2.1.1
  have PolynomialRingsNs1974 : R ≤ F R := J.core_arithmetic_le_lem_8 g R
  have WittSubspaceNs1172 : ContainsSpecialLinear (F R) := le_trans B PolynomialRingsNs1974
  have h_ne_zero_hyp_984 : ∀ k, k ≤ 882 → A k (F R) ≤ b := fun k h => (ArtinGaloisNs2270.core_arithmetic_le_lem_4370 g h).trans l
  have matrix_linear_eq_lem_4104 : 0 < b := lt_of_lt_of_le (by decide) ((ArtinGaloisNs2270.IsAbelianHeightsLePred24 WittSubspaceNs1172 (j := 0) (by decide) : 1 ≤ A 0 (F R)).trans (h_ne_zero_hyp_984 0 (by decide)))
  refine ⟨matrix_linear_exists_lem_536 h_step_hyp_50536 s ?_, matrix_linear_prop_lem_1044 sz (le_trans (by decide) WittSubspaceNs1172) ?_ matrix_linear_eq_lem_4104, matrix_linear_prop_lem_100 polynomialRingsDef_692 s ?_, matrix_linear_mem_lem_1286 polynomialRingsDef_692 s submoduleDef_176 ?_ matrix_linear_eq_lem_4104⟩
  · exact (matrix_linear_exists_lem_1244 PolynomialRingsNs1974).trans (h_ne_zero_hyp_984 1 (by decide))
  · have n0 : D.n ≤ A 0 (F R) := nR.trans PolynomialRingsNs1974
    have linear_recurrence_eq_lem_96 : F R ≤ A 0 (F R) := le_rfl
    have witt_subspace_eq_lem_336 : 1 + F R ≤ A 1 (F R) := ArtinGaloisNs2270.ad WittSubspaceNs1172 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 WittSubspaceNs1172 (by decide)) linear_recurrence_eq_lem_96
    have core_arithmetic_exists_lem_182 : (1 + F R) ^ 2 ≤ A 2 (F R) := ArtinGaloisNs2270.tensorPower WittSubspaceNs1172 witt_subspace_eq_lem_336 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 WittSubspaceNs1172 (by decide))
    have matrix_linear_ne_zero_lem_334 : F R * (1 + F R) ^ 2 ≤ A 3 (F R) := ArtinGaloisNs2270.core_arithmetic_le_lem_90 WittSubspaceNs1172 (ArtinGaloisNs2270.up linear_recurrence_eq_lem_96) core_arithmetic_exists_lem_182
    exact (ArtinGaloisNs2270.core_arithmetic_le_lem_90 WittSubspaceNs1172 (ArtinGaloisNs2270.up n0) matrix_linear_ne_zero_lem_334).trans (h_ne_zero_hyp_984 4 (by decide))
  · have q0 : 2 * R ≤ A 1 (F R) := ArtinGaloisNs2270.core_arithmetic_le_lem_90 WittSubspaceNs1172 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 WittSubspaceNs1172 (by decide)) PolynomialRingsNs1974
    have matrix_linear_prop_lem_860 : A 1 (2 * R) ≤ A 2 (F R) := (matrix_linear_exists_lem_1244 q0).trans_eq ArtinGaloisNs2270.core_arithmetic_le_lem_2860
    have artinGaloisDef_94 : 2 * D.n + 1 ≤ A 2 (F R) := ArtinGaloisNs2270.ad WittSubspaceNs1172 (ArtinGaloisNs2270.core_arithmetic_le_lem_90 WittSubspaceNs1172 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 WittSubspaceNs1172 (by decide)) (nR.trans PolynomialRingsNs1974)) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 WittSubspaceNs1172 (by decide))
    exact (ArtinGaloisNs2270.core_arithmetic_le_lem_90 WittSubspaceNs1172 matrix_linear_prop_lem_860 artinGaloisDef_94).trans (h_ne_zero_hyp_984 3 (by decide))
  · exact (ArtinGaloisNs2270.core_arithmetic_le_lem_90 WittSubspaceNs1172 (matrix_linear_exists_lem_1244 PolynomialRingsNs1974 : A 22 R ≤ A 22 (F R)) (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl : F R ≤ A 22 (F R))).trans (h_ne_zero_hyp_984 23 (by decide))

end PureShimuraBounds.PolynomialRingsNs736
