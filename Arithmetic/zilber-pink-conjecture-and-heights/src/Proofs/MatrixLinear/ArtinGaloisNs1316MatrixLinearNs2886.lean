import Proofs.CoreArithmetic.CoreArithmeticNs1408DetEq342

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs1316
open PureShimura PureShimura.L Matrix Complex
open PureShimura.ComplexAnalyticNs6.WittSubspaceNs1056 (matrix_eq_lem_818 core_arithmetic_mem_lem_1142 core_arithmetic_eq_lem_19226 core_arithmetic_eq_lem_9828 core_arithmetic_eq_lem_17600 matrix_linear_mem_lem_1780)
variable {D : PolynomialRingsNs280} {N : ℕ}

abbrev MatrixLinearNs2886 (D : PolynomialRingsNs280) (ι : Type) := Matrix (Fin D.n) ι ℂ
abbrev LinearRecurrenceNs138 (N : ℕ) := (Fin N ⊕ Fin N) ⊕ Fin N × Fin N
theorem linear_recurrence_eq_lem_486 : matrix_linear_mem_lem_2370 D.L ℂ * (matrix_linear_mem_lem_2370 D.L ℂ)⁻¹ = 1 := mul_nonsing_inv _ (det_ne_zero_lem_14 D.mem).isUnit
theorem linear_recurrence_eq_lem_500 : (matrix_linear_mem_lem_2370 D.L ℂ)⁻¹ * matrix_linear_mem_lem_2370 D.L ℂ = 1 := nonsing_inv_mul _ (det_ne_zero_lem_14 D.mem).isUnit
theorem matrix_eq_lem_1374 {a b c d : Type} [Fintype b] [Fintype c] {X : Matrix a b ℂ} {Y : Matrix b c ℂ} {Z : Matrix a c ℂ} (h : X * Y = Z)
    (W : Matrix c d ℂ) : X * (Y * W) = Z * W := by rw [← Matrix.mul_assoc, h]
theorem suppSumDef {a b c : Type} [Fintype b] (X : Matrix a b ℂ) (Y : Matrix b c ℂ) (j : c) : (X * Y)ᵀ j = X *ᵥ Yᵀ j := rfl
theorem nat_deg_exists_lem_2 {M : CoreArithmeticNs1920 N ℝ} (h : M.PosDef) {x : IsPolynomialRingsEqPred490 N ℂ} (e : star x ⬝ᵥ M.map ofReal *ᵥ x = 0) : x = 0 := by
  have r : (star x ⬝ᵥ M.map ofReal *ᵥ x).re = star (fun i => (x i).re) ⬝ᵥ M *ᵥ (fun i => (x i).re) +
      star (fun i => (x i).im) ⬝ᵥ M *ᵥ fun i => (x i).im := by
    simp [dotProduct, mulVec, Finset.sum_add_distrib]
  rw [e, zero_re] at r
  have a := h.posSemidef.dotProduct_mulVec_nonneg fun i => (x i).re
  have b := h.posSemidef.dotProduct_mulVec_nonneg fun i => (x i).im
  have a' : (fun i => (x i).re) = 0 := by_contra fun n => by linarith [h.dotProduct_mulVec_pos n]
  have b' : (fun i => (x i).im) = 0 := by_contra fun n => by linarith [h.dotProduct_mulVec_pos n]
  exact funext fun i => Complex.ext (congrFun a' i) (congrFun b' i)
section
variable (s τ : MatrixLinearNs2886 D (Fin N))
def core_arithmetic_le_lem_90 : MatrixLinearNs2886 D (Fin N × Fin N) := (of fun p => ad D.L ℂ (τᵀ p.1) *ᵥ sᵀ p.2)ᵀ
def R : MatrixLinearNs2886 D (LinearRecurrenceNs138 N) := fromCols (fromCols s τ) (core_arithmetic_le_lem_90 s τ)
def R' : MatrixLinearNs2886 D (LinearRecurrenceNs138 N) := fromCols (fromCols ((-2⁻¹ : ℂ) • τ) ((-2⁻¹ : ℂ) • s)) ((core_arithmetic_le_lem_90 s τ).submatrix id Prod.swap)
def S' : CoreArithmeticNs1920 D.n ℂ := R s τ * ((R' s τ)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ)
variable {s τ} {z z' e : CoreArithmeticNs1920 D.n ℂ}
theorem matrix_linear_eq_lem_698 (M : MatrixLinearNs2886 D (Fin N × Fin N)) : z * M.submatrix id Prod.swap = (z * M).submatrix id Prod.swap := rfl
theorem matrix_eq_lem_382 (h : MatrixLinearNs2814 D.L z) : core_arithmetic_le_lem_90 (z * s) (z * τ) = z * core_arithmetic_le_lem_90 s τ :=
  Matrix.ext fun i p => (congrFun (h.matrix_linear_le_of_matrix_lem_2 (τᵀ p.1) (sᵀ p.2)) i).symm
theorem matrix_eq_lem_1982 (h : MatrixLinearNs2814 D.L z) : R (z * s) (z * τ) = z * R s τ ∧ R' (z * s) (z * τ) = z * R' s τ := by
  simp only [R, R', mul_fromCols, matrix_eq_lem_382 h, matrix_linear_eq_lem_698, Matrix.mul_smul, and_self]
theorem matrix_linear_eq_lem_1904 (h : MatrixLinearNs2814 D.L z) (u : z * z' = 1) : S' (z * s) (z * τ) * z = z * S' s τ := by
  have := h.matrix_linear_mem_lem_2370 u
  simp only [S', matrix_eq_lem_1982 h, transpose_mul, Matrix.mul_assoc] at this ⊢
  rw [this]
variable (c : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e)
include c
theorem matrix_linear_eq_lem_4256 : eᵀ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * e := mvpoly_poly_coeff_eq_lem_76 fun u v => by
  have a : ∀ x, ad D.L ℂ (e *ᵥ x) = e * ad D.L ℂ x := fun x => mvpoly_poly_coeff_eq_lem_76 fun p q => by
    rw [matrix_eq_lem_1910, mulVec_mulVec, ← c, ← mulVec_mulVec, matrix_eq_lem_1910, mulVec_neg, neg_neg, mulVec_mulVec]
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, a, a, c, mul_assoc]
theorem matrix_linear_eq_zero_lem_180 (h1 : e * s = 0) (h2 : e * τ = 0) : e * R s τ = 0 ∧ (R' s τ)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ * e = 0 := by
  have m : e * core_arithmetic_le_lem_90 s τ = 0 := Matrix.ext fun i p => congrFun (show e *ᵥ ad D.L ℂ (τᵀ p.1) *ᵥ sᵀ p.2 = 0 by
    rw [mulVec_mulVec, c, ← mulVec_mulVec, ← suppSumDef, h1]; exact mulVec_zero _) i
  refine ⟨by simp only [R, mul_fromCols, h1, h2, m, fromCols_zero], ?_⟩
  rw [Matrix.mul_assoc, ← matrix_linear_eq_lem_4256 c, ← Matrix.mul_assoc, ← transpose_mul]
  simp only [R', mul_fromCols, Matrix.mul_smul, matrix_linear_eq_lem_698, h1, h2, m, smul_zero, submatrix_zero, Pi.zero_apply, fromCols_zero,
    transpose_zero, Matrix.zero_mul]
theorem matrix_linear_eq_lem_11208 (sumDef_200 : e * D.artinGaloisDef_152 D.y₀ = 0) {r : CoreArithmeticNs1920 D.n ℝ} (hz : z = r.map ofReal) (k : zᵀ * matrix_linear_mem_lem_2370 D.L ℂ * z = matrix_linear_mem_lem_2370 D.L ℂ)
    (complexAnalyticDef_58 : e * z = z * e) (u : (z - 1) ^ 3 = 0) : z * e = e := by
  have st : ∀ M : CoreArithmeticNs1920 D.n ℂ, D.artinGaloisDef_152 D.y₀ * ((z - 1) * M) = 0 → (z - 1) * ((z - 1) * M) = 0 → (z - 1) * M = 0 := fun M h1 h2 => by
    obtain ⟨P, hP⟩ : ∃ P, P = (z - 1) * M := ⟨_, rfl⟩
    rw [← hP] at h1 h2 ⊢
    have wittSubspaceDef_942 : z * P = P := by rwa [sub_mul, one_mul, sub_eq_zero] at h2
    have IsSchemesCurvesNeZeroPred10 : zᴴ = zᵀ := by rw [hz]; ext i j; simp
    have q : Pᴴ * matrix_linear_mem_lem_2370 D.L ℂ * P = 0 := by
      have : Pᴴ * matrix_linear_mem_lem_2370 D.L ℂ * z = Pᴴ * matrix_linear_mem_lem_2370 D.L ℂ := by
        conv_lhs => rw [← wittSubspaceDef_942, conjTranspose_mul, IsSchemesCurvesNeZeroPred10, mul_assoc Pᴴ, mul_assoc Pᴴ, k]
      conv_lhs => rw [hP, ← mul_assoc, ← hP, mul_sub, this, mul_one, sub_self, zero_mul]
    have m : (D.exp_norm_exists_lem_6 D.y₀).map ofReal = -(matrix_linear_mem_lem_2370 D.L ℂ * (1 + (2 : ℂ) • D.artinGaloisDef_152 D.y₀ ^ 2)) := by
      rw [PolynomialRingsNs280.artinGaloisDef_152, matrix_eq_lem_400, matrix_linear_mem_lem_940, two_smul, PolynomialRingsNs280.exp_norm_exists_lem_6, two_smul]
      show ofRealHom.mapMatrix _ = -(ofRealHom.mapMatrix _ * (1 + (ofRealHom.mapMatrix _ ^ 2 + ofRealHom.mapMatrix _ ^ 2)))
      simp only [map_neg, map_mul, map_add, map_one, map_pow]
    have core_arithmetic_exists_lem_182 : Pᴴ * ((D.exp_norm_exists_lem_6 D.y₀).map ofReal * P) = 0 := by
      rw [m, neg_mul, mul_assoc, add_mul, one_mul, smul_mul_assoc, sq, mul_assoc, h1, mul_zero, smul_zero, add_zero, mul_neg,
        ← mul_assoc, q, neg_zero]
    ext i j
    exact congrFun (nat_deg_exists_lem_2 (x := Pᵀ j) D.mem.2 (congrFun (congrFun core_arithmetic_exists_lem_182 j) j)) i
  have cm : (z - 1) * e = e * (z - 1) := by rw [sub_mul, mul_sub, complexAnalyticDef_58, one_mul, mul_one]
  have a0 : D.artinGaloisDef_152 D.y₀ * e = 0 := (c _).symm.trans sumDef_200
  have := st e (by rw [cm, matrix_eq_lem_1374 a0, zero_mul]) (st _ (by rw [cm, matrix_eq_lem_1374 cm, mul_assoc, matrix_eq_lem_1374 a0, zero_mul])
    (by rw [← mul_assoc, ← mul_assoc, ← pow_three', u, zero_mul]))
  rwa [sub_mul, one_mul, sub_eq_zero] at this
end

variable (K : MatrixLinearNs826.CoreArithmeticNs812 D) {J J' : CoreArithmeticNs1920 K.N ℂ}
def tensor_liouville_eq_lem : MatrixLinearNs2886 D (Fin K.N) := (matrix_linear_mem_lem_2370 D.L ℂ)⁻¹ * K.Aᵀ
theorem matrix_eq_lem_2918 : (tensor_liouville_eq_lem K)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ = K.A := by
  rw [tensor_liouville_eq_lem, transpose_mul, transpose_nonsing_inv, matrix_eq_zero_lem_248, Matrix.mul_assoc, linear_recurrence_eq_lem_500, Matrix.mul_one, transpose_transpose]
theorem matrix_eq_lem_2438 : K.A * D.pm D.y₀ = K.A := by rw [← K.matrixLinearDef_184.2, matrix_eq_lem_1374 K.matrixLinearDef_184.1, Matrix.one_mul]
theorem matrix_linear_eq_lem_13580 : (D.pm D.y₀)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ := by
  have := congrArg transpose (MatrixLinearNs826.CoreArithmeticNs1408.core_arithmetic_eq_lem_15802 (D := D) D.y₀)
  rw [transpose_mul, transpose_mul, matrix_eq_zero_lem_248, transpose_transpose] at this; exact this.symm
theorem matrix_eq_lem_310 : tensor_liouville_eq_lem K * (K.Bᵀ * matrix_linear_mem_lem_2370 D.L ℂ) = D.mvpoly_poly_coeff_ne_zero_lem D.y₀ := by
  rw [tensor_liouville_eq_lem, Matrix.mul_assoc, ← Matrix.mul_assoc K.Aᵀ, ← transpose_mul, K.matrixLinearDef_184.2, matrix_linear_eq_lem_13580, matrix_eq_lem_1374 linear_recurrence_eq_lem_500, Matrix.one_mul]
theorem matrix_eq_lem_2672 : K.Bᵀ * matrix_linear_mem_lem_2370 D.L ℂ * tensor_liouville_eq_lem K = 1 := by
  rw [tensor_liouville_eq_lem, Matrix.mul_assoc, matrix_eq_lem_1374 linear_recurrence_eq_lem_486, Matrix.one_mul, ← transpose_mul, K.matrixLinearDef_184.1, transpose_one]
theorem matrix_eq_lem_1466 : D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * tensor_liouville_eq_lem K = tensor_liouville_eq_lem K := by rw [← matrix_eq_lem_310 K, Matrix.mul_assoc, matrix_eq_lem_2672, Matrix.mul_one]
theorem matrix_linear_eq_lem_1864 (u : Fin K.N → ℂ) : D.artinGaloisDef_152 D.y₀ *ᵥ tensor_liouville_eq_lem K *ᵥ u = I • tensor_liouville_eq_lem K *ᵥ u := by
  rw [← matrix_eq_lem_1466, ← mulVec_mulVec]; exact core_arithmetic_eq_lem_9828 D.mem _
theorem matrix_linear_eq_zero_lem_130 (u : Fin K.N → ℂ) : D.artinGaloisDef_152 D.y₀ *ᵥ K.B *ᵥ u = -I • K.B *ᵥ u := by
  rw [← K.op.2.2.2.2, ← mulVec_mulVec]; exact core_arithmetic_eq_lem_19226 D.mem _
theorem matrix_linear_eq_zero_lem_1562 {x : IsPolynomialRingsEqPred490 D.n ℂ} (h : D.artinGaloisDef_152 D.y₀ *ᵥ D.artinGaloisDef_152 D.y₀ *ᵥ x = I • D.artinGaloisDef_152 D.y₀ *ᵥ x) : K.A *ᵥ x = 0 := by
  rw [← matrix_eq_lem_2438, ← mulVec_mulVec, matrix_eq_lem_818, h, sub_self, smul_zero, mulVec_zero]
theorem matrix_linear_eq_zero_lem_1452 : K.A * R (tensor_liouville_eq_lem K * Jᵀ) (K.B * J') = fromCols (fromCols 0 J') 0 := by
  have a : K.A * (tensor_liouville_eq_lem K * Jᵀ) = 0 := Matrix.ext fun i j => congrFun (matrix_linear_eq_zero_lem_1562 K (x := tensor_liouville_eq_lem K *ᵥ J j) (by
    rw [matrix_linear_eq_lem_1864, mulVec_smul, matrix_linear_eq_lem_1864])) i
  have m : K.A * core_arithmetic_le_lem_90 (tensor_liouville_eq_lem K * Jᵀ) (K.B * J') = 0 := Matrix.ext fun i p => congrFun (matrix_linear_eq_zero_lem_1562 K
    (x := ad D.L ℂ (K.B *ᵥ J'ᵀ p.1) *ᵥ tensor_liouville_eq_lem K *ᵥ J p.2) (by
      have := congrArg (· *ᵥ tensor_liouville_eq_lem K *ᵥ J p.2) (matrix_linear_eq_lem_4996 (L := D.L) (mvpoly_poly_eq_lem_10 D.y₀) (K.B *ᵥ J'ᵀ p.1))
      simp only [← PolynomialRingsNs280.artinGaloisDef_152.eq_1, matrix_linear_eq_zero_lem_130, matrix_linear_eq_zero_lem_1314, sub_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_1864, mulVec_smul, smul_mulVec, neg_smul, matrix_linear_eq_lem_11984,
        neg_mulVec, eq_sub_iff_add_eq, neg_add_cancel] at this
      rw [← this, mulVec_zero, smul_zero])) i
  rw [R, mul_fromCols, mul_fromCols, a, m, matrix_eq_lem_1374 K.matrixLinearDef_184.1, Matrix.one_mul]
theorem matrix_linear_eq_lem_3424 (x : IsPolynomialRingsEqPred490 D.n ℂ) (i b : Fin K.N) : x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ (core_arithmetic_le_lem_90 (tensor_liouville_eq_lem K * Jᵀ) (K.B * J'))ᵀ (i, b) =
    (J * (K.A * ad D.L ℂ x * K.B) * J') b i := by
  show x ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℂ *ᵥ ad D.L ℂ (K.B *ᵥ J'ᵀ i) *ᵥ tensor_liouville_eq_lem K *ᵥ J b = (J b ᵥ* (K.A * ad D.L ℂ x * K.B)) ⬝ᵥ J'ᵀ i
  rw [← neg_neg (x ⬝ᵥ _), ← matrix_eq_lem_1636, matrix_eq_lem_1910, neg_dotProduct, neg_neg, matrix_linear_eq_lem_2948, ← dotProduct_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, ← matrix_eq_lem_2918, ← mulVec_mulVec, dotProduct_mulVec (J b), vecMul_transpose]
variable (j : J' * J = 1)
include j
theorem sum_eq_zero_lem_224 : ∑ i, (core_arithmetic_le_lem_90 (tensor_liouville_eq_lem K * Jᵀ) (K.B * J'))ᵀ (i, i) = (I / 2) • mvpoly_poly_eq_lem_10 D.y₀ := by
  rw [← one_mulVec (∑ _, _), ← one_mulVec (_ • _), ← linear_recurrence_eq_lem_500, ← mulVec_mulVec, ← mulVec_mulVec]
  refine congrArg _ (dotProduct_eq _ _ fun x => ?_)
  have t : (D.artinGaloisDef_152 D.y₀ * D.artinGaloisDef_152 D.y₀ * ad D.L ℂ x).trace = 0 := by
    have a : ∀ u, (ad D.L ℂ u)ᵀ = -(matrix_linear_mem_lem_2370 D.L ℂ * (ad D.L ℂ u * (matrix_linear_mem_lem_2370 D.L ℂ)⁻¹)) := fun u => by
      rw [← mul_assoc, ← neg_mul, ← matrix_linear_eq_lem_290, mul_assoc, linear_recurrence_eq_lem_486, mul_one]
    have := trace_transpose (D.artinGaloisDef_152 D.y₀ * D.artinGaloisDef_152 D.y₀ * ad D.L ℂ x)
    simp only [transpose_mul, PolynomialRingsNs280.artinGaloisDef_152, a, neg_mul, mul_neg, neg_neg, mul_assoc, matrix_eq_lem_1374 linear_recurrence_eq_lem_500, one_mul, trace_neg] at this
    rw [trace_mul_comm] at this
    simp only [mul_assoc, linear_recurrence_eq_lem_500, mul_one] at this
    rw [trace_mul_comm, mul_assoc] at this
    rw [mul_assoc]; exact self_eq_neg.1 this.symm
  rw [dotProduct_comm, dotProduct_comm _ x, mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, matrix_linear_eq_lem_2948, matrix_linear_eq_lem_12614]
  simp only [matrix_linear_eq_lem_3424]
  show (J * (K.A * ad D.L ℂ x * K.B) * J').trace = _
  rw [trace_mul_comm, matrix_eq_lem_1374 j, one_mul, trace_mul_comm, ← Matrix.mul_assoc, K.matrixLinearDef_184.2, PolynomialRingsNs280.pm, smul_mul_assoc, sub_mul, sq, trace_smul,
    trace_sub, t, smul_mul_assoc, trace_smul, PolynomialRingsNs280.artinGaloisDef_152]
  simp only [smul_eq_mul]; ring
theorem matrix_linear_eq_lem_11284 : S' (tensor_liouville_eq_lem K * Jᵀ) (K.B * J') = (matrix_linear_mem_lem_2370 D.L ℂ)⁻¹ * (of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ *
    ad D.L ℂ (Pi.single j 1)).trace) - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.mvpoly_poly_coeff_ne_zero_lem D.y₀) := by
  have m : matrix_linear_mem_lem_2370 D.L ℂ * (core_arithmetic_le_lem_90 (tensor_liouville_eq_lem K * Jᵀ) (K.B * J') * (((core_arithmetic_le_lem_90 (tensor_liouville_eq_lem K * Jᵀ) (K.B * J')).submatrix id Prod.swap)ᵀ * matrix_linear_mem_lem_2370 D.L ℂ)) =
      of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace := by
    have c : ∀ a p, (matrix_linear_mem_lem_2370 D.L ℂ * core_arithmetic_le_lem_90 (tensor_liouville_eq_lem K * Jᵀ) (K.B * J') : MatrixLinearNs2886 D _) a p =
        (J * (K.A * ad D.L ℂ (Pi.single a 1) * K.B) * J') p.2 p.1 := fun a p => by
      rw [← matrix_linear_eq_lem_3424, single_one_dotProduct]; rfl
    conv_lhs => rw [← Matrix.mul_assoc]; rhs; rw [← matrix_eq_zero_lem_248, ← transpose_mul, matrix_linear_eq_lem_698]
    ext a a'
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    simp only [transpose_apply, submatrix_apply, id, c, Prod.swap]
    show ((J * (K.A * ad D.L ℂ (Pi.single a 1) * K.B) * J') * (J * (K.A * ad D.L ℂ (Pi.single a' 1) * K.B) * J')).trace = _
    rw [← mul_assoc, trace_mul_comm, of_apply, ← K.matrixLinearDef_184.2]
    simp only [Matrix.mul_assoc, matrix_eq_lem_1374 j, Matrix.one_mul]
    rw [trace_mul_comm K.B]
    simp only [Matrix.mul_assoc]
  have t : Jᵀ * J'ᵀ = 1 := by rw [← transpose_mul, j, transpose_one]
  rw [← m, matrix_eq_lem_1374 linear_recurrence_eq_lem_500, one_mul, S', R, R', transpose_fromCols, transpose_fromCols, fromRows_mul, fromRows_mul, fromCols_mul_fromRows,
    fromCols_mul_fromRows]
  simp only [transpose_smul, transpose_mul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, matrix_eq_lem_1374 t, matrix_eq_lem_1374 j,
    Matrix.one_mul, matrix_eq_lem_310, matrix_eq_lem_2918, K.matrixLinearDef_184.2]
  module
omit j

structure CoreArithmeticNs2922 (e Ψ : CoreArithmeticNs1920 D.n ℂ) : Prop where
  complexAnalyticDef_42 : e * e = e
  c : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e
  sumDef_200 : e * D.artinGaloisDef_152 D.y₀ = 0
  mvpolyPolyIdealDef_138 : Ψ * ((matrix_linear_mem_lem_2370 D.L ℂ)⁻¹ * (of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
    e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.mvpoly_poly_coeff_ne_zero_lem D.y₀)) = 1
structure ArtinGaloisNs1088 (e g g' : CoreArithmeticNs1920 D.n ℂ) (J J' : CoreArithmeticNs1920 N ℂ) : Prop where
  hm : MatrixLinearNs2814 D.L g
  gg : g * g' = 1
  combinatoricsGraphDef_306 : J' * J = 1
  eg : e * g = e ∧ g * e = e
def SchemesCurvesNs400 (e g : CoreArithmeticNs1920 D.n ℂ) (J J' : CoreArithmeticNs1920 K.N ℂ) : MatrixLinearNs2886 D (LinearRecurrenceNs138 K.N ⊕ Fin D.n) := fromCols (R (g * (tensor_liouville_eq_lem K * Jᵀ)) (g * (K.B * J'))) e
def matrixDef_442 (e Ψ g g' : CoreArithmeticNs1920 D.n ℂ) (J J' : CoreArithmeticNs1920 K.N ℂ) : Matrix (LinearRecurrenceNs138 K.N ⊕ Fin D.n) (Fin D.n) ℂ :=
  fromRows ((R' (g * (tensor_liouville_eq_lem K * Jᵀ)) (g * (K.B * J')))ᵀ * matrix_linear_mem_lem_2370 D.L ℂ * (g * Ψ * g')) e
def CoreArithmeticNs38 : Matrix (LinearRecurrenceNs138 K.N ⊕ Fin D.n) (LinearRecurrenceNs138 K.N ⊕ Fin D.n) ℂ := diagonal (Sum.elim (Sum.elim (Sum.elim 1 0) 1) 1)
def ArtinGaloisNs46 : Matrix (LinearRecurrenceNs138 K.N ⊕ Fin D.n) (Fin D.n) ℂ := fromRows (fromRows (fromRows (K.Bᵀ * matrix_linear_mem_lem_2370 D.L ℂ) 0) 0) 0
theorem matrix_eq_lem_1780 : ArtinGaloisNs46 K * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = ArtinGaloisNs46 K := by
  simp only [ArtinGaloisNs46, fromRows_mul, Matrix.zero_mul, ← matrix_eq_lem_310 K, matrix_eq_lem_1374 (matrix_eq_lem_2672 K), Matrix.one_mul]

end PureShimuraBounds.PolynomialRingsNs120.ArtinGaloisNs1316
