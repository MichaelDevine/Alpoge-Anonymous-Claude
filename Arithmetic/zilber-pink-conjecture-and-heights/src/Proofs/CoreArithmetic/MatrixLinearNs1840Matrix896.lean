import Proofs.MatrixLinear.MatrixLinearNs1840CoeffDegSum
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
open Matrix Complex MatrixLinearNs2372 Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 MatrixLinearNs2678 CoreArithmeticNs908 MatrixLinearNs42 ConvexMeasureNs1988 ConvexMeasureNs104 Eqv complexAnalyticDef_72)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108.G

def matrixDef_896 (T : ArtinGaloisNs1088 (g + r)) : OptimalSubvarieties.MatrixLinearNs2262 g r ℂ := fromRows (submoduleDef_176 T) 0
def PolynomialRingsNs1186 (P : Fin r → Fin r → AbelianHeightsNs14 g ℂ) (b : OptimalSubvarieties.MatrixLinearNs2262 g r ℂ) (T : ArtinGaloisNs1088 (g + r)) : Matrix (Fin g) (Fin r) ℂ :=
  matrixDef_792 (tau_2 T) * (matrixDef_896 T - b - MatrixLinearNs98 P (matrixDef_896 T - b))
def MatrixLinearNs1124 (P : Fin r → Fin r → AbelianHeightsNs14 g ℂ) (b : OptimalSubvarieties.MatrixLinearNs2262 g r ℂ) (c : MatrixLinearNs1734 r ℂ) (T : ArtinGaloisNs1088 (g + r)) : MatrixLinearNs1734 r ℂ :=
  T.submatrix (Fin.natAdd g) (Fin.natAdd g) - c + (2 : ℂ)⁻¹ • matrixLinearDef_962 (matrixDef_896 T - b) (MatrixLinearNs98 P (matrixDef_896 T - b) + b)

theorem matrix_linear_eq_of_matrix_lem_184 (τ : ArtinGaloisNs1088 g) (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ) (s : ArtinGaloisNs1088 r) : submoduleDef_176 (IsConvexMeasureExistsPred2 τ v s) = matrixDef_792 τ * matrixMatrixDef_14 v := by
  ext i j
  simp [submoduleDef_176, IsConvexMeasureExistsPred2]
theorem matrix_abs_lt_lem_14 (v : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ) : matrixMatrixDef_14 v = fromRows (matrixMatrixDef_14 v.toRows₁) (matrixMatrixDef_14 v.toRows₂) := by ext (i | i) j <;> rfl
theorem matrix_eq_zero_lem_76 {τ : ArtinGaloisNs1088 g} (h : τ.IsSymm) : matrixDef_792 τ = (matrixDef_106 τ)ᵀ * J (Fin g) ℂ := by
  rw [matrixDef_106, transpose_fromRows, Matrix.J, fromCols_mul_fromBlocks, h.eq, matrixDef_792]
  simp
theorem core_arithmetic_eq_zero_lem_84 (l1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) {x : AbelianHeightsNs14 g ℝ} (hx : artinGaloisDef_132 τ * x = x * artinGaloisDef_132 τ) :
    matrixDef_792 τ * matrixMatrixDef_14 x * matrixDef_106 τ = 0 := by
  obtain ⟨-, h2, -, -, h5⟩ := (l1 g).1 τ h
  have e1 : matrixMatrixDef_14 (artinGaloisDef_132 τ) * matrixDef_106 τ = I • matrixDef_106 τ := (h5 _).2 rfl
  have e2 : (matrixMatrixDef_14 (artinGaloisDef_132 τ))ᵀ * J (Fin g) ℂ = -(J (Fin g) ℂ * matrixMatrixDef_14 (artinGaloisDef_132 τ)) := by
    have := congrArg matrixMatrixDef_14 h2
    rw [tensor_liouville_eq_lem_414, matrix_eq_lem_692, matrix_eq_lem_692, show matrixMatrixDef_14 (J (Fin g) ℝ) = J (Fin g) ℂ from abs_lt_lem_276 ofRealHom,
      show matrixMatrixDef_14 (0 : AbelianHeightsNs14 g ℝ) = 0 by ext; simp [matrixMatrixDef_14]] at this
    exact eq_neg_of_add_eq_zero_left this
  have matrix_linear_eq_lem_9940 : matrixDef_792 τ * matrixMatrixDef_14 (artinGaloisDef_132 τ) = -(I • matrixDef_792 τ) := by
    rw [matrix_eq_zero_lem_76 h.1, ← Matrix.smul_mul, ← transpose_smul, ← e1, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, e2,
      Matrix.mul_neg, neg_neg]
  have matrix_linear_eq_lem_662 := congrArg (fun y => matrixDef_792 τ * matrixMatrixDef_14 y * matrixDef_106 τ) hx
  simp only [matrix_eq_lem_692] at matrix_linear_eq_lem_662
  rw [← Matrix.mul_assoc, matrix_linear_eq_lem_9940, ← Matrix.mul_assoc, Matrix.mul_assoc _ (matrixMatrixDef_14 (artinGaloisDef_132 τ)), e1, Matrix.neg_mul, Matrix.neg_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, neg_eq_iff_add_eq_zero, ← add_smul] at matrix_linear_eq_lem_662
  exact (smul_eq_zero.1 matrix_linear_eq_lem_662).resolve_left (by rw [← two_mul]; exact mul_ne_zero two_ne_zero I_ne_zero)

theorem polynomial_rings_eq_lem_2166 (l1 : coefficientNorm) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (P : Fin r → Fin r → AbelianHeightsNs14 g ℚ)
    (hP : ∀ j k, artinGaloisDef_132 (tau_2 T) * submoduleMatrixMatrixDef_2 (P j k) = submoduleMatrixMatrixDef_2 (P j k) * artinGaloisDef_132 (tau_2 T)) (b : OptimalSubvarieties.MatrixLinearNs2262 g r ℂ) (c : MatrixLinearNs1734 r ℂ) :
    PolynomialRingsNs1186 (fun j k => coeff_deg_sum_mem_lem (P j k)) b T = matrixDef_792 (tau_2 T) * (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) - b - matrixLinearDef_1206 (fun j k => coeff_deg_sum_mem_lem (P j k)) (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) - b)) ∧
    (matrixLinearDef_1206 (fun j k => coeff_deg_sum_mem_lem (P j k)) (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) - b) = matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) - b → ∃ f, MatrixLinearNs1124 (fun j k => coeff_deg_sum_mem_lem (P j k)) b c T =
      matrixLinearDef_1370 T - (c + (2 : ℂ)⁻¹ • matrixDef_206 ℂ b (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T))) -
        (2 : ℂ)⁻¹ • matrixDef_206 ℂ (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) - b) (matrixLinearDef_1206 (fun j k => coeff_deg_sum_mem_lem (P j k)) f)) := by
  have hτ : tau_2 T ∈ absDef_314 g := hT.2
  have hz : submoduleDef_176 T = matrixDef_792 (tau_2 T) * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) := by
    conv_lhs => rw [← ((abelian_heights_eq_lem_2914 g r).1 T hT).1]
    exact matrix_linear_eq_of_matrix_lem_184 _ _ _
  have h1 : matrixDef_896 T = matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) - matrixDef_106 (tau_2 T) * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T).toRows₂ := by
    rw [matrixDef_896, hz, matrixDef_792, matrixDef_106, fromRows_mul]
    conv_lhs => rw [matrix_abs_lt_lem_14, fromCols_mul_fromRows]
    ext (i | i) j
    · simp only [fromRows_apply_inl, Matrix.one_mul, Matrix.neg_mul, Matrix.sub_apply, ← sub_eq_add_neg]; rfl
    · simp only [fromRows_apply_inr, Matrix.one_mul, Matrix.sub_apply, Matrix.zero_apply]; exact (sub_self _).symm
  have h2 : matrixDef_792 (tau_2 T) * (matrixDef_106 (tau_2 T) * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T).toRows₂) = 0 := by
    rw [← Matrix.mul_assoc, matrixDef_792, matrixDef_106, fromCols_mul_fromRows]
    simp
  have h3 : matrixDef_792 (tau_2 T) * matrixLinearDef_1206 (fun j k => coeff_deg_sum_mem_lem (P j k)) (matrixDef_106 (tau_2 T) * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T).toRows₂) = 0 := by
    change matrixDef_792 (tau_2 T) * MatrixLinearNs98 _ _ = 0
    simp only [MatrixLinearNs98, Matrix.mul_sum, ← Matrix.mul_assoc, ← matrix_eq_lem_1002, core_arithmetic_eq_zero_lem_84 l1 hτ (hP _ _), Matrix.zero_mul,
      Finset.sum_const_zero]
  have h4 : T.submatrix (Fin.natAdd g) (Fin.natAdd g) = matrixLinearDef_1370 T - (2 : ℂ)⁻¹ • matrixDef_206 ℂ (matrixDef_896 T) (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T)) := by
    rw [← core_arithmetic_eq_lem_25068, matrixLinearDef_962, matrixDef_896, matrix_abs_lt_lem_14, matrix_linear_eq_of_matrix_lem_752, matrix_linear_eq_of_matrix_lem_752, matrixLinearDef_1370]
    simp
  have h5 : matrixDef_206 ℂ (matrixDef_106 (tau_2 T) * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T).toRows₂)
      (matrixLinearDef_1206 (fun j k => coeff_deg_sum_mem_lem (P j k)) (matrixDef_106 (tau_2 T) * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T).toRows₂)) = 0 :=
    matrix_linear_eq_zero_lem_1008 (by rw [transpose_mul, Matrix.mul_assoc _ (matrixDef_106 _)ᵀ, ← matrix_eq_zero_lem_76 hτ.1, Matrix.mul_assoc, h3, Matrix.mul_zero])
  have core_arithmetic_eq_lem_23628 : matrixDef_896 T - b = matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) - b - matrixDef_106 (tau_2 T) * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T).toRows₂ := by rw [h1]; abel
  refine ⟨?_, fun h => ⟨matrixDef_106 (tau_2 T) * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T).toRows₂, ?_⟩⟩
  · change matrixDef_792 _ * (_ - matrixLinearDef_1206 _ _) = _
    rw [core_arithmetic_eq_lem_23628, map_sub _ (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) - b)]
    simp only [Matrix.mul_sub, h2, h3, sub_zero]
  · change _ - c + _ • matrixDef_206 ℂ _ (matrixLinearDef_1206 _ _ + b) = _
    rw [h4, core_arithmetic_eq_lem_23628, map_sub (matrixLinearDef_1206 _) (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) - b), h, h1]
    simp only [map_sub, map_add, LinearMap.sub_apply, matrix_linear_eq_zero_lem_718, h5]
    module

theorem core_arithmetic_prop_lem_3424 (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (x : OptimalSubvarieties.MatrixLinearNs2262 g r ℝ) {X η : ℝ} (hX : 2 ≤ X) (hg : (g : ℝ) ≤ X)
    (hη : 0 ≤ η) (hc : AbelianHeightsNs314 X (artinGaloisDef_132 τ)) (hz : AbelianHeightsNs314 η (matrixDef_792 τ * matrixMatrixDef_14 x)) : AbelianHeightsNs314 (X ^ 3 * η) (matrixMatrixDef_14 x) := by
  obtain ⟨-, h1, h2, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 τ h x 0 isSymm_zero
  rw [polynomial_rings_eq_lem_2610, h1, matrix_linear_eq_of_matrix_lem_184, ← Matrix.mul_assoc] at h2
  have a1 : AbelianHeightsNs314 η ((matrixDef_792 τ * matrixMatrixDef_14 x).map re) := fun i j => (abs_re_le_norm _).trans (hz i j)
  have a2 : AbelianHeightsNs314 η ((matrixDef_792 τ * matrixMatrixDef_14 x).map im) := fun i j => (abs_im_le_norm _).trans (hz i j)
  have a3 : Fintype.card (Fin g) * (X * η) ≤ X * (X * η) :=
    mul_le_mul_of_nonneg_right (by simpa using hg) (by positivity)
  have polynomial_rings_le_lem_1128 : η + X * (X * η) ≤ X ^ 3 * η := by
    have : 1 + X * X ≤ X ^ 3 := by nlinarith
    nlinarith
  refine core_arithmetic_iff_of_matrix_lem_22.2 ?_
  rw [← h2]
  rintro (i | i) j
  · exact (matrix_eq_lem_338 a1 (norm_le_lem_362 (x := τ.map re * (τ.map im)⁻¹) (fun a b => hc (.inl a) (.inl b)) a2) i j).trans
      (by linarith)
  · exact (matrix_eq_lem_1328 (norm_le_lem_362 (x := (τ.map im)⁻¹) (fun a b => hc (.inr a) (.inl b)) a2) i j).trans (by linarith)

theorem core_arithmetic_prop_of_card_lem_4 {X : ℝ} (hX : 2 ≤ X) (hg : (Fintype.card (artinGaloisDef_1040 g) : ℝ) ≤ X) (hr : (Fintype.card (Fin r) : ℝ) ≤ X)
    {P : Fin r → Fin r → AbelianHeightsNs14 g ℂ} {b : OptimalSubvarieties.MatrixLinearNs2262 g r ℂ} {c : MatrixLinearNs1734 r ℂ} {T : ArtinGaloisNs1088 (g + r)} (hP : ∀ j k, AbelianHeightsNs314 (X ^ 1) (P j k))
    (hb : AbelianHeightsNs314 (X ^ 1) b) (hc : AbelianHeightsNs314 (X ^ 1) c) (hT : AbelianHeightsNs314 (X ^ 1) T) : AbelianHeightsNs314 (X ^ 10) (PolynomialRingsNs1186 P b T) ∧ AbelianHeightsNs314 (X ^ 14) (MatrixLinearNs1124 P b c T) := by
  have h0 : (1 : ℝ) ≤ X ^ 1 := by linarith [pow_one X]
  have hz : AbelianHeightsNs314 (X ^ 1) (matrixDef_896 T) := by
    rintro (i | i) j
    · exact hT _ _
    · exact norm_zero.le.trans (by linarith)
  have hy : AbelianHeightsNs314 (X ^ 2) (matrixDef_896 T - b) := artin_galois_le_lem_50 (matrix_eq_lem_338 hz hb) (matrix_card_le_lem_32 hX 1)
  have hs : ∀ j k : Fin r, AbelianHeightsNs314 (X ^ 0) (single k j (1 : ℂ)) := fun j k a b => by
    simp only [single, Matrix.of_apply]
    split_ifs <;> simp
  have ha : AbelianHeightsNs314 (X ^ 7) (MatrixLinearNs98 P (matrixDef_896 T - b)) :=
    sum_prop_of_matrix_card_lem hX hr fun j => sum_prop_of_matrix_card_lem hX hr fun k => matrix_linear_eq_lem_1178 hX hr (matrix_linear_eq_lem_1178 hX hg (hP j k) hy) (hs j k)
  have ho : AbelianHeightsNs314 (X ^ 1) (matrixDef_792 (tau_2 T)) := by
    rintro i (j | j)
    · exact (matrix_lt_lem_32 i j).trans h0
    · exact (norm_neg _).le.trans (hT _ _)
  have matrix_eq_zero_lem_168 : AbelianHeightsNs314 (X ^ 0) (J (Fin g) ℂ) := by
    rw [pow_zero]
    rintro (i | i) (j | j)
    · exact norm_zero.le.trans zero_le_one
    · exact matrix_eq_lem_1328 matrix_lt_lem_32 i j
    · exact matrix_lt_lem_32 i j
    · exact norm_zero.le.trans zero_le_one
  have hq : AbelianHeightsNs314 (X ^ 8) (MatrixLinearNs98 P (matrixDef_896 T - b) + b) := artin_galois_le_lem_50 (artin_galois_le_lem_500 ha (matrix_linear_le_of_matrix_lem_36 hX hb (by norm_num))) (matrix_card_le_lem_32 hX 7)
  have hk : AbelianHeightsNs314 (X ^ 13) (matrixLinearDef_962 (matrixDef_896 T - b) (MatrixLinearNs98 P (matrixDef_896 T - b) + b)) :=
    artin_galois_le_lem_50 (matrix_eq_lem_338 (matrix_linear_eq_lem_1178 hX hg (matrix_linear_eq_lem_1178 hX hg (matrix_eq_lem_958 hq) matrix_eq_zero_lem_168) hy) (matrix_linear_eq_lem_1178 hX hg (matrix_linear_eq_lem_1178 hX hg (matrix_eq_lem_958 hy) matrix_eq_zero_lem_168) hq))
      (matrix_card_le_lem_32 hX 12)
  refine ⟨matrix_linear_eq_lem_1178 hX hg ho (artin_galois_le_lem_50 (matrix_eq_lem_338 (matrix_linear_le_of_matrix_lem_36 hX hy (by norm_num)) ha) (matrix_card_le_lem_32 hX 7)),
    artin_galois_le_lem_50 (artin_galois_le_lem_500 (matrix_linear_le_of_matrix_lem_36 hX (artin_galois_le_lem_50 (matrix_eq_lem_338 (fun i j => hT _ _) hc) (matrix_card_le_lem_32 hX 1)) (by norm_num))
      fun i j => le_trans ?_ (hk i j)) (matrix_card_le_lem_32 hX 13)⟩
  rw [Matrix.smul_apply, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)

theorem core_arithmetic_eq_lem_12660 (P : Fin r → Fin r → AbelianHeightsNs14 g ℂ) (b : OptimalSubvarieties.MatrixLinearNs2262 g r ℂ) (c : MatrixLinearNs1734 r ℂ) : MatrixLinearNs1362 (PolynomialRingsNs1186 P b) ∧ MatrixLinearNs1362 (MatrixLinearNs1124 P b c) := by
  have hz : MatrixLinearNs1362 (matrixDef_896 : ArtinGaloisNs1088 (g + r) → _) := by
    rintro (i | i) j
    · exact fun _ h => h _ _
    · exact fun _ _ => differentiable_const _
  have hy := hz.core_arithmetic_prop_lem_12 (MatrixLinearNs1362.const b)
  have ha : MatrixLinearNs1362 fun T : ArtinGaloisNs1088 (g + r) => MatrixLinearNs98 P (matrixDef_896 T - b) :=
    MatrixLinearNs1362.core_arithmetic_prop_lem_8 fun j => MatrixLinearNs1362.core_arithmetic_prop_lem_8 fun k => ((MatrixLinearNs1362.const (P j k)).mul hy).mul (MatrixLinearNs1362.const _)
  have ho : MatrixLinearNs1362 fun T : ArtinGaloisNs1088 (g + r) => matrixDef_792 (tau_2 T) := by
    rintro i (j | j)
    · exact fun _ _ => differentiable_const _
    · exact fun _ h => (h _ _).neg
  have hq := ha.add (MatrixLinearNs1362.const b)
  exact ⟨ho.mul (hy.core_arithmetic_prop_lem_12 ha), ((MatrixLinearNs1362.sub' _ _).core_arithmetic_prop_lem_12 (MatrixLinearNs1362.const c)).add
    ((((hq.mvpoly_poly_eq_lem_4.mul (MatrixLinearNs1362.const _)).mul hy).core_arithmetic_prop_lem_12 ((hy.mvpoly_poly_eq_lem_4.mul (MatrixLinearNs1362.const _)).mul hq)).smul _)⟩

theorem val_eq_lem_8 (sqrtNormIntegralDef : ArtinGaloisNs94) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) : IsMatrixLinearIffPred118 := by
  intro g r b c 𝔥 B L 𝔮 hc ht hj T hT
  obtain ⟨e0, hs, -⟩ := (abelian_heights_eq_lem_2914 g r).1 T hT
  have hα : IsMatrixLinearMemPred2 (combinatorics_graph_eq_lem_20 1 b c) := (((log_sum_prod_exists_lem g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have hs' : (matrixLinearDef_1370 T - matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) (polynomial_rings_eq_lem_2610 T))).IsSymm := by
    refine hs.sub (IsSymm.map ((hc.map _).add (IsSymm.smul ?_ _)) _)
    simp only [Matrix.IsSymm, matrixLinearDef_962, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := (abelian_heights_eq_lem_2914 g r).2.1 (tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T - submoduleMatrixMatrixDef_2 b) _ hs'
  have e1 := polynomial_rings_le_lem_1056 1 (one_mem _) b c hc
  have t1 : toR (1 : AbelianHeightsNs14 g ℚ) = 1 := Matrix.map_one _ (by simp) (by simp)
  rw [((sqrtNormIntegralDef g).2.2.1 _).1, t1, Matrix.one_mul, sub_add_cancel, core_arithmetic_eq_lem_25068 _ (polynomial_rings_eq_lem_2610 T - submoduleMatrixMatrixDef_2 b), map_sub, matrix_linear_eq_zero_lem_718, sub_zero, ← core_arithmetic_eq_lem_25068,
    sub_add_cancel, e0] at e1
  have e2 := (((val_fld_4138 g r _ a1).2.1 𝔥 B L ht).1)
  rw [a2, a3, polynomial_rings_le_lem_1128] at e2
  rw [← e2]
  have hu : IsUnit (combinatorics_graph_eq_lem_20 1 b c).det := SymplecticGroup.symplectic_det hα.1
  constructor
  · intro h
    have hi := (val_fld_2816 g r _ hα).1
    have := (((val_fld_2816 g r _ hi).2.2.2 𝔮 (mk true 𝔥 B L) fun A => by
      rw [hj, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
        Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T hT).2.1 h
    rw [← congrArg (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 b c)⁻¹) e1, ← ((val_fld_1812 g r _ a1).2.2.2 _ hα).2.2 _ hi, nonsing_inv_mul _ hu,
      ((sqrtNormIntegralDef (g + r)).2.2.1 _).1] at this
    exact this
  · intro h
    have := (((val_fld_2816 g r _ hα).2.2.2 _ _ hj).2.2 _ a1).2.1 h
    rwa [e1] at this

end OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs1840
