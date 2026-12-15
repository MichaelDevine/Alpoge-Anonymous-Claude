import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex

variable {g : ℕ}

private abbrev tensorLiouvilleDef_4 (τ : ArtinGaloisNs1088 g) : Matrix (Fin g) (Fin g) ℝ := τ.map re
private abbrev matrixDef_288 (τ : ArtinGaloisNs1088 g) : Matrix (Fin g) (Fin g) ℝ := τ.map im

private lemma matrix_linear_eq_lem_7942 (τ : ArtinGaloisNs1088 g) : artinGaloisDef_132 τ = fromBlocks (tensorLiouvilleDef_4 τ * (matrixDef_288 τ)⁻¹)
    (-(matrixDef_288 τ + tensorLiouvilleDef_4 τ * (matrixDef_288 τ)⁻¹ * tensorLiouvilleDef_4 τ)) (matrixDef_288 τ)⁻¹
    (-((matrixDef_288 τ)⁻¹ * tensorLiouvilleDef_4 τ)) := rfl

private lemma matrix_det_eq_lem_162 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : IsUnit (matrixDef_288 τ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit

private lemma matrix_linear_mem_lem_774 {τ : ArtinGaloisNs1088 g} (h : τ.IsSymm) : (tensorLiouvilleDef_4 τ).IsSymm ∧ (matrixDef_288 τ).IsSymm :=
  ⟨h.map _, h.map _⟩

private lemma matrix_linear_eq_lem_12136 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : artinGaloisDef_132 τ * artinGaloisDef_132 τ = -1 := by
  have hu := matrix_det_eq_lem_162 h
  have h1 : matrixDef_288 τ * (matrixDef_288 τ)⁻¹ = 1 := mul_nonsing_inv _ hu
  have h2 : (matrixDef_288 τ)⁻¹ * matrixDef_288 τ = 1 := nonsing_inv_mul _ hu
  have h_eq_hyp_8490 (M : Matrix (Fin g) (Fin g) ℝ) : matrixDef_288 τ * ((matrixDef_288 τ)⁻¹ * M) = M := by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have h2' (M : Matrix (Fin g) (Fin g) ℝ) : (matrixDef_288 τ)⁻¹ * (matrixDef_288 τ * M) = M := by
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  rw [matrix_linear_eq_lem_7942, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, neg_zero]
  congr 1
  · simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, h1]
    abel
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
      h_eq_hyp_8490, h2, Matrix.mul_one, neg_neg]
    abel
  · simp only [Matrix.neg_mul, Matrix.mul_assoc]
    abel
  · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, h2, neg_neg]
    abel

private lemma matrix_linear_eq_lem_1844 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : PolynomialRingsNs660 (artinGaloisDef_132 τ) := by
  obtain ⟨hx, hy⟩ := matrix_linear_mem_lem_774 h.1
  have hw : ((matrixDef_288 τ)⁻¹)ᵀ = (matrixDef_288 τ)⁻¹ := by rw [transpose_nonsing_inv, hy.eq]
  rw [PolynomialRingsNs660, matrix_linear_eq_lem_7942, fromBlocks_transpose, J, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add, ← fromBlocks_zero]
  simp only [transpose_mul, transpose_add, transpose_neg, hw, hx.eq, hy.eq, Matrix.mul_assoc,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
    Matrix.neg_mul]
  congr 1 <;> abel

private lemma matrix_linear_eq_lem_3952 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : matrixMatrixDef_250 τ =
    (fromBlocks 1 (-tensorLiouvilleDef_4 τ) 0 1)ᵀ * fromBlocks (matrixDef_288 τ)⁻¹ 0 0 (matrixDef_288 τ) *
      fromBlocks 1 (-tensorLiouvilleDef_4 τ) 0 1 := by
  obtain ⟨hx, -⟩ := matrix_linear_mem_lem_774 h.1
  rw [matrixMatrixDef_250, matrix_linear_eq_lem_7942, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_neg]
  simp only [transpose_one, transpose_zero, transpose_neg, hx.eq, Matrix.mul_add,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, neg_neg, neg_zero]
  congr 1
  abel

private lemma matrix_linear_prop_of_matrix_lem_54 {m n : Type} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hA.1.fromBlocks (by simp) hD.1, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  have hv' : v ∘ Sum.inl ≠ 0 ∨ v ∘ Sum.inr ≠ 0 := by
    by_contra! hc
    exact core_arithmetic_eq_lem_15176 (funext fun i => by
      cases i with
      | inl i => exact congrFun hc.1 i
      | inr i => exact congrFun hc.2 i)
  have key : star v ⬝ᵥ (fromBlocks A 0 0 D) *ᵥ v =
      star (v ∘ Sum.inl) ⬝ᵥ A *ᵥ (v ∘ Sum.inl) + star (v ∘ Sum.inr) ⬝ᵥ D *ᵥ (v ∘ Sum.inr) := by
    rw [fromBlocks_mulVec]
    simp [dotProduct, Fintype.sum_sum_type]
  rw [key]
  rcases hv' with hv' | hv'
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hv')
      (hD.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos (hA.posSemidef.dotProduct_mulVec_nonneg _)
      (hD.dotProduct_mulVec_pos hv')

private lemma matrix_eq_lem_1654 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : (matrixMatrixDef_250 τ).PosDef := by
  have hP : IsUnit (fromBlocks (1 : Matrix (Fin g) (Fin g) ℝ) (-tensorLiouvilleDef_4 τ) 0
      (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact isUnit_one
  rw [matrix_linear_eq_lem_3952 h, ← conjTranspose_eq_transpose_of_trivial]
  exact (matrix_linear_prop_of_matrix_lem_54 h.2.inv h.2).conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr hP)

private lemma det_iff_lem_6 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : (matrixMatrixDef_250 τ).det = 1 := by
  rw [matrix_linear_eq_lem_3952 h, det_mul, det_mul, det_transpose, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
    det_one, det_nonsing_inv_mul_det _ (matrix_det_eq_lem_162 h), mul_one, one_mul, mul_one]

private lemma matrix_linear_iff_lem_752 (τ : ArtinGaloisNs1088 g) (A : AbelianHeightsNs14 g ℝ) :
    IsSubmoduleEqPred8 τ A ↔
      A * fromBlocks (matrixDef_288 τ) (tensorLiouvilleDef_4 τ) 0 1 = fromBlocks (tensorLiouvilleDef_4 τ) (-matrixDef_288 τ) 1 0 := by
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ {k : Type} (M : Matrix (Fin g ⊕ Fin g) k ℂ),
      (A.map ofReal * M).map re = A * M.map re :=
    fun M => by ext i j; simp [Matrix.mul_apply, Complex.re_sum]
  have core_arithmetic_eq_of_has_deriv_lem : ∀ {k : Type} (M : Matrix (Fin g ⊕ Fin g) k ℂ),
      (A.map ofReal * M).map im = A * M.map im :=
    fun M => by ext i j; simp [Matrix.mul_apply, Complex.im_sum]
  have schemes_curves_eq_lem_3492 : ∀ {k : Type} (M N : Matrix (Fin g ⊕ Fin g) k ℂ),
      M = N ↔ M.map re = N.map re ∧ M.map im = N.map im := fun M N => by
    refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ?_⟩
    ext i j
    exact Complex.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)
  have h_eq_hyp_680 : (fromRows τ (1 : ArtinGaloisNs1088 g)).map re = fromRows (tensorLiouvilleDef_4 τ) 1 := by
    ext i j; rcases i with i | i <;> simp [Matrix.one_apply, apply_ite]
  have h_eq_hyp_8104 : (fromRows τ (1 : ArtinGaloisNs1088 g)).map im = fromRows (matrixDef_288 τ) 0 := by
    ext i j; rcases i with i | i <;> simp [Matrix.one_apply, apply_ite]
  have hK : fromBlocks (matrixDef_288 τ) (tensorLiouvilleDef_4 τ) 0 (1 : Matrix (Fin g) (Fin g) ℝ) =
      fromCols (fromRows (matrixDef_288 τ) 0) (fromRows (tensorLiouvilleDef_4 τ) 1) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl
  have hR : fromBlocks (tensorLiouvilleDef_4 τ) (-matrixDef_288 τ) 1 (0 : Matrix (Fin g) (Fin g) ℝ) =
      fromCols (fromRows (tensorLiouvilleDef_4 τ) 1) (-fromRows (matrixDef_288 τ) 0) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
  have h_eq_hyp_6724 : (I • fromRows τ (1 : ArtinGaloisNs1088 g)).map re = -(fromRows τ (1 : ArtinGaloisNs1088 g)).map im := by
    ext i j; simp
  have h_eq_hyp_3978 : (I • fromRows τ (1 : ArtinGaloisNs1088 g)).map im = (fromRows τ (1 : ArtinGaloisNs1088 g)).map re := by
    ext i j; simp
  rw [IsSubmoduleEqPred8, schemes_curves_eq_lem_3492, core_arithmetic_eq_of_has_deriv_lem_2, core_arithmetic_eq_of_has_deriv_lem, h_eq_hyp_6724, h_eq_hyp_3978, h_eq_hyp_680, h_eq_hyp_8104, hK, hR, mul_fromCols, fromCols_inj.eq_iff]
  exact and_comm

private lemma matrix_linear_eq_lem_6254 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) :
    artinGaloisDef_132 τ * fromBlocks (matrixDef_288 τ) (tensorLiouvilleDef_4 τ) 0 1 =
      fromBlocks (tensorLiouvilleDef_4 τ) (-matrixDef_288 τ) 1 0 := by
  have h2 : (matrixDef_288 τ)⁻¹ * matrixDef_288 τ = 1 := nonsing_inv_mul _ (matrix_det_eq_lem_162 h)
  rw [matrix_linear_eq_lem_7942, fromBlocks_multiply]
  simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.mul_zero, add_zero, h2]
  congr 1 <;> abel

private lemma matrix_iff_lem_110 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (A : AbelianHeightsNs14 g ℝ) : IsSubmoduleEqPred8 τ A ↔ A = artinGaloisDef_132 τ := by
  have hK : IsUnit (fromBlocks (matrixDef_288 τ) (tensorLiouvilleDef_4 τ) 0 (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact matrix_det_eq_lem_162 h
  rw [matrix_linear_iff_lem_752, ← matrix_linear_eq_lem_6254 h]
  exact ⟨fun hA => hK.mul_left_injective hA, fun hA => hA ▸ rfl⟩

private lemma matrix_linear_eq_lem_7834 : Set.InjOn artinGaloisDef_132 (absDef_314 g) := by
  intro τ₁ h₁ τ₂ h₂ he
  rw [matrix_linear_eq_lem_7942, matrix_linear_eq_lem_7942, fromBlocks_inj] at he
  obtain ⟨hA, -, hC, -⟩ := he
  have core_arithmetic_eq_of_has_deriv_lem : matrixDef_288 τ₁ = matrixDef_288 τ₂ := by
    rw [← nonsing_inv_nonsing_inv _ (matrix_det_eq_lem_162 h₁), hC,
      nonsing_inv_nonsing_inv _ (matrix_det_eq_lem_162 h₂)]
  have core_arithmetic_eq_of_has_deriv_lem_2 : tensorLiouvilleDef_4 τ₁ = tensorLiouvilleDef_4 τ₂ := by
    have e1 : tensorLiouvilleDef_4 τ₁ = tensorLiouvilleDef_4 τ₁ * (matrixDef_288 τ₁)⁻¹ * matrixDef_288 τ₁ := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ (matrix_det_eq_lem_162 h₁), Matrix.mul_one]
    have e2 : tensorLiouvilleDef_4 τ₂ = tensorLiouvilleDef_4 τ₂ * (matrixDef_288 τ₂)⁻¹ * matrixDef_288 τ₂ := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ (matrix_det_eq_lem_162 h₂), Matrix.mul_one]
    rw [e1, e2, hA, core_arithmetic_eq_of_has_deriv_lem]
  ext i j
  exact Complex.ext (congrFun (congrFun core_arithmetic_eq_of_has_deriv_lem_2 i) j) (congrFun (congrFun core_arithmetic_eq_of_has_deriv_lem i) j)

private lemma cont_eq_lem_168 : ContinuousOn artinGaloisDef_132 (absDef_314 g) := by
  have core_arithmetic_eq_of_has_deriv_lem_2 : Continuous (tensorLiouvilleDef_4 : ArtinGaloisNs1088 g → _) := continuous_id.matrix_map continuous_re
  have core_arithmetic_eq_of_has_deriv_lem : Continuous (matrixDef_288 : ArtinGaloisNs1088 g → _) := continuous_id.matrix_map continuous_im
  have hinv : ContinuousOn (fun τ : ArtinGaloisNs1088 g => (matrixDef_288 τ)⁻¹) (absDef_314 g) := by
    have diff_det_eq_of_matrix_lem_6 : ContinuousOn (fun τ : ArtinGaloisNs1088 g => ((matrixDef_288 τ).det)⁻¹) (absDef_314 g) :=
      (core_arithmetic_eq_of_has_deriv_lem.matrix_det.continuousOn).inv₀ fun τ h => (matrix_det_eq_lem_162 h).ne_zero
    have := diff_det_eq_of_matrix_lem_6.smul (core_arithmetic_eq_of_has_deriv_lem.matrix_adjugate.continuousOn)
    refine this.congr fun τ _ => ?_
    show (τ.map im)⁻¹ = _
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [continuousOn_iff_continuous_domRestrict] at hinv ⊢
  have h_cont_hyp_12 : Continuous ((absDef_314 g).domRestrict (tensorLiouvilleDef_4 : ArtinGaloisNs1088 g → _)) :=
    core_arithmetic_eq_of_has_deriv_lem_2.comp continuous_subtype_val
  have h_cont_hyp_250 : Continuous ((absDef_314 g).domRestrict (matrixDef_288 : ArtinGaloisNs1088 g → _)) :=
    core_arithmetic_eq_of_has_deriv_lem.comp continuous_subtype_val
  show Continuous fun τ : absDef_314 g => fromBlocks (tensorLiouvilleDef_4 τ.1 * (matrixDef_288 τ.1)⁻¹)
    (-(matrixDef_288 τ.1 + tensorLiouvilleDef_4 τ.1 * (matrixDef_288 τ.1)⁻¹ * tensorLiouvilleDef_4 τ.1)) (matrixDef_288 τ.1)⁻¹
    (-((matrixDef_288 τ.1)⁻¹ * tensorLiouvilleDef_4 τ.1))
  exact Continuous.matrix_fromBlocks (h_cont_hyp_12.matrix_mul hinv)
    ((h_cont_hyp_250.add ((h_cont_hyp_12.matrix_mul hinv).matrix_mul h_cont_hyp_12)).neg) hinv (hinv.matrix_mul h_cont_hyp_12).neg

private lemma matrix_linear_eq_lem_6542 : (absDef_314 g).Nonempty := by
  refine ⟨I • (1 : ArtinGaloisNs1088 g), (isSymm_one (α := ℂ)).smul I, ?_⟩
  have : (I • (1 : ArtinGaloisNs1088 g)).map im = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [this]
  exact PosDef.one

theorem matrix_linear_eq_lem_7998 : coefficientNorm := fun _ =>
  ⟨fun _ h => ⟨matrix_linear_eq_lem_12136 h, matrix_linear_eq_lem_1844 h, matrix_eq_lem_1654 h, det_iff_lem_6 h, matrix_iff_lem_110 h⟩,
    matrix_linear_eq_lem_7834, cont_eq_lem_168, matrix_linear_eq_lem_6542⟩

end MatrixLinearNs2372
