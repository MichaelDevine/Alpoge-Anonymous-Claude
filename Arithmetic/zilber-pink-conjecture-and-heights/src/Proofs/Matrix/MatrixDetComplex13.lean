import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix Complex

variable {g : ℕ}

private abbrev auxDef_90 (τ : aux_sym_3628 g) : Matrix (Fin g) (Fin g) ℝ := τ.map re
private abbrev matrixDef_105 (τ : aux_sym_3628 g) : Matrix (Fin g) (Fin g) ℝ := τ.map im

private lemma aux_eq_lem_9296 (τ : aux_sym_3628 g) : aux_sym_822 τ = fromBlocks (auxDef_90 τ * (matrixDef_105 τ)⁻¹)
    (-(matrixDef_105 τ + auxDef_90 τ * (matrixDef_105 τ)⁻¹ * auxDef_90 τ)) (matrixDef_105 τ)⁻¹
    (-((matrixDef_105 τ)⁻¹ * auxDef_90 τ)) := rfl

private lemma det_lem_34 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : IsUnit (matrixDef_105 τ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit

private lemma aux_lem_9285 {τ : aux_sym_3628 g} (h : τ.IsSymm) : (auxDef_90 τ).IsSymm ∧ (matrixDef_105 τ).IsSymm :=
  ⟨h.map _, h.map _⟩

private lemma aux_eq_lem_14348 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_822 τ * aux_sym_822 τ = -1 := by
  have hu := det_lem_34 h
  have h1 : matrixDef_105 τ * (matrixDef_105 τ)⁻¹ = 1 := mul_nonsing_inv _ hu
  have h2 : (matrixDef_105 τ)⁻¹ * matrixDef_105 τ = 1 := nonsing_inv_mul _ hu
  have h_step_48525 (M : Matrix (Fin g) (Fin g) ℝ) : matrixDef_105 τ * ((matrixDef_105 τ)⁻¹ * M) = M := by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have h2' (M : Matrix (Fin g) (Fin g) ℝ) : (matrixDef_105 τ)⁻¹ * (matrixDef_105 τ * M) = M := by
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  rw [aux_eq_lem_9296, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, neg_zero]
  congr 1
  · simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, h1]
    abel
  · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
      h_step_48525, h2, Matrix.mul_one, neg_neg]
    abel
  · simp only [Matrix.neg_mul, Matrix.mul_assoc]
    abel
  · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, h2, neg_neg]
    abel

private lemma aux_lem_4450 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_2941 (aux_sym_822 τ) := by
  obtain ⟨hx, hy⟩ := aux_lem_9285 h.1
  have hw : ((matrixDef_105 τ)⁻¹)ᵀ = (matrixDef_105 τ)⁻¹ := by rw [transpose_nonsing_inv, hy.eq]
  rw [aux_sym_2941, aux_eq_lem_9296, fromBlocks_transpose, J, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add, ← fromBlocks_zero]
  simp only [transpose_mul, transpose_add, transpose_neg, hw, hx.eq, hy.eq, Matrix.mul_assoc,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
    Matrix.neg_mul]
  congr 1 <;> abel

private lemma aux_lem_9372 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_9137 τ =
    (fromBlocks 1 (-auxDef_90 τ) 0 1)ᵀ * fromBlocks (matrixDef_105 τ)⁻¹ 0 0 (matrixDef_105 τ) *
      fromBlocks 1 (-auxDef_90 τ) 0 1 := by
  obtain ⟨hx, -⟩ := aux_lem_9285 h.1
  rw [aux_sym_9137, aux_eq_lem_9296, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_neg]
  simp only [transpose_one, transpose_zero, transpose_neg, hx.eq, Matrix.mul_add,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, neg_neg, neg_zero]
  congr 1
  abel

private lemma of_matrix_lem_91 {m n : Type} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hA.1.fromBlocks (by simp) hD.1, fun v aux_sym_6589 => ?_⟩
  have hv' : v ∘ Sum.inl ≠ 0 ∨ v ∘ Sum.inr ≠ 0 := by
    by_contra! hc
    exact aux_sym_6589 (funext fun i => by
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

private lemma aux_lem_18015 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : (aux_sym_9137 τ).PosDef := by
  have hP : IsUnit (fromBlocks (1 : Matrix (Fin g) (Fin g) ℝ) (-auxDef_90 τ) 0
      (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact isUnit_one
  rw [aux_lem_9372 h, ← conjTranspose_eq_transpose_of_trivial]
  exact (of_matrix_lem_91 h.2.inv h.2).conjTranspose_mul_mul_same
    (mulVec_injective_iff_isUnit.mpr hP)

private lemma det_eq_lem_22 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : (aux_sym_9137 τ).det = 1 := by
  rw [aux_lem_9372 h, det_mul, det_mul, det_transpose, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
    det_one, det_nonsing_inv_mul_det _ (det_lem_34 h), mul_one, one_mul, mul_one]

private lemma aux_iff_lem_1236 (τ : aux_sym_3628 g) (A : AuxNs196 g ℝ) :
    auxDef_6068 τ A ↔
      A * fromBlocks (matrixDef_105 τ) (auxDef_90 τ) 0 1 = fromBlocks (auxDef_90 τ) (-matrixDef_105 τ) 1 0 := by
  have aux_sym_8919 : ∀ {k : Type} (M : Matrix (Fin g ⊕ Fin g) k ℂ),
      (A.map ofReal * M).map re = A * M.map re :=
    fun M => by ext i j; simp [Matrix.mul_apply, Complex.re_sum]
  have aux_sym_6739 : ∀ {k : Type} (M : Matrix (Fin g ⊕ Fin g) k ℂ),
      (A.map ofReal * M).map im = A * M.map im :=
    fun M => by ext i j; simp [Matrix.mul_apply, Complex.im_sum]
  have aux_sym_9549 : ∀ {k : Type} (M N : Matrix (Fin g ⊕ Fin g) k ℂ),
      M = N ↔ M.map re = N.map re ∧ M.map im = N.map im := fun M N => by
    refine ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ?_⟩
    ext i j
    exact Complex.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)
  have h_step_4177 : (fromRows τ (1 : aux_sym_3628 g)).map re = fromRows (auxDef_90 τ) 1 := by
    ext i j; rcases i with i | i <;> simp [Matrix.one_apply, apply_ite]
  have h_step_46486 : (fromRows τ (1 : aux_sym_3628 g)).map im = fromRows (matrixDef_105 τ) 0 := by
    ext i j; rcases i with i | i <;> simp [Matrix.one_apply, apply_ite]
  have hK : fromBlocks (matrixDef_105 τ) (auxDef_90 τ) 0 (1 : Matrix (Fin g) (Fin g) ℝ) =
      fromCols (fromRows (matrixDef_105 τ) 0) (fromRows (auxDef_90 τ) 1) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl
  have hR : fromBlocks (auxDef_90 τ) (-matrixDef_105 τ) 1 (0 : Matrix (Fin g) (Fin g) ℝ) =
      fromCols (fromRows (auxDef_90 τ) 1) (-fromRows (matrixDef_105 τ) 0) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
  have h_step_38607 : (I • fromRows τ (1 : aux_sym_3628 g)).map re = -(fromRows τ (1 : aux_sym_3628 g)).map im := by
    ext i j; simp
  have h_step_22498 : (I • fromRows τ (1 : aux_sym_3628 g)).map im = (fromRows τ (1 : aux_sym_3628 g)).map re := by
    ext i j; simp
  rw [auxDef_6068, aux_sym_9549, aux_sym_8919, aux_sym_6739, h_step_38607, h_step_22498, h_step_4177, h_step_46486, hK, hR, mul_fromCols, fromCols_inj.eq_iff]
  exact and_comm

private lemma aux_lem_14798 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) :
    aux_sym_822 τ * fromBlocks (matrixDef_105 τ) (auxDef_90 τ) 0 1 =
      fromBlocks (auxDef_90 τ) (-matrixDef_105 τ) 1 0 := by
  have h2 : (matrixDef_105 τ)⁻¹ * matrixDef_105 τ = 1 := nonsing_inv_mul _ (det_lem_34 h)
  rw [aux_eq_lem_9296, fromBlocks_multiply]
  simp only [Matrix.mul_assoc, Matrix.mul_one, Matrix.mul_zero, add_zero, h2]
  congr 1 <;> abel

private lemma aux_iff_lem_1282 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (A : AuxNs196 g ℝ) : auxDef_6068 τ A ↔ A = aux_sym_822 τ := by
  have hK : IsUnit (fromBlocks (matrixDef_105 τ) (auxDef_90 τ) 0 (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact det_lem_34 h
  rw [aux_iff_lem_1236, ← aux_lem_14798 h]
  exact ⟨fun hA => hK.mul_left_injective hA, fun hA => hA ▸ rfl⟩

private lemma aux_lem_18447 : Set.InjOn aux_sym_822 (aux_sym_5808 g) := by
  intro τ₁ h₁ τ₂ h₂ he
  rw [aux_eq_lem_9296, aux_eq_lem_9296, fromBlocks_inj] at he
  obtain ⟨hA, -, hC, -⟩ := he
  have aux_sym_6739 : matrixDef_105 τ₁ = matrixDef_105 τ₂ := by
    rw [← nonsing_inv_nonsing_inv _ (det_lem_34 h₁), hC,
      nonsing_inv_nonsing_inv _ (det_lem_34 h₂)]
  have aux_sym_8919 : auxDef_90 τ₁ = auxDef_90 τ₂ := by
    have e1 : auxDef_90 τ₁ = auxDef_90 τ₁ * (matrixDef_105 τ₁)⁻¹ * matrixDef_105 τ₁ := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ (det_lem_34 h₁), Matrix.mul_one]
    have e2 : auxDef_90 τ₂ = auxDef_90 τ₂ * (matrixDef_105 τ₂)⁻¹ * matrixDef_105 τ₂ := by
      rw [Matrix.mul_assoc, nonsing_inv_mul _ (det_lem_34 h₂), Matrix.mul_one]
    rw [e1, e2, hA, aux_sym_6739]
  ext i j
  exact Complex.ext (congrFun (congrFun aux_sym_8919 i) j) (congrFun (congrFun aux_sym_6739 i) j)

private lemma continuous_lem_97 : ContinuousOn aux_sym_822 (aux_sym_5808 g) := by
  have aux_sym_8919 : Continuous (auxDef_90 : aux_sym_3628 g → _) := continuous_id.matrix_map continuous_re
  have aux_sym_6739 : Continuous (matrixDef_105 : aux_sym_3628 g → _) := continuous_id.matrix_map continuous_im
  have hinv : ContinuousOn (fun τ : aux_sym_3628 g => (matrixDef_105 τ)⁻¹) (aux_sym_5808 g) := by
    have aux_sym_6395 : ContinuousOn (fun τ : aux_sym_3628 g => ((matrixDef_105 τ).det)⁻¹) (aux_sym_5808 g) :=
      (aux_sym_6739.matrix_det.continuousOn).inv₀ fun τ h => (det_lem_34 h).ne_zero
    have := aux_sym_6395.smul (aux_sym_6739.matrix_adjugate.continuousOn)
    refine this.congr fun τ _ => ?_
    show (τ.map im)⁻¹ = _
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [continuousOn_iff_continuous_domRestrict] at hinv ⊢
  have h_step_2675 : Continuous ((aux_sym_5808 g).domRestrict (auxDef_90 : aux_sym_3628 g → _)) :=
    aux_sym_8919.comp continuous_subtype_val
  have h_step_48710 : Continuous ((aux_sym_5808 g).domRestrict (matrixDef_105 : aux_sym_3628 g → _)) :=
    aux_sym_6739.comp continuous_subtype_val
  show Continuous fun τ : aux_sym_5808 g => fromBlocks (auxDef_90 τ.1 * (matrixDef_105 τ.1)⁻¹)
    (-(matrixDef_105 τ.1 + auxDef_90 τ.1 * (matrixDef_105 τ.1)⁻¹ * auxDef_90 τ.1)) (matrixDef_105 τ.1)⁻¹
    (-((matrixDef_105 τ.1)⁻¹ * auxDef_90 τ.1))
  exact Continuous.matrix_fromBlocks (h_step_2675.matrix_mul hinv)
    ((h_step_48710.add ((h_step_2675.matrix_mul hinv).matrix_mul h_step_2675)).neg) hinv (hinv.matrix_mul h_step_2675).neg

private lemma aux_nonempty_lem_50 : (aux_sym_5808 g).Nonempty := by
  refine ⟨I • (1 : aux_sym_3628 g), (isSymm_one (α := ℂ)).smul I, ?_⟩
  have : (I • (1 : aux_sym_3628 g)).map im = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [this]
  exact PosDef.one

theorem aux_lem_18853 : AuxNs382 := fun _ =>
  ⟨fun _ h => ⟨aux_eq_lem_14348 h, aux_lem_4450 h, aux_lem_18015 h, det_eq_lem_22 h, aux_iff_lem_1282 h⟩,
    aux_lem_18447, continuous_lem_97, aux_nonempty_lem_50⟩

end aux_sym_9078
