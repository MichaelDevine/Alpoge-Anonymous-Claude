import Proofs.Matrix.MatrixDetSubgroup7

set_option autoImplicit false
noncomputable section
namespace AuxNs383.AuxStruct247
open Matrix Complex
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5458 aux_sym_47 den auxDef_6068 aux_sym_5808 aux_sym_822)
variable {g : ℕ}

theorem aux_decl_370 {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem aux_sym_341 {n : Type} [DecidableEq n] : (1 : Matrix n n ℝ).map ofReal = 1 := Matrix.map_one _ ofReal_zero ofReal_one
def aux_sym_373 (u : AuxNs196 g ℝ) (τ : aux_sym_3628 g) : aux_sym_3628 g := (u.map ofReal).toBlocks₁₁ * τ + (u.map ofReal).toBlocks₁₂
theorem aux_sym_6674 (u : AuxNs196 g ℝ) (τ : aux_sym_3628 g) : u.map ofReal * fromRows τ (1 : aux_sym_3628 g) = fromRows (aux_sym_373 u τ) (auxDef_13675 u τ) := by
  conv_lhs => rw [← fromBlocks_toBlocks (u.map ofReal)]
  rw [fromBlocks_mul_fromRows, mul_one, mul_one]; rfl
theorem aux_sym_198 (A B : aux_sym_3628 g) : fromCols A (1 : aux_sym_3628 g) * J (Fin g) ℂ * fromRows B (1 : aux_sym_3628 g) = B - A := by
  rw [Matrix.mul_assoc, J, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp [neg_add_eq_sub]
theorem aux_sym_3752 {τ : aux_sym_3628 g} (h : τ.IsSymm) : τ - τᴴ = (2 * I) • (τ.map im).map ofReal := by
  ext i j
  simp only [Matrix.sub_apply, conjTranspose_apply, h.apply i j, Matrix.smul_apply, map_apply, smul_eq_mul]
  exact (sub_conj _).trans (by push_cast; ring)
theorem det_complex_of_matrix_lem_18 {E n : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype n] [DecidableEq n] {A : E → Matrix n n ℂ}
    (h : ∀ i j, Differentiable ℂ fun x => A x i j) : Differentiable ℂ fun x => (A x).det := by
  simp only [det_apply']
  exact Differentiable.fun_sum fun σ _ x =>
    ((HasFDerivAt.finsetProd fun i _ => (h _ _ x).hasFDerivAt).differentiableAt).const_mul _

theorem aux_sym_216 (l1 : aux_sym_9078.AuxNs382) {u : AuxNs196 g ℝ} (hu : u ∈ symplecticGroup (Fin g) ℝ) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) :
    IsUnit (auxDef_13675 u τ).det ∧ aux_sym_4719 u τ ∈ aux_sym_5808 g ∧ aux_sym_822 (aux_sym_4719 u τ) = u * aux_sym_822 τ * u⁻¹ ∧
      ‖(auxDef_13675 u τ).det‖ ^ 2 * ((aux_sym_4719 u τ).map im).det = (τ.map im).det := by
  obtain ⟨-, -, p, -, c⟩ := (l1 g).1 τ h
  have d := SymplecticGroup.symplectic_det hu
  have s := SymplecticGroup.mem_iff'.1 hu
  have aux_sym_1850 : u⁻¹.map ofReal * (u.map ofReal * fromRows τ (1 : aux_sym_3628 g)) = fromRows τ (1 : aux_sym_3628 g) := by
    rw [← Matrix.mul_assoc, ← aux_decl_370, nonsing_inv_mul _ d, aux_sym_341, Matrix.one_mul]
  have e : (u * aux_sym_822 τ * u⁻¹).map ofReal * fromRows (aux_sym_373 u τ) (auxDef_13675 u τ) = I • fromRows (aux_sym_373 u τ) (auxDef_13675 u τ) := by
    rw [← aux_sym_6674, aux_decl_370, aux_decl_370, Matrix.mul_assoc, aux_sym_1850, Matrix.mul_assoc, (c _).2 rfl, Matrix.mul_smul]
  have p' : (-(J (Fin g) ℝ * (u * aux_sym_822 τ * u⁻¹))).PosDef := by
    convert p.conjTranspose_mul_mul_same (B := u⁻¹)
      (mulVec_injective_iff_isUnit.2 (isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 d))) using 1
    have : u⁻¹ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * u := by
      nth_rewrite 1 [← s]
      rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_nonsing_inv _ d, transpose_one, one_mul]
    rw [conjTranspose_eq_transpose_of_trivial, aux_sym_9078.aux_sym_9137, mul_neg, neg_mul, ← mul_assoc u⁻¹ᵀ, this]
    simp only [mul_assoc]
  generalize u * aux_sym_822 τ * u⁻¹ = Y at e p'
  have aux_sym_10818 : Y.toBlocks₂₁.PosDef := by
    convert p'.submatrix Sum.inl_injective using 1
    ext i j; simp [J, mul_apply, toBlocks₂₁, one_apply]
  have e2 : Y.toBlocks₂₁.map ofReal * aux_sym_373 u τ + Y.toBlocks₂₂.map ofReal * auxDef_13675 u τ = I • auxDef_13675 u τ := by
    rw [← fromBlocks_toBlocks (Y.map ofReal), fromBlocks_mul_fromRows] at e
    exact congrArg toRows₂ e
  obtain ⟨σ, aux_sym_7858, aux_sym_755⟩ : ∃ σ : aux_sym_3628 g, aux_sym_373 u τ = σ * auxDef_13675 u τ ∧ σ.map im = Y.toBlocks₂₁⁻¹ :=
    ⟨I • Y.toBlocks₂₁⁻¹.map ofReal - (Y.toBlocks₂₁⁻¹ * Y.toBlocks₂₂).map ofReal, by
      rw [aux_decl_370, sub_mul, smul_mul_assoc, ← mul_smul_comm, ← e2, mul_add, mul_assoc, add_sub_cancel_right, ← mul_assoc,
        ← aux_decl_370, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 aux_sym_10818.isUnit), aux_sym_341, one_mul], by ext; simp⟩
  have aux_sym_6595 : u.map ofReal * fromRows τ (1 : aux_sym_3628 g) = fromRows σ (1 : aux_sym_3628 g) * auxDef_13675 u τ := by
    rw [aux_sym_6674, fromRows_mul, one_mul, aux_sym_7858]
  have q : IsUnit (auxDef_13675 u τ).det := by
    rw [aux_sym_6595, ← Matrix.mul_assoc, aux_sym_6674, fromRows_mul] at aux_sym_1850
    exact isUnit_det_of_left_inverse (congrArg toRows₂ aux_sym_1850)
  have q' := (isUnit_iff_isUnit_det _).2 q
  rw [show aux_sym_4719 u τ = σ from (congrArg (· * _) aux_sym_7858).trans (mul_nonsing_inv_cancel_right _ _ q)]
  have k : ∀ A B Q : aux_sym_3628 g, fromCols A (1 : aux_sym_3628 g) * uᵀ.map ofReal = Q * fromCols B (1 : aux_sym_3628 g) →
      Q * (σ - B) * auxDef_13675 u τ = τ - A := fun A B Q a => by
    rw [← aux_sym_198, ← aux_sym_198, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a, Matrix.mul_assoc, ← aux_sym_6595]
    nth_rewrite 2 [← map_J _ ofRealHom]
    rw [← s]
    erw [aux_decl_370, aux_decl_370, map_J _ ofRealHom]
    simp only [Matrix.mul_assoc]
  have aux_sym_1691 := k τᵀ σᵀ (auxDef_13675 u τ)ᵀ (by
    simpa only [transpose_mul, transpose_fromRows, transpose_one, transpose_map] using congrArg transpose aux_sym_6595)
  have aux_sym_1369 := k τᴴ σᴴ (auxDef_13675 u τ)ᴴ (by
    have := congrArg conjTranspose aux_sym_6595
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_one,
      show (u.map ofReal)ᴴ = uᵀ.map ofReal by ext; simp] at this)
  rw [h.1.eq, sub_self, q'.mul_left_eq_zero, ((isUnit_transpose _).2 q').mul_right_eq_zero, sub_eq_zero] at aux_sym_1691
  have hσ : σ ∈ aux_sym_5808 g := ⟨aux_sym_1691.symm, aux_sym_755 ▸ aux_sym_10818.inv⟩
  refine ⟨q, hσ, ((((l1 g).1 σ hσ).2.2.2.2 _).1 ?_).symm, ?_⟩
  · rw [← aux_sym_6674, aux_sym_6595, ← Matrix.mul_assoc, ← Matrix.smul_mul] at e
    exact (mul_nonsing_inv_cancel_right _ _ q).symm.trans (by rw [e, mul_nonsing_inv_cancel_right _ _ q])
  · rw [aux_sym_3752 h.1, aux_sym_3752 hσ.1, mul_smul_comm, smul_mul_assoc] at aux_sym_1369
    have := congrArg det (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) aux_sym_1369)
    rw [det_mul, det_mul, det_conjTranspose, mul_right_comm, star_def, conj_mul'] at this
    erw [← ofRealHom.map_det, ← ofRealHom.map_det] at this
    exact ofReal_injective (by push_cast; exact this)

theorem aux_sym_10528 (l1 : aux_sym_9078.AuxNs382) : auxDef_8036 := by
  refine fun g => ⟨fun δ τ => ?_, fun δ => ?_, fun τ => ?_, fun u hu => ?_⟩
  · have : (aux_sym_833 δ).map ofReal = δ.1.map (Int.cast : ℤ → ℂ) := by ext; simp [aux_sym_833]
    simp only [aux_sym_4719, auxDef_13675, this]
    exact ⟨rfl, rfl⟩
  · have := congrArg (·.map (Int.castRingHom ℝ)) (SymplecticGroup.mem_iff'.1 δ.2)
    simp only [Matrix.map_mul, map_J] at this
    exact SymplecticGroup.mem_iff'.2 this
  · have := aux_sym_6674 1 τ
    rw [aux_sym_341, Matrix.one_mul, fromRows_ext_iff] at this
    change aux_sym_373 1 τ * _ = _
    rw [← this.1, ← this.2, inv_one, mul_one]
  have a : ∀ A B : aux_sym_3628 g, ∀ i j, Differentiable ℂ fun x : Fin g → Fin g → ℂ => (A * Matrix.of x + B) i j := fun A B i j => by
    simp only [Matrix.add_apply, mul_apply, of_apply]
    fun_prop
  have b : Differentiable ℂ fun x : Fin g → Fin g → ℂ => (auxDef_13675 u (Matrix.of x)).det := det_complex_of_matrix_lem_18 (a _ _)
  refine ⟨b.differentiableOn, fun p q => ?_, fun τ h => ?_⟩
  · simp only [aux_sym_8435, aux_sym_4719, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_apply (N := _ • _), Matrix.smul_apply, adjugate_apply,
      smul_eq_mul]
    refine DifferentiableOn.fun_sum fun k _ => (a _ _ _ _).differentiableOn.mul (.mul
      (b.differentiableOn.inv fun x h => (aux_sym_216 l1 hu h).1.ne_zero) (Differentiable.differentiableOn ?_))
    refine det_complex_of_matrix_lem_18 fun i j => ?_
    simp only [updateRow_apply]
    split_ifs
    exacts [differentiable_const _, a _ _ _ _]
  · obtain ⟨q, c1, c2, aux_sym_10146⟩ := aux_sym_216 l1 hu h
    refine ⟨c1, c2, aux_sym_10146, fun v _ => ?_⟩
    have := aux_sym_6674 (v * u) τ
    rw [aux_decl_370, Matrix.mul_assoc, aux_sym_6674, ← nonsing_inv_mul_cancel_right _ (aux_sym_373 u τ) q] at this
    nth_rewrite 3 [← one_mul (auxDef_13675 u τ)] at this
    rw [← fromRows_mul, ← Matrix.mul_assoc, aux_sym_6674, fromRows_mul, fromRows_ext_iff] at this
    refine ⟨?_, this.2.symm⟩
    change aux_sym_373 _ _ * _ = aux_sym_373 _ _ * _
    rw [← this.1, ← this.2, Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ q]
    rfl

end AuxNs383.AuxStruct247
