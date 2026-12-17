import Proofs.MvPolynomial.MvpolyMatrixSubmonoidLe
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_6091
open Matrix Complex Filter Topology Metric
open aux_sym_9078.aux_sym_5475 (aux_sym_8611 complexDef_360 sym aux_sym_1184 aux_sym_7103 auxDef_2809 aux_sym_10930 aux_sym_2041 auxDef_13176 AuxNs473 aux_sym_953 aux_sym_5466 MvpolySubgroupComplexStruct6 AuxNs14 aux_sym_10288 AuxNs285)
open MvPolynomial (eval)
variable {g : ℕ}

theorem aux_eq_lem_12344 (γ δ : aux_sym_5458 g) : aux_sym_2041 ℝ (γ * δ) = aux_sym_2041 ℝ γ * aux_sym_2041 ℝ δ := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem aux_eq_lem_1697 : aux_sym_2041 ℝ (1 : aux_sym_5458 g) = 1 := Matrix.map_one _ (by simp) (by simp)
theorem aux_eq_lem_304 (γ : aux_sym_5458 g) : (aux_sym_2041 ℝ γ)ᵀ * J (Fin g) ℝ * aux_sym_2041 ℝ γ = J (Fin g) ℝ := by
  have hm : ∀ a b : AuxNs196 g ℤ, (a * b).map (Int.cast : ℤ → ℝ) = a.map Int.cast * b.map Int.cast :=
    fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  have aux_sym_5952 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
  unfold aux_sym_2041
  rw [← aux_sym_5952, ← transpose_map, ← hm, ← hm, SymplecticGroup.mem_iff'.1 γ.2]

theorem aux_eq_lem_6098 (aux_sym_1247 : AuxNs459) (γ : aux_sym_5458 g) (τ : aux_sym_3628 g) (hτ : τ ∈ aux_sym_5808 g) (x : aux_sym_6975 g → ℝ) :
    aux_decl_70 (aux_sym_47 γ.1 τ) (aux_sym_2041 ℝ γ *ᵥ x) = aux_decl_70 τ x := by
  have e0 : toR (aux_sym_345 γ.1) = aux_sym_2041 ℝ γ := by ext i j; simp [toR, aux_sym_345, aux_sym_2041]
  have e1 : aux_sym_2041 ℝ γ⁻¹ * aux_sym_2041 ℝ γ = 1 := by rw [← aux_eq_lem_12344, inv_mul_cancel, aux_eq_lem_1697]
  have e := (((aux_sym_1247 g).2.2.2 _ ((aux_sym_1247 g).2.1 γ).1).2 τ hτ).2.1
  rw [← (aux_sym_1247 g).1, e0, inv_eq_left_inv e1] at e
  have aux_sym_7858 : (aux_sym_2041 ℝ γ)ᵀ * (aux_sym_9137 (aux_sym_47 γ.1 τ) * aux_sym_2041 ℝ γ) = aux_sym_9137 τ := by
    unfold aux_sym_9137
    rw [e]
    calc _ = -((aux_sym_2041 ℝ γ)ᵀ * J (Fin g) ℝ * aux_sym_2041 ℝ γ * aux_sym_822 τ * (aux_sym_2041 ℝ γ⁻¹ * aux_sym_2041 ℝ γ)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = _ := by rw [e1, aux_eq_lem_304, Matrix.mul_one]
  unfold aux_decl_70
  rw [← aux_sym_7858, mulVec_mulVec, ← mulVec_mulVec x (aux_sym_2041 ℝ γ)ᵀ, dotProduct_mulVec x, vecMul_transpose]

theorem of_matrix_lem_206 {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (hQ : Q.PosDef) (B : ℝ)
    (h : ∀ i, Q i i ≤ B) : aux_sym_5701 B Q := by
  intro i j
  have hs : Q j i = Q i j := by simpa using hQ.isHermitian.apply i j
  have h1 := hQ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have h2 := hQ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct, one_mul,
    mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, hs] at h1 h2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h i, h j]

theorem aux_lem_16835 (B : ℝ) (A : AuxNs196 g ℝ) (h : aux_sym_5701 B A) : aux_sym_5701 B (J (Fin g) ℝ * A) := by
  rintro (i | i) j
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h (.inr i) j
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h (.inl i) j

theorem aux_lem_26758 (B : ℝ) (A : AuxNs196 g ℝ) (h : aux_sym_5701 B A) : aux_sym_5701 B (A * J (Fin g) ℝ) := by
  rintro i (j | j)
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h i (.inr j)
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h i (.inl j)

theorem aux_eq_lem_5456 (τ : aux_sym_3628 g) (i : aux_sym_6975 g) : aux_decl_70 τ (Pi.single i 1) = aux_sym_9137 τ i i := by simp [aux_decl_70]

theorem aux_le_lem_998 (τ : aux_sym_3628 g) (B : ℝ) (h : aux_sym_5701 B (aux_sym_822 τ)) (i : aux_sym_6975 g) : aux_decl_70 τ (Pi.single i 1) ≤ B := by
  rw [aux_eq_lem_5456]
  exact (neg_le_abs _).trans (aux_lem_16835 B _ h i i)

theorem aux_le_lem_7512 (l1 : AuxNs382) (τ : aux_sym_3628 g) (hτ : τ ∈ aux_sym_5808 g) (B : ℝ) (h : aux_sym_5701 B (aux_sym_822 τ)) (y : aux_sym_6975 g → ℝ) (i : aux_sym_6975 g) :
    0 < B ∧ y i ^ 2 ≤ B * aux_decl_70 τ y := by
  obtain ⟨h1, -, hP, -⟩ := (l1 g).1 τ hτ
  have hB : 0 < B := lt_of_lt_of_le (by rw [aux_eq_lem_5456]; exact hP.diag_pos) (aux_le_lem_998 τ B h i)
  have e : aux_sym_9137 τ * -(aux_sym_822 τ * J (Fin g) ℝ) = 1 := by
    unfold aux_sym_9137
    rw [neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (aux_sym_822 τ), h1, neg_one_mul, Matrix.mul_neg, J_squared, neg_neg]
  have e0 : aux_sym_9137 τ *ᵥ (-(aux_sym_822 τ * J (Fin g) ℝ) *ᵥ Pi.single i 1) = Pi.single i 1 := by rw [mulVec_mulVec, e, one_mulVec]
  have hz : (-(aux_sym_822 τ * J (Fin g) ℝ) *ᵥ Pi.single i 1) i ≤ B := by
    rw [mulVec_single_one]
    exact (neg_le_abs _).trans (aux_lem_26758 B _ h i i)
  generalize -(aux_sym_822 τ * J (Fin g) ℝ) *ᵥ Pi.single i 1 = z at e0 hz
  have hs : (aux_sym_9137 τ)ᵀ = aux_sym_9137 τ := by simpa using hP.isHermitian.eq
  have e2 : z ⬝ᵥ aux_sym_9137 τ *ᵥ y = y i := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, e0]; simp
  have aux_sym_7858 := hP.posSemidef.dotProduct_mulVec_nonneg (B • y - y i • z)
  simp only [star_trivial, mulVec_sub, mulVec_smul, e0, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, e2, dotProduct_single, mul_one, Pi.sub_apply, Pi.smul_apply] at aux_sym_7858
  refine ⟨hB, le_of_mul_le_mul_left ?_ hB⟩
  unfold aux_decl_70
  nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg (y i))]

theorem aux_lem_13246 (l1 : AuxNs382) (τ τ' : aux_sym_3628 g) (hτ' : τ' ∈ aux_sym_5808 g) (B μ : ℝ) (A : AuxNs196 g ℝ) (hμ : 0 ≤ μ) (h : aux_sym_5701 B (aux_sym_822 τ))
    (h' : aux_sym_5701 B (aux_sym_822 τ')) (hA : ∀ x, aux_decl_70 τ' (A *ᵥ x) ≤ μ ^ 2 * aux_decl_70 τ x) (C : ℝ) (hC : 1 ≤ C) : aux_sym_5701 (C * B * μ) A := by
  intro i j
  obtain ⟨hB, h1⟩ := aux_le_lem_7512 l1 τ' hτ' B h' (A *ᵥ Pi.single j 1) i
  have h2 := (hA (Pi.single j 1)).trans (mul_le_mul_of_nonneg_left (aux_le_lem_998 τ B h j) (sq_nonneg μ))
  have h3 : A i j ^ 2 ≤ (B * μ) ^ 2 := by
    have e : (A *ᵥ Pi.single j 1) i = A i j := by simp
    rw [e] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hB.le]
  have h4 := abs_le_of_sq_le_sq' h3 (by positivity)
  have h5 : B * μ ≤ C * B * μ := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hC
  rw [Real.norm_eq_abs]
  exact (abs_le.2 h4).trans h5

theorem aux_lem_30708 (τ : aux_sym_3628 g) (hτ : τ ∈ aux_sym_5808 g) (B : ℝ) (hB : 1 ≤ B) (h : aux_sym_5701 B (aux_sym_822 τ)) : aux_sym_5701 ((g + 1) * B ^ 2) τ := by
  have hY : aux_sym_5701 B (τ.map im) := by
    refine of_matrix_lem_206 _ hτ.2 B fun i => le_trans ?_ (aux_le_lem_998 τ B h (.inr i))
    have e : (Pi.single (.inr i) 1 : aux_sym_6975 g → ℝ) = Sum.elim (0 : Fin g → ℝ) (Pi.single i 1) := by
      ext (j | j) <;> simp [Pi.single_apply]
    have := hτ.2.inv.posSemidef.dotProduct_mulVec_nonneg (0 - τ.map re *ᵥ Pi.single i 1)
    rw [star_trivial] at this
    rw [e, aux_lem_2437 τ hτ.1]
    refine le_add_of_nonneg_of_le this (le_of_eq ?_)
    simp
  intro i j
  have e : τ.map re = τ.map re * (τ.map im)⁻¹ * τ.map im := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hτ.2.det_pos.ne'.isUnit, Matrix.mul_one]
  have hX : |(τ i j).re| ≤ g * B ^ 2 := by
    have e1 : (τ i j).re = ∑ k, (τ.map re * (τ.map im)⁻¹) i k * τ.map im k j := congrFun (congrFun e i) j
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (B ^ 2) fun k _ => ?_).trans (by simp))
    rw [abs_mul, sq]
    exact mul_le_mul (h (.inl i) (.inl k)) (hY k j) (abs_nonneg _) (by linarith)
  have hY' : |(τ i j).im| ≤ B := hY i j
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  nlinarith

theorem aux_sym_2347 : auxDef_8975 := by
  intro l1 aux_sym_1247 g
  have hC : (1 : ℝ) ≤ g + 1 := by simp
  have hn : ∀ τ ∈ aux_sym_5808 g, ∀ x, 0 ≤ aux_decl_70 τ x := fun τ hτ x =>
    ((l1 g).1 τ hτ).2.2.1.posSemidef.dotProduct_mulVec_nonneg x
  have hx : ∀ (γ : aux_sym_5458 g) (x : aux_sym_6975 g → ℝ), aux_sym_2041 ℝ γ *ᵥ (aux_sym_2041 ℝ γ⁻¹ *ᵥ x) = x := fun γ x => by
    rw [mulVec_mulVec, ← aux_eq_lem_12344, mul_inv_cancel, aux_eq_lem_1697, one_mulVec]
  have aux_sym_5944 : ∀ (γ : aux_sym_5458 g) (B : ℝ), aux_sym_5701 B (aux_sym_2041 ℝ γ) → aux_sym_5701 B γ.1 := fun γ B h i j => by
    rw [← Int.norm_cast_real]
    exact h i j
  refine ⟨g + 1, hC, fun τ hτ => ⟨fun γ x => aux_eq_lem_6098 aux_sym_1247 γ τ hτ x, aux_lem_30708 τ hτ, fun x => by simp, fun τ' hτ' =>
    ⟨fun B μ A hμ h h' hA => aux_lem_13246 l1 τ τ' hτ' B μ A hμ h h' hA _ hC, fun κ hκ hE =>
      ⟨fun x => (hE x).symm, fun κ' hκ' x => ⟨?_, ?_⟩, fun κ' τ'' hκ' h_step_42058 x => ⟨?_, ?_⟩, fun γ x => ?_,
        fun B h => ?_, fun B γ e h => ⟨aux_sym_5944 _ _ ?_, aux_sym_5944 _ _ ?_⟩⟩⟩⟩⟩
  · exact (hE x).1.trans (mul_le_mul_of_nonneg_right hκ' (hn τ hτ x))
  · exact (hE x).2.trans (mul_le_mul_of_nonneg_right hκ' (hn τ' hτ' x))
  · refine (h_step_42058 x).1.trans ((mul_le_mul_of_nonneg_left (hE x).1 hκ').trans (le_of_eq ?_))
    ring
  · refine (hE x).2.trans ((mul_le_mul_of_nonneg_left (h_step_42058 x).2 (by linarith)).trans (le_of_eq ?_))
    ring
  · change aux_decl_70 _ _ ≤ κ * aux_decl_70 _ _ ∧ aux_decl_70 _ _ ≤ κ * aux_decl_70 _ _
    rw [← hx γ x, aux_eq_lem_6098 aux_sym_1247 γ τ hτ, aux_eq_lem_6098 aux_sym_1247 γ τ' hτ']
    exact hE _
  · have e : aux_sym_822 τ' = J (Fin g) ℝ * aux_sym_9137 τ' := by
      unfold aux_sym_9137
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, neg_one_mul, neg_neg]
    rw [e]
    refine aux_lem_16835 _ _ (of_matrix_lem_206 _ ((l1 g).1 τ' hτ').2.2.1 _ fun i => ?_)
    rw [← aux_eq_lem_5456]
    exact (hE _).1.trans (mul_le_mul_of_nonneg_left (aux_le_lem_998 τ B h i) (by linarith))
  · refine aux_lem_13246 l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    have h1 : aux_decl_70 τ _ ≤ κ * aux_decl_70 τ' _ := (hE (aux_sym_2041 ℝ γ *ᵥ x)).2
    rw [e, aux_eq_lem_6098 aux_sym_1247 γ τ hτ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
  · refine aux_lem_13246 l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    rw [← aux_eq_lem_6098 aux_sym_1247 γ τ hτ, hx, ← e]
    exact (hE x).1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))

end aux_sym_9078.aux_sym_6091
