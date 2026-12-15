import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalytic
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
variable {g : ℕ}

theorem matrix_linear_le_of_matrix_lem_98 {n : Type} [Fintype n] [DecidableEq n] (IsPolynomialRingsExistsPred146 MatrixLinearNs1718 : Matrix n n ℝ) (h0 : IsPolynomialRingsExistsPred146.PosDef) (h1 : MatrixLinearNs1718.PosDef)
    (κ : ℝ) (hκ : 0 < κ) (h : ∀ y, y ⬝ᵥ IsPolynomialRingsExistsPred146 *ᵥ y ≤ κ * (y ⬝ᵥ MatrixLinearNs1718 *ᵥ y)) (p : n → ℝ) :
    p ⬝ᵥ MatrixLinearNs1718⁻¹ *ᵥ p ≤ κ * (p ⬝ᵥ IsPolynomialRingsExistsPred146⁻¹ *ᵥ p) := by
  have e1 : MatrixLinearNs1718 *ᵥ (MatrixLinearNs1718⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h1.det_pos.ne'.isUnit, one_mulVec]
  have e0 : IsPolynomialRingsExistsPred146 *ᵥ (IsPolynomialRingsExistsPred146⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h0.det_pos.ne'.isUnit, one_mulVec]
  generalize MatrixLinearNs1718⁻¹ *ᵥ p = y at e1 ⊢
  generalize IsPolynomialRingsExistsPred146⁻¹ *ᵥ p = z at e0 ⊢
  have hs : IsPolynomialRingsExistsPred146ᵀ = IsPolynomialRingsExistsPred146 := by simpa using h0.isHermitian.eq
  have e2 : z ⬝ᵥ IsPolynomialRingsExistsPred146 *ᵥ y = p ⬝ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, e0]
  have matrix_linear_eq_lem_9940 := h0.posSemidef.dotProduct_mulVec_nonneg (y - κ • z)
  have matrix_linear_eq_lem_662 := h y
  rw [e1, dotProduct_comm y p] at matrix_linear_eq_lem_662
  simp only [star_trivial, mulVec_sub, mulVec_smul, e0, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, e2, dotProduct_comm y p, dotProduct_comm z p] at matrix_linear_eq_lem_9940
  have matrix_linear_eq_lem_8308 : κ * (p ⬝ᵥ y) ≤ κ * (κ * (p ⬝ᵥ z)) := by nlinarith
  exact le_of_mul_le_mul_left matrix_linear_eq_lem_8308 hκ

theorem matrix_linear_eq_lem_1002 (τ : ArtinGaloisNs1088 g) (hs : τ.IsSymm) (a b : Fin g → ℝ) : complexAnalyticDef τ (Sum.elim a b) =
    (a - τ.map re *ᵥ b) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (a - τ.map re *ᵥ b) + b ⬝ᵥ τ.map im *ᵥ b := by
  have hX : (τ.map re)ᵀ = τ.map re := by rw [← transpose_map, hs.eq]
  have e : ∀ z, b ⬝ᵥ τ.map re *ᵥ z = (τ.map re *ᵥ b) ⬝ᵥ z := fun z => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hX]
  unfold complexAnalyticDef matrixMatrixDef_250 artinGaloisDef_132
  rw [neg_mulVec, ← mulVec_mulVec, Matrix.J, fromBlocks_mulVec, fromBlocks_mulVec, dotProduct_neg,
    sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, neg_mulVec, one_mulVec, add_mulVec, ← mulVec_mulVec,
    zero_add, add_zero, dotProduct_add, dotProduct_neg, e, mulVec_sub, dotProduct_sub, sub_dotProduct]
  ring

theorem matrix_linear_le_lem_1436 (v : complexAnalyticDef_90 g) : (sym v).IsSymm := by
  ext i j
  simp only [transpose_apply, sym, of_apply]
  by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ i
  · obtain rfl := le_antisymm h1 h2
    rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_of_not_ge h1) h2

theorem matrix_mem_lem_206 (v : complexAnalyticDef_90 g) (S : ArtinGaloisNs1088 g) (hS : S.IsSymm) : sym (v - mvpolyPolySuppDef_10 S) = sym v - S := by
  ext i j
  simp only [sym, mvpolyPolySuppDef_10, of_apply, Matrix.sub_apply, Pi.sub_apply]
  split_ifs
  · rfl
  · rw [hS.apply]

theorem matrix_linear_eq_lem_3594 (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (γ : IsMultiplicativeSpectrumPoint g) (v : complexAnalyticDef_90 g) (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs2080 g) (x : artinGaloisDef_1040 g → ℝ) :
    complexAnalyticDef (sym (complexAnalyticDef_36 γ v)) (complexAnalyticDef_30 ℝ γ *ᵥ x) = complexAnalyticDef (sym v) x := by
  have e : artinGaloisDef_132 (sym (complexAnalyticDef_36 γ v)) = complexAnalyticDef_136 ℝ γ (artinGaloisDef_132 (sym v)) := ((prop_fld_68 g).2.2 γ).2 v core_arithmetic_eq_lem_15176
  have hm : ∀ a b : AbelianHeightsNs14 g ℤ, (a * b).map (Int.cast : ℤ → ℝ) = a.map Int.cast * b.map Int.cast :=
    fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  have e1 : complexAnalyticDef_30 ℝ γ⁻¹ * complexAnalyticDef_30 ℝ γ = 1 := by
    unfold complexAnalyticDef_30
    rw [← hm, ← Submonoid.coe_mul, inv_mul_cancel]
    exact Matrix.map_one _ (by simp) (by simp)
  have matrix_eq_zero_lem_168 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
  have e2 : (complexAnalyticDef_30 ℝ γ)ᵀ * J (Fin g) ℝ * complexAnalyticDef_30 ℝ γ = J (Fin g) ℝ := by
    unfold complexAnalyticDef_30
    rw [← matrix_eq_zero_lem_168, ← transpose_map, ← hm, ← hm, SymplecticGroup.mem_iff'.1 γ.2]
  unfold complexAnalyticDef matrixMatrixDef_250
  rw [e, ← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec]
  congr 2
  unfold complexAnalyticDef_136
  calc _ = -((complexAnalyticDef_30 ℝ γ)ᵀ * J (Fin g) ℝ * complexAnalyticDef_30 ℝ γ * artinGaloisDef_132 (sym v) * (complexAnalyticDef_30 ℝ γ⁻¹ * complexAnalyticDef_30 ℝ γ)) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = _ := by rw [e1, e2, Matrix.mul_one]

theorem norm_le_lem_1034 (polynomial_rings_lt_lem_106 : IsDiffOnDiffNormLePred6) (a : MatrixLinearNs2678 g) (ha : a.IsAnalyticLtPred) (t : ℂ) (ht : t ∈ ball a.c a.R) (p : Fin g → ℝ) :
    complexAnalyticDef (sym (a.β t)) (Sum.elim p 0) ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * complexAnalyticDef (sym (a.β a.c)) (Sum.elim p 0) ∧
    complexAnalyticDef (sym (a.β a.c)) (Sum.elim p 0) ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * complexAnalyticDef (sym (a.β t)) (Sum.elim p 0) := by
  obtain ⟨hR, han, hm⟩ := ha
  have hr : 0 < a.R - ‖t - a.c‖ := by simpa [dist_eq_norm] using ht
  have hκ : 0 < (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) := by positivity
  have hP : ∀ u ∈ ball a.c a.R, ((sym (a.β u)).map im).PosDef := fun u hu => (hm hu).2
  have key : ∀ y : Fin g → ℝ,
      y ⬝ᵥ (sym (a.β a.c)).map im *ᵥ y ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * (y ⬝ᵥ (sym (a.β t)).map im *ᵥ y) ∧
      y ⬝ᵥ (sym (a.β t)).map im *ᵥ y ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * (y ⬝ᵥ (sym (a.β a.c)).map im *ᵥ y) := by
    intro y
    by_cases hy : y = 0
    · simp [hy]
    have core_arithmetic_eq_of_has_deriv_lem : ∀ u, (∑ i, (y i : ℂ) * ∑ j, sym (a.β u) i j * y j).im = y ⬝ᵥ (sym (a.β u)).map im *ᵥ y := by
      intro u
      simp [dotProduct, mulVec]
    have hd : ∀ i j, DifferentiableOn ℂ (fun u => sym (a.β u) i j) (ball a.c a.R) := by
      intro i j
      simp only [sym, of_apply]
      split_ifs
      · exact differentiableOn_pi.1 han.differentiableOn _
      · exact differentiableOn_pi.1 han.differentiableOn _
    have := polynomial_rings_lt_lem_106 (fun u => ∑ i, (y i : ℂ) * ∑ j, sym (a.β u) i j * y j) a.c a.R
      (DifferentiableOn.fun_sum fun i _ => (DifferentiableOn.fun_sum fun j _ => (hd i j).mul_const _).const_mul _)
      (fun u hu => by
        change 0 < Complex.im _
        rw [core_arithmetic_eq_of_has_deriv_lem]
        simpa using (hP u hu).dotProduct_mulVec_pos hy) t ht
    simp only [core_arithmetic_eq_of_has_deriv_lem] at this
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hr, le_div_iff₀ hr]
    constructor <;> linarith [this.1, this.2]
  simp only [matrix_linear_eq_lem_1002 _ (matrix_linear_le_lem_1436 _), mulVec_zero, sub_zero, dotProduct_zero, add_zero]
  exact ⟨matrix_linear_le_of_matrix_lem_98 _ _ (hP _ (mem_ball_self hR)) (hP _ ht) _ hκ (fun y => (key y).1) p,
    matrix_linear_le_of_matrix_lem_98 _ _ (hP _ ht) (hP _ (mem_ball_self hR)) _ hκ (fun y => (key y).2) p⟩

theorem matrix_ne_zero_lem_28 (p q : Fin g → ℝ) (polynomial_rings_eq_lem_1442 : q ≠ 0) : ∃ S : Matrix (Fin g) (Fin g) ℝ, S.IsSymm ∧ S *ᵥ q = p := by
  have hn : q ⬝ᵥ q ≠ 0 := fun h => polynomial_rings_eq_lem_1442 (dotProduct_self_eq_zero.1 h)
  refine ⟨(q ⬝ᵥ q)⁻¹ • (vecMulVec p q + vecMulVec q p) - ((p ⬝ᵥ q) / (q ⬝ᵥ q) ^ 2) • vecMulVec q q, ?_, ?_⟩
  · ext i j
    simp only [transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul]
    ring
  · have e : ∀ a b : Fin g → ℝ, vecMulVec a b *ᵥ q = (b ⬝ᵥ q) • a := by
      intro a b
      ext i
      simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
    rw [sub_mulVec, smul_mulVec, smul_mulVec, add_mulVec, e, e, e]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    ring

theorem matrix_linear_eq_lem_2406 : IsComplexAnalyticEqPred116 := by
  intro _ core_arithmetic_eq_lem_9840 prop_fld_68 polynomial_rings_lt_lem_106 g a ha t ht x
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | i) <;> rfl
  generalize x ∘ Sum.inl = p at hx
  generalize x ∘ Sum.inr = q at hx
  subst hx
  by_cases polynomial_rings_eq_lem_1442 : q = 0
  · subst polynomial_rings_eq_lem_1442
    exact norm_le_lem_1034 polynomial_rings_lt_lem_106 a ha t ht p
  obtain ⟨S, hS, h_ideal_hyp_96⟩ := matrix_ne_zero_lem_28 p q polynomial_rings_eq_lem_1442
  have hSc : (S.map ofReal).IsSymm := hS.map _
  have core_arithmetic_eq_of_has_deriv_lem : ∀ τ : ArtinGaloisNs1088 g, (τ - S.map ofReal).map im = τ.map im := fun τ => by ext i j; simp
  have core_arithmetic_eq_of_has_deriv_lem_2 : ∀ τ : ArtinGaloisNs1088 g, (τ - S.map ofReal).map re = τ.map re - S := fun τ => by ext i j; simp
  have hmem : ∀ v ∈ ArtinGaloisNs2080 g, v - mvpolyPolySuppDef_10 (S.map ofReal) ∈ ArtinGaloisNs2080 g := fun v core_arithmetic_eq_lem_15176 =>
    ⟨matrix_linear_le_lem_1436 _, by rw [matrix_mem_lem_206 _ _ hSc, core_arithmetic_eq_of_has_deriv_lem]; exact core_arithmetic_eq_lem_15176.2⟩
  let γ : IsMultiplicativeSpectrumPoint g := SymplecticGroup.symJ (Fin g) ℤ
  have hγ : complexAnalyticDef_30 ℝ γ *ᵥ Sum.elim 0 q = Sum.elim (-q) 0 := by
    have matrix_eq_zero_lem_168 : complexAnalyticDef_30 ℝ γ = J (Fin g) ℝ := by
      ext (i | i) (j | j) <;> simp [complexAnalyticDef_30, γ, Matrix.J, Matrix.one_apply]
    rw [matrix_eq_zero_lem_168, Matrix.J, fromBlocks_mulVec]
    simp [neg_mulVec]
  have core_arithmetic_eq_lem_15176 : ∀ v ∈ ArtinGaloisNs2080 g, complexAnalyticDef (sym v) (Sum.elim p q) = complexAnalyticDef (sym (complexAnalyticDef_36 γ (v - mvpolyPolySuppDef_10 (S.map ofReal)))) (Sum.elim (-q) 0) := by
    intro v core_arithmetic_eq_lem_15176
    rw [← hγ, matrix_linear_eq_lem_3594 prop_fld_68 γ _ (hmem v core_arithmetic_eq_lem_15176), matrix_linear_eq_lem_1002 _ (matrix_linear_le_lem_1436 _), matrix_linear_eq_lem_1002 _ (matrix_linear_le_lem_1436 _), matrix_mem_lem_206 _ _ hSc, core_arithmetic_eq_of_has_deriv_lem, core_arithmetic_eq_of_has_deriv_lem_2,
      sub_mulVec, h_ideal_hyp_96, zero_sub, neg_sub]
  have h_step_hyp_7150 : MatrixLinearNs2678.IsAnalyticLtPred ⟨a.c, a.R, fun u => complexAnalyticDef_36 γ (a.β u - mvpolyPolySuppDef_10 (S.map ofReal))⟩ :=
    ⟨ha.1, ((prop_fld_68 g).2.2 γ).1.comp (ha.2.1.sub analyticOnNhd_const) fun u hu => hmem _ (ha.2.2 hu),
      fun u hu => ((core_arithmetic_eq_lem_9840 g).2.2.2 γ _ (hmem _ (ha.2.2 hu))).2.1⟩
  have := norm_le_lem_1034 polynomial_rings_lt_lem_106 _ h_step_hyp_7150 t ht (-q)
  rw [← core_arithmetic_eq_lem_15176 _ (ha.2.2 ht), ← core_arithmetic_eq_lem_15176 _ (ha.2.2 (mem_ball_self ha.1))] at this
  exact this

end MatrixLinearNs2372.ComplexAnalyticNs108
