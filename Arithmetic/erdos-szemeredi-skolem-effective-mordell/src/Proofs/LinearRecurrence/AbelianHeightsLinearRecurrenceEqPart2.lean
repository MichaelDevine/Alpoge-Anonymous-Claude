module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixPred14
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart67
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart23
public import Proofs.TorusFourier.AbelianHeightsNormLeMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma linear_recurrence_eq_of_matrix_lem_32 {τ τ' P N : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (s : ℂ)
    (hs : ∀ w, sumMatrixDef_6 τ' 0 0 (P *ᵥ w) * exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) =
      s * sumMatrixDef_6 τ 0 0 w)
    (m₁ m₂ x y : Fin g → ℂ) (hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ m₁ + m₂))
    (hy : Pᵀ *ᵥ x = m₁ - N *ᵥ (τ *ᵥ m₁ + m₂)) :
    sumMatrixDef_6 τ' x y 0 =
      exp (Real.pi * I * (x ⬝ᵥ y - m₁ ⬝ᵥ m₂)) * s * sumMatrixDef_6 τ m₁ m₂ 0 := by
  set w := τ *ᵥ m₁ + m₂ with hw
  have linear_recurrence_eq_lem_486 := matrix_linear_eq_of_matrix_lem_712 hτ' x y 0
  have linear_recurrence_eq_lem_500 := matrix_linear_eq_of_matrix_lem_712 hτ m₁ m₂ 0
  simp only [zero_add] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  rw [hx] at linear_recurrence_eq_lem_486
  rw [← hw] at linear_recurrence_eq_lem_500
  have h_step_hyp_14074 : sumMatrixDef_6 τ' 0 0 (P *ᵥ w) =
      s * sumMatrixDef_6 τ 0 0 w * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)) := by
    rw [← hs w, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, h_step_hyp_14074]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ w - x ⬝ᵥ y := by
    rw [show τ' *ᵥ x = P *ᵥ w - y by rw [← hx]; abel, dotProduct_sub]
  have CoreArithmeticNs2740 : x ⬝ᵥ P *ᵥ w = m₁ ⬝ᵥ w - w ⬝ᵥ N *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ w) w]
  have MatrixLinearNs2454 : m₁ ⬝ᵥ w = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by
    rw [hw, dotProduct_add]
  have E : Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y) +
      Real.pi * I * (w ⬝ᵥ N *ᵥ w) = Real.pi * I * (x ⬝ᵥ y - m₁ ⬝ᵥ m₂) +
        (Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ m₂)) := by
    rw [S1, CoreArithmeticNs2740, MatrixLinearNs2454]; ring
  calc exp (Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y)) *
        (s * sumMatrixDef_6 τ 0 0 w * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)))
      = exp (Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y) +
          Real.pi * I * (w ⬝ᵥ N *ᵥ w)) * s * sumMatrixDef_6 τ 0 0 w := by
        simp only [Complex.exp_add]; ring
    _ = _ := by rw [E, Complex.exp_add]; ring

private abbrev torusFourierDef_8 (u : Fin g → ℤ) : Fin g → ℂ := fun j => ((u j : ℤ) : ℂ) / 2

private lemma linear_recurrence_eq_lem_454 {w : Fin g → ℤ} (hw : ∀ i, 2 ∣ w i) :
    matrixDef_858 (fun i => w i / 2) = fun i => ((w i : ℤ) : ℂ) / 2 := by
  ext i
  obtain ⟨k, hk⟩ := hw i
  simp only [matrixDef_858, hk, Int.mul_ediv_cancel_left k two_ne_zero]
  push_cast
  ring

private lemma linear_recurrence_eq_of_matrix_lem_18 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h2 : CoreArithmeticNs3394 2 γ) (u v : Fin g → ℤ) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ s : ℂ,
      IsMatrixPropPred14 γ τ s →
        sumMatrixDef_6 (matrixMatrixDef_20 γ τ) (torusFourierDef_8 u) (torusFourierDef_8 v) 0 =
          ε * s * sumMatrixDef_6 τ (torusFourierDef_8 u) (torusFourierDef_8 v) 0 := by
  set MatrixLinearNs2194 := matrixDetMatrixDef_22 γ.toBlocks₁₁ with h_step_hyp_34548
  set MatrixLinearNs2072 := matrixDetMatrixDef_22 γ.toBlocks₁₂ with hBc
  set CoreArithmeticNs966 := matrixDetMatrixDef_22 γ.toBlocks₂₁ with h_compact_hyp_6
  set Dc := matrixDetMatrixDef_22 γ.toBlocks₂₂ with h_step_hyp_3686
  have hm : ∀ X : Matrix (Fin g) (Fin g) ℤ,
      matrixDetMatrixDef_22 (X - 1) = matrixDetMatrixDef_22 X - 1 := fun X => by
    ext a b
    by_cases h : a = b <;> simp [matrixDetMatrixDef_22, h]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ (X : Matrix (Fin g) (Fin g) ℤ), (∀ i j, 2 ∣ X i j) → ∀ (p : Fin g → ℤ) i,
      2 ∣ (X *ᵥ p) i := fun X hX p i => by
    simp only [mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (hX i j).mul_right _
  have hD : ∀ i j, 2 ∣ (γ.toBlocks₂₂ - 1) i j := fun i j => by
    have := h2 (Sum.inr i) (Sum.inr j)
    simpa [toBlocks₂₂, Matrix.one_apply, Matrix.sub_apply] using this
  have hA : ∀ i j, 2 ∣ (γ.toBlocks₁₁ - 1) i j := fun i j => by
    have := h2 (Sum.inl i) (Sum.inl j)
    simpa [toBlocks₁₁, Matrix.one_apply, Matrix.sub_apply] using this
  have hC : ∀ i j, 2 ∣ γ.toBlocks₂₁ i j := fun i j => by
    have := h2 (Sum.inr i) (Sum.inl j)
    simpa [toBlocks₂₁] using this
  have hB : ∀ i j, 2 ∣ γ.toBlocks₁₂ i j := fun i j => by
    have := h2 (Sum.inl i) (Sum.inr j)
    simpa [toBlocks₁₂] using this
  set convexMeasureDef_372 : Fin g → ℤ := (γ.toBlocks₂₂ - 1) *ᵥ u - γ.toBlocks₂₁ *ᵥ v with hkv
  set lv : Fin g → ℤ := (γ.toBlocks₁₁ - 1) *ᵥ v - γ.toBlocks₁₂ *ᵥ u with hlv
  have core_arithmetic_eq_lem_1694 : ∀ i, 2 ∣ convexMeasureDef_372 i := fun i => by
    rw [hkv, Pi.sub_apply]; exact dvd_sub (matrix_linear_eq_of_mvpoly_poly_lem_12 _ hD u i) (matrix_linear_eq_of_mvpoly_poly_lem_12 _ hC v i)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : ∀ i, 2 ∣ lv i := fun i => by
    rw [hlv, Pi.sub_apply]; exact dvd_sub (matrix_linear_eq_of_mvpoly_poly_lem_12 _ hA v i) (matrix_linear_eq_of_mvpoly_poly_lem_12 _ hB u i)
  set k : Fin g → ℤ := fun i => convexMeasureDef_372 i / 2
  set l : Fin g → ℤ := fun i => lv i / 2
  set x : Fin g → ℂ := torusFourierDef_8 u + matrixDef_858 k with h_step_hyp_6264
  set y : Fin g → ℂ := torusFourierDef_8 v + matrixDef_858 l with h_step_hyp_12596
  have hcast : ∀ (X : Matrix (Fin g) (Fin g) ℤ) (p : Fin g → ℤ),
      (fun i => (((X *ᵥ p) i : ℤ) : ℂ) / 2) = matrixDetMatrixDef_22 X *ᵥ torusFourierDef_8 p := by
    intro X p; ext i
    simp only [mulVec, dotProduct, matrixDetMatrixDef_22, Matrix.map_apply, torusFourierDef_8]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hxe : x = Dc *ᵥ torusFourierDef_8 u - CoreArithmeticNs966 *ᵥ torusFourierDef_8 v := by
    rw [h_step_hyp_6264, linear_recurrence_eq_lem_454 core_arithmetic_eq_lem_1694]
    ext i
    have h1 := congrFun (hcast (γ.toBlocks₂₂ - 1) u) i
    have h2' := congrFun (hcast γ.toBlocks₂₁ v) i
    simp only [hkv, Pi.sub_apply, Int.cast_sub, Pi.add_apply] at h1 h2' ⊢
    rw [sub_div, h1, h2', hm, sub_mulVec, one_mulVec, h_step_hyp_3686, h_compact_hyp_6]
    simp only [Pi.sub_apply, torusFourierDef_8]
    ring
  have h_step_hyp_28484 : y = MatrixLinearNs2194 *ᵥ torusFourierDef_8 v - MatrixLinearNs2072 *ᵥ torusFourierDef_8 u := by
    rw [h_step_hyp_12596, linear_recurrence_eq_lem_454 polynomial_rings_mem_of_mvpoly_poly_lem_170]
    ext i
    have h1 := congrFun (hcast (γ.toBlocks₁₁ - 1) v) i
    have h2' := congrFun (hcast γ.toBlocks₁₂ u) i
    simp only [hlv, Pi.sub_apply, Int.cast_sub, Pi.add_apply] at h1 h2' ⊢
    rw [sub_div, h1, h2', hm, sub_mulVec, one_mulVec, h_step_hyp_34548, hBc]
    simp only [Pi.sub_apply, torusFourierDef_8]
    ring
  refine ⟨exp (-(2 * Real.pi * I * (x ⬝ᵥ matrixDef_858 l))) *
    exp (Real.pi * I * (x ⬝ᵥ y - torusFourierDef_8 u ⬝ᵥ torusFourierDef_8 v)), by
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), fun τ hτ s hs => ?_⟩
  obtain ⟨h_step_hyp_18876, -, hP₁, hP₂, hQ, hN⟩ := det_eq_of_matrix_lem_96 matrix_linear_eq_lem_14128 hγ hτ
  have hs' : ∀ w, sumMatrixDef_6 (matrixMatrixDef_50 γ τ) 0 0 ((matrixMatrixDef_46 γ τ)⁻¹ᵀ *ᵥ w) *
      exp (-(Real.pi * I * (w ⬝ᵥ (CoreArithmeticNs966ᵀ * (matrixMatrixDef_46 γ τ)⁻¹ᵀ) *ᵥ w))) =
        s * sumMatrixDef_6 τ 0 0 w := fun w => hs w
  change sumMatrixDef_6 (matrixMatrixDef_50 γ τ) (torusFourierDef_8 u) (torusFourierDef_8 v) 0 = _
  generalize (matrixMatrixDef_46 γ τ)⁻¹ᵀ = P at hs' hP₁ hP₂ hQ hN
  generalize matrixMatrixDef_50 γ τ = τ' at hs' hP₁ hP₂ h_step_hyp_18876 ⊢
  have h_step_hyp_33864 : Pᵀ * CoreArithmeticNs966 = CoreArithmeticNs966ᵀ * P := by
    have := hN.eq
    rw [transpose_mul, transpose_transpose] at this
    exact this
  have h_step_hyp_45786 : Pᵀ * Dc + Pᵀ * CoreArithmeticNs966 * τ = 1 := by
    have := congrArg transpose hQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq,
      Matrix.mul_add, ← Matrix.mul_assoc] at this
    exact this
  have h_step_hyp_56208 : Pᵀ * Dc = 1 - CoreArithmeticNs966ᵀ * P * τ := by
    rw [← h_step_hyp_45786, ← h_step_hyp_33864]; abel
  have hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ torusFourierDef_8 u + torusFourierDef_8 v) := by
    rw [hxe, h_step_hyp_28484, mulVec_add, mulVec_mulVec, hP₂, hP₁]
    simp only [mulVec_sub, sub_mulVec, mulVec_mulVec]
    abel
  have hy : Pᵀ *ᵥ x = torusFourierDef_8 u - (CoreArithmeticNs966ᵀ * P) *ᵥ (τ *ᵥ torusFourierDef_8 u + torusFourierDef_8 v) := by
    rw [hxe, mulVec_sub, mulVec_mulVec, mulVec_mulVec, h_step_hyp_56208, h_step_hyp_33864]
    simp only [sub_mulVec, one_mulVec, mulVec_add, mulVec_mulVec]
    abel
  have key := linear_recurrence_eq_of_matrix_lem_32 hτ.1 h_step_hyp_18876.1 s hs' _ _ x y hx hy
  have hshift : sumMatrixDef_6 τ' x y 0 =
      exp (2 * Real.pi * I * (x ⬝ᵥ matrixDef_858 l)) * sumMatrixDef_6 τ' (torusFourierDef_8 u) (torusFourierDef_8 v) 0 := by
    rw [h_step_hyp_12596, matrix_linear_eq_of_matrix_lem_910, h_step_hyp_6264, matrix_linear_eq_of_matrix_lem_388]
  have hfin : sumMatrixDef_6 τ' (torusFourierDef_8 u) (torusFourierDef_8 v) 0 =
      exp (-(2 * Real.pi * I * (x ⬝ᵥ matrixDef_858 l))) * sumMatrixDef_6 τ' x y 0 := by
    rw [hshift, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [hfin, key]
  ring

private lemma linear_recurrence_eq_of_matrix_lem_34 (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g 2) :
    matrixDef_668 2 τ c = sumMatrixDef_6 τ (torusFourierDef_8 fun j => ((c.1 j : ℕ) : ℤ))
      (torusFourierDef_8 fun j => ((c.2 j : ℕ) : ℤ)) 0 := by
  unfold matrixDef_668
  rw [matrix_linear_eq_of_matrix_lem_1186]
  congr 1 <;> ext j <;> simp [matrixDef_872, torusFourierDef_8]

private lemma linear_recurrence_mem_of_matrix_lem_2 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    τ ∈ matrixAbsDef g := by
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]; ext i j; simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private lemma convex_matrix_abs_eq_lem : Convex ℝ {τ : Matrix (Fin g) (Fin g) ℂ | Siegel τ} := by
  intro x hx y hy a b ha hb hab
  refine ⟨(hx.1.smul a).add (hy.1.smul b), ?_⟩
  have mvpoly_poly_coeff_eq_lem_106 : (a • x + b • y).map Complex.im = a • x.map Complex.im + b • y.map Complex.im := by
    ext i j; simp
  rw [mvpoly_poly_coeff_eq_lem_106]
  rcases ha.lt_or_eq with ha' | ha'
  · exact (hx.2.smul ha').add_posSemidef (hy.2.posSemidef.smul hb)
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy.2

private lemma cont_matrix_abs_prop_lem_4 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    ContinuousOn (matrixMatrixDef_20 γ) {τ : Matrix (Fin g) (Fin g) ℂ | Siegel τ} := by
  intro τ hτ
  have diff_det_eq_of_matrix_lem_6 : IsUnit (matrixMatrixDef_60 γ τ).det := (matrix_linear_eq_lem_14128 g γ hγ τ hτ).1
  have hden : Continuous (matrixMatrixDef_60 γ) := by
    unfold matrixMatrixDef_60
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt (fun σ => (matrixMatrixDef_60 γ σ)⁻¹) τ := by
    have h1 : ContinuousAt Ring.inverse (matrixMatrixDef_60 γ τ).det := by
      have := NormedRing.inverse_continuousAt diff_det_eq_of_matrix_lem_6.unit
      rwa [IsUnit.unit_spec] at this
    exact (continuousAt_matrix_inv _ h1).comp hden.continuousAt
  have hnum : Continuous fun σ : Matrix (Fin g) (Fin g) ℂ =>
      (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * σ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ :=
    (continuous_const.matrix_mul continuous_id).add continuous_const
  have : ContinuousAt (matrixMatrixDef_20 γ) τ := by
    unfold matrixMatrixDef_20
    exact hnum.continuousAt.mul hinv
  exact this.continuousWithinAt

theorem linear_recurrence_eq_lem_910 : IsMatrixDetExistsPred48 := by
  classical
  intro g γ hγ h2
  obtain ⟨σ, ζ, -, absDef_164⟩ :=
    core_arithmetic_eq_lem_10676 matrix_linear_eq_lem_14128 g 2 (dvd_refl 2) two_pos γ hγ
  choose ε hε0 hε using fun c : CoreArithmeticNs3768 g 2 => linear_recurrence_eq_of_matrix_lem_18 hγ h2
    (fun j => ((c.1 j : ℕ) : ℤ)) (fun j => ((c.2 j : ℕ) : ℤ))
  have hθ : ∀ τ, Siegel τ → ∀ s, IsMatrixPropPred14 γ τ s → ∀ c,
      matrixDef_668 2 (matrixMatrixDef_20 γ τ) c = ε c * s * matrixDef_668 2 τ c := by
    intro τ hτ s hs c
    rw [linear_recurrence_eq_of_matrix_lem_34, linear_recurrence_eq_of_matrix_lem_34]
    exact hε c τ hτ s hs
  have diff_det_eq_of_matrix_lem_6 : ∀ τ, Siegel τ → (matrixMatrixDef_60 γ τ).det ≠ 0 := fun τ hτ =>
    (matrix_linear_eq_lem_14128 g γ hγ τ hτ).1.ne_zero
  set T : Matrix (CoreArithmeticNs3768 g 2) (CoreArithmeticNs3768 g 2) ℂ :=
    fun c d => if d = σ c then ζ c / ε c else 0 with hT
  set S : Set ℂ := ((T.charpoly.roots.map fun r => r ^ 2).toFinset : Set ℂ) with hS
  have h_finite_hyp_166 : S.Finite := Finset.finite_toSet _
  have zmodDef_48 : ∀ τ, Siegel τ → ∀ s, IsMatrixPropPred14 γ τ s →
      s ^ 2 / (matrixMatrixDef_60 γ τ).det ∈ S := by
    intro τ hτ s hs
    obtain ⟨h, h_log_height_hyp, hrel⟩ := absDef_164 τ hτ
    have hd := diff_det_eq_of_matrix_lem_6 τ hτ
    have h_step_hyp_6644 : h ^ 2 = (matrixMatrixDef_60 γ τ).det := h_log_height_hyp
    have infPlaceFinPlaceDiscrDef : h ≠ 0 := by
      rintro rfl
      exact hd (by rw [← h_step_hyp_6644]; ring)
    set V : CoreArithmeticNs3768 g 2 → ℂ := fun c => matrixDef_668 2 τ c with hV
    obtain ⟨c₀, hc₀⟩ := torus_fourier_eq_lem_50 g 2 (dvd_refl 2) two_pos τ hτ
    have hV0 : V ≠ 0 := fun h0 => hc₀ (congrFun h0 c₀)
    have h_step_hyp_27640 : T *ᵥ V = (s / h) • V := by
      ext c
      have e1 := hθ τ hτ s hs c
      have e2 := hrel c
      have e : ε c * s * V c = h * ζ c * V (σ c) := by
        rw [hV]; rw [← e1]; exact e2
      simp only [mulVec, dotProduct, hT, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (hε0 c) infPlaceFinPlaceDiscrDef]
      linear_combination -e
    have det_exists_lem_30 : (Matrix.scalar _ (s / h) - T) *ᵥ V = 0 := by
      have mvpoly_poly_supp_mem_lem_114 : (Matrix.scalar (CoreArithmeticNs3768 g 2) (s / h)) *ᵥ V = (s / h) • V := by
        ext c; simp [Matrix.scalar_apply, mulVec_diagonal]
      rw [sub_mulVec, mvpoly_poly_supp_mem_lem_114, h_step_hyp_27640, sub_self]
    have h_matrix_det_eq_zero_hyp : (Matrix.scalar _ (s / h) - T).det = 0 :=
      (Matrix.exists_mulVec_eq_zero_iff).1 ⟨V, hV0, det_exists_lem_30⟩
    have witt_subspace_prop_of_mvpoly_poly_lem_138 : s / h ∈ T.charpoly.roots := by
      rw [Polynomial.mem_roots (T.charpoly_monic.ne_zero), Polynomial.IsRoot, eval_charpoly]
      exact h_matrix_det_eq_zero_hyp
    have : s ^ 2 / (matrixMatrixDef_60 γ τ).det = (s / h) ^ 2 := by
      rw [← h_step_hyp_6644]; field_simp
    rw [this, hS]
    simp only [Finset.coe_sort_coe, Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_coe]
    exact ⟨s / h, witt_subspace_prop_of_mvpoly_poly_lem_138, rfl⟩
  have huniq : ∀ τ, Siegel τ → ∀ s s', IsMatrixPropPred14 γ τ s → IsMatrixPropPred14 γ τ s' →
      s = s' := by
    intro τ hτ s s' hs hs'
    obtain ⟨c₀, hc₀⟩ := torus_fourier_eq_lem_50 g 2 (dvd_refl 2) two_pos τ hτ
    have e := (hθ τ hτ s hs c₀).symm.trans (hθ τ hτ s' hs' c₀)
    exact mul_left_cancel₀ (hε0 c₀) (mul_right_cancel₀ hc₀ e)
  set F : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if hτ : Siegel τ then
    (core_arithmetic_ne_zero_of_matrix_lem_8 hγ h2 hτ).choose ^ 2 / (matrixMatrixDef_60 γ τ).det else 0 with h_step_hyp_33128
  have hF : ∀ τ (hτ : Siegel τ) s, IsMatrixPropPred14 γ τ s →
      F τ = s ^ 2 / (matrixMatrixDef_60 γ τ).det := by
    intro τ hτ s hs
    rw [h_step_hyp_33128]
    simp only [dif_pos hτ]
    rw [huniq τ hτ _ s (core_arithmetic_ne_zero_of_matrix_lem_8 hγ h2 hτ).choose_spec.2 hs]
  have hdc : Continuous fun τ => (matrixMatrixDef_60 γ τ).det := by
    unfold matrixMatrixDef_60
    exact ((continuous_const.matrix_mul continuous_id).add continuous_const).matrix_det
  have hcont : ContinuousOn F {τ | Siegel τ} := by
    intro τ₀ h_step_hyp_15398
    obtain ⟨c₀, hc₀⟩ := torus_fourier_eq_lem_50 g 2 (dvd_refl 2) two_pos τ₀ h_step_hyp_15398
    have h_cont_hyp_32 : ContinuousOn (fun τ => matrixDef_668 2 τ c₀) {τ | Siegel τ} :=
      ((core_arithmetic_eq_lem_10012 g 2).1 c₀).2.mono fun τ hτ => linear_recurrence_mem_of_matrix_lem_2 hτ
    have h_cont_hyp_234 : ContinuousOn (fun τ => matrixDef_668 2 (matrixMatrixDef_20 γ τ) c₀) {τ | Siegel τ} :=
      ((core_arithmetic_eq_lem_10012 g 2).1 c₀).2.comp (cont_matrix_abs_prop_lem_4 hγ)
        fun τ hτ => linear_recurrence_mem_of_matrix_lem_2 (matrix_linear_eq_lem_14128 g γ hγ τ hτ).2.1
    set G : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ =>
      (matrixDef_668 2 (matrixMatrixDef_20 γ τ) c₀ / (ε c₀ * matrixDef_668 2 τ c₀)) ^ 2 /
        (matrixMatrixDef_60 γ τ).det with h_step_hyp_17858
    have hG : ContinuousWithinAt G {τ | Siegel τ} τ₀ :=
      (((h_cont_hyp_234 τ₀ h_step_hyp_15398).div (continuousWithinAt_const.mul (h_cont_hyp_32 τ₀ h_step_hyp_15398))
        (mul_ne_zero (hε0 c₀) hc₀)).pow 2).div hdc.continuousWithinAt (diff_det_eq_of_matrix_lem_6 τ₀ h_step_hyp_15398)
    have hFG : ∀ τ, Siegel τ → matrixDef_668 2 τ c₀ ≠ 0 → F τ = G τ := by
      intro τ hτ coeff_ne_zero_of_val_lem
      obtain ⟨s, -, hs⟩ := core_arithmetic_ne_zero_of_matrix_lem_8 hγ h2 hτ
      rw [hF τ hτ s hs, h_step_hyp_17858]
      simp only
      rw [hθ τ hτ s hs c₀]
      have hq : ε c₀ * s * matrixDef_668 2 τ c₀ / (ε c₀ * matrixDef_668 2 τ c₀) = s := by
        rw [div_eq_iff (mul_ne_zero (hε0 c₀) coeff_ne_zero_of_val_lem)]; ring
      rw [hq]
    have coeff_ne_zero_of_val_lem : ∀ᶠ τ in nhdsWithin τ₀ {τ | Siegel τ}, matrixDef_668 2 τ c₀ ≠ 0 :=
      (h_cont_hyp_32 τ₀ h_step_hyp_15398).eventually (isOpen_compl_singleton.mem_nhds hc₀)
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : F =ᶠ[nhdsWithin τ₀ {τ | Siegel τ}] G := by
      filter_upwards [self_mem_nhdsWithin, coeff_ne_zero_of_val_lem] with τ hτ h_ne_zero_hyp_290
      exact hFG τ hτ h_ne_zero_hyp_290
    exact hG.congr_of_eventuallyEq matrix_linear_eq_of_mvpoly_poly_lem_12 (hFG τ₀ h_step_hyp_15398 hc₀)
  have h_step_hyp_33114 : Siegel (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
    refine ⟨Matrix.isSymm_one.smul I, ?_⟩
    have h1 : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [h1]
    exact Matrix.PosDef.one
  have hmaps : Set.MapsTo F {τ | Siegel τ} S := fun τ hτ => by
    obtain ⟨s, -, hs⟩ := core_arithmetic_ne_zero_of_matrix_lem_8 hγ h2 hτ
    rw [hF τ hτ s hs]
    exact zmodDef_48 τ hτ s hs
  refine ⟨F (I • 1), fun τ hτ s hs => ?_⟩
  have hc := convex_matrix_abs_eq_lem.isPreconnected.constant_of_mapsTo h_finite_hyp_166.isDiscrete hcont hmaps hτ h_step_hyp_33114
  rw [← hc, hF τ hτ s hs, div_mul_cancel₀ _ (diff_det_eq_of_matrix_lem_6 τ hτ)]

end Arithmetic2.AbelianHeights

