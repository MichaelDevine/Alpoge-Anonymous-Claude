import Proofs.MatrixLinear.CoreArithmeticNs4000MatrixLinearNs774
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs4000
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

theorem linear_recurrence_eq_of_matrix_lem_2 {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) :
    ((D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * ((D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A) = polynomial_rings_eq_of_matrix_lem_166 Ω := by
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← matrix_eq_lem_1354, ← map_mul, ← map_mul, hA, matrix_eq_lem_2880,
    smul_smul, smul_smul]
  convert one_smul ℂ (polynomial_rings_eq_of_matrix_lem_166 Ω); push_cast; field_simp
theorem matrix_norm_le_lem (h : PolynomialRingsNs232 Ω) {a : Matrix ι ι ℂ} (ha : aᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * a = polynomial_rings_eq_of_matrix_lem_166 Ω) :
    (-(polynomial_rings_eq_of_matrix_lem_166 Ω * aᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω)) * a = 1 ∧ a * (-(polynomial_rings_eq_of_matrix_lem_166 Ω * aᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω)) = 1 := by
  have : (-(polynomial_rings_eq_of_matrix_lem_166 Ω * aᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω)) * a = 1 := by
    rw [neg_mul, mul_assoc (polynomial_rings_eq_of_matrix_lem_166 Ω), mul_assoc (polynomial_rings_eq_of_matrix_lem_166 Ω), ha, ← map_mul, h.sq]; simp
  exact ⟨this, mul_eq_one_comm.1 this⟩
theorem matrix_eq_lem_1524 {A B : Matrix ι ι ℤ} (h : polynomial_rings_eq_of_matrix_lem_166 A = polynomial_rings_eq_of_matrix_lem_166 B) : A = B := by
  ext i j; exact Int.cast_injective (congrFun (congrFun h i) j : (A i j : ℂ) = B i j)

theorem sum_eq_lem_20 {χ₁ χ₂ h_step_hyp_27192 h_step_hyp_37410 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' h_matrix_hyp_26 : Matrix ι ι ℝ} {h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_2392 h_step_hyp_3756 : (ι → ℂ) → ℂ}
    {u₁ tensorLiouvilleDef_56 : ℕ → Matrix ι ι ℤ} (D₁ : SchemesCurvesNs262 Ω χ₁ J₁ h_step_hyp_44734) (D₂ : SchemesCurvesNs262 Ω χ₂ J₂ h_step_hyp_59700) (D₁' : SchemesCurvesNs262 Ω h_step_hyp_27192 J₁' h_step_hyp_2392)
    (D₂' : SchemesCurvesNs262 Ω h_step_hyp_37410 h_matrix_hyp_26 h_step_hyp_3756) (h₁ : MatrixLinearNs1674 Ω σ h_step_hyp_44734 h_step_hyp_2392 u₁) (h₂ : MatrixLinearNs1674 Ω σ h_step_hyp_59700 h_step_hyp_3756 tensorLiouvilleDef_56)
    {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (matrix_eq_zero_lem_168 : artin_galois_iff_lem_86 A * J₁ = J₂ * artin_galois_iff_lem_86 A) :
    ∃ B : Matrix ι ι ℤ, Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω ∧ (∀ N, 0 < N → MatrixLinearNs774 N (tensorLiouvilleDef_56 N * A) (B * u₁ N)) ∧
      artin_galois_iff_lem_86 B * J₁' = h_matrix_hyp_26 * artin_galois_iff_lem_86 B := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := linear_recurrence_eq_of_matrix_lem_2 hD hA
  set a := (D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A with matrix_det_le_of_cont_lem
  set A' := -(Ω * Aᵀ * Ω) with hA'
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := matrix_norm_le_lem hF ha
  have h_step_hyp_62102 : -(polynomial_rings_eq_of_matrix_lem_166 Ω * aᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω) = (D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A' := by
    simp [matrix_det_le_of_cont_lem, hA', matrix_eq_lem_1354]
  rw [h_step_hyp_62102] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
  have h_step_hyp_46682 : A * A' = ((D : ℤ) ^ 2) • 1 := matrix_eq_lem_1524 (by
    rw [map_mul, matrix_eq_lem_2880, map_one, ← core_arithmetic_le_lem_2850, matrix_det_le_of_cont_lem, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
    convert (one_smul ℂ _).symm; push_cast; field_simp)
  set a' := (D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 A' with h_step_hyp_53620
  have ha' : a'ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * a' = polynomial_rings_eq_of_matrix_lem_166 Ω := by
    calc a'ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * a' = (a * a')ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * (a * a') := by
          conv_lhs => rw [← ha]
          rw [transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [core_arithmetic_le_lem_2850]; simp
  have h_eq_hyp_1068 : a * matrixMatrixDef_14 J₁ = matrixMatrixDef_14 J₂ * a := by
    rw [matrix_det_le_of_cont_lem, smul_mul_assoc, mul_smul_comm, ← matrix_eq_lem_2388, ← map_mul, ← map_mul, matrix_eq_zero_lem_168]
  have h_step_hyp_29296 : a' * matrixMatrixDef_14 J₂ = matrixMatrixDef_14 J₁ * a' := by
    rw [← mul_one (a' * _), ← core_arithmetic_le_lem_2850, ← mul_assoc, mul_assoc a', ← h_eq_hyp_1068, ← mul_assoc, core_arithmetic_le_lem_4728, one_mul]
  have hp := D₂.proj (complex_analytic_mem_of_matrix_lem_4 ha' h_step_hyp_29296 D₁.artin_galois_prop_lem_1672) (fun h => D₁.ne (funext fun y => by
      simpa [core_arithmetic_le_lem_4728] using congrFun h (a *ᵥ y))) hD (fun m => funext fun y => by
    have : a' *ᵥ submoduleDef_248 (((2 * D : ℕ) : ℤ) • m) = submoduleDef_248 (A' *ᵥ m + A' *ᵥ m) := by
      rw [matrix_eq_lem_2930, h_step_hyp_53620, mulVec_smul, smul_mulVec, smul_smul, matrix_eq_lem_1022, map_add, ← two_smul ℂ]
      congr 1; push_cast; field_simp
    rw [complex_analytic_eq_of_matrix_lem_14 ha', this, D₁.law, D₁.complex_analytic_eq_lem_908, one_smul])
  obtain ⟨G, hG, N₀, hN₀, hrel⟩ := core_arithmetic_eq_of_matrix_lem_692 (Ω := Ω) (J' := J₁') (σ := σ) (u := u₁) (fun y => a *ᵥ y) (by
    rintro f ⟨x, hx, rfl⟩
    have hq : ComplexAnalyticNs62 (a' *ᵥ x) := by rw [h_step_hyp_53620, smul_mulVec]; exact (hx.mul _).core_arithmetic_eq_lem_300 hD
    convert h₁.matrix_linear_prop_lem_2374 D₁' hq using 2
    rw [complex_analytic_eq_of_matrix_lem_14 ha', mulVec_mulVec, core_arithmetic_le_lem_4728, one_mulVec]) hp
  obtain ⟨w₁, m₁, hw₁⟩ := h₁.core_arithmetic_eq_lem_90 D₁'
  obtain ⟨w₂, m₂, hw₂⟩ := h₂.core_arithmetic_eq_lem_90 D₂'
  obtain ⟨κ, hκ, core_arithmetic_eq_lem_15176⟩ := h₂.val
  let b : ℕ → Matrix ι ι ℤ := fun N => tensorLiouvilleDef_56 N * A * w₁ N
  have core_arithmetic_ne_zero_lem_468 : ∀ N N', 0 < N' → N ∣ N' → MatrixLinearNs774 N (b N) (b N') := fun N N' h h' => matrix_zmod_iff_lem_18.2 (by
    simp only [b, map_mul, matrix_zmod_iff_lem_18.1 (h₂.core_arithmetic_ne_zero_lem_468 N N' h h'), matrix_zmod_iff_lem_18.1 (m₁.core_arithmetic_ne_zero_lem_468 N N' h h')])
  have star : ∀ N N' : ℕ, N₀ ∣ N → 0 < N' → 2 * N ^ 2 ∣ N' → ∀ t, (N : ℂ) • t ∈ complexAnalyticDef_22 ι →
      κ * h_step_hyp_3756 (polynomial_rings_eq_of_matrix_lem_166 (b N') *ᵥ t) = G ((D : ℂ) • t) := fun N N' c1 c2 matrix_linear_eq_lem_12938 t ht => by
    have h_step_hyp_24056 : (N : ℂ) • (D : ℂ) • t ∈ complexAnalyticDef_22 ι := by rw [smul_comm]; exact complex_analytic_mem_lem_140 D ht
    have e1 := (hrel N N' c1 c2 matrix_linear_eq_lem_12938 _ (complex_analytic_mem_of_matrix_lem_2 (w₁ N') h_step_hyp_24056)).1
    obtain ⟨v, hv', e⟩ := (matrix_zmod_iff_lem_18.2 (by simpa using (hw₁ N' c2).2) : MatrixLinearNs774 N' (u₁ N' * w₁ N') 1).matrix_linear_exists_of_matrix_lem_40 matrix_linear_eq_lem_12938 h_step_hyp_24056
    rw [mulVec_mulVec _ (polynomial_rings_eq_of_matrix_lem_166 (u₁ N')), ← map_mul, e, map_one, one_mulVec, (hrel N N' c1 c2 matrix_linear_eq_lem_12938 _ h_step_hyp_24056).2 v hv'] at e1
    have e2 := core_arithmetic_eq_lem_15176 N N' c2 matrix_linear_eq_lem_12938 _ (complex_analytic_mem_of_matrix_lem_2 A (complex_analytic_mem_of_matrix_lem_2 (w₁ N') ht))
    beta_reduce at e1
    rw [← e1, matrix_det_le_of_cont_lem, smul_mulVec, mulVec_smul, mulVec_smul, inv_smul_smul₀ h0, e2]
    simp only [b, map_mul, mulVec_mulVec, mul_assoc]
  have h_cont_hyp_150 := hG.1.1
  obtain ⟨B, hB⟩ := D₂'.cont_eq_lem core_arithmetic_ne_zero_lem_468 (G := fun t => ‖G ((D : ℂ) • t)‖ / ‖κ‖) (by fun_prop)
    (by
      rintro t t' ⟨N, hN, ht⟩ ht' ⟨N₁, hN₁, hg⟩
      have c : 0 < 2 * (N * N₀) ^ 2 * N₁ := by positivity
      rw [← star (N * N₀) _ (Dvd.intro_left _ rfl) c (Dvd.intro _ rfl) t (complex_analytic_mem_lem_70 (Dvd.intro _ rfl) ht), norm_mul,
        ← D₂'.norm_eq_lem_320 (ComplexAnalyticNs62.mul ⟨N, hN, ht⟩ _).core_arithmetic_le_lem_14 (hg _ c (Dvd.intro_left _ rfl)), add_sub_cancel,
        mul_div_cancel_left₀ _ (norm_ne_zero_iff.2 hκ)])
    (by
      intro t' ht'
      obtain ⟨n, hn, hz⟩ := (ht'.core_arithmetic_eq_lem_300 hD).core_arithmetic_eq_lem_300 hD
      refine ⟨_, ComplexAnalyticNs62.mul ⟨n, hn, hz⟩ (u₁ n * A' * w₂ n), n, hn, fun N hN hd => ?_⟩
      have : MatrixLinearNs774 n (((D : ℤ) ^ 2) • 1) (b N * (u₁ n * A' * w₂ n)) := matrix_zmod_iff_lem_18.2 (by
        rw [map_mul, ← matrix_zmod_iff_lem_18.1 (core_arithmetic_ne_zero_lem_468 n N hN hd)]
        simp only [b, map_mul, mul_assoc]
        rw [← mul_assoc (rho n (w₁ n)), (hw₁ n hn).1, one_mul, ← mul_assoc (rho n A), ← map_mul _ A, h_step_hyp_46682, matrix_zmod_iff_lem,
          map_one, smul_mul_assoc, mul_smul_comm, one_mul, (hw₂ n hn).2])
      obtain ⟨v, core_arithmetic_eq_lem_15176, e⟩ := this.suppCoeffDef (e := 1) (N := n) (by simp) hz
      rw [matrix_eq_lem_2880, map_one, smul_mulVec, one_mulVec, smul_smul, smul_smul] at e
      rw [mulVec_mulVec, ← map_mul]
      convert core_arithmetic_eq_lem_15176 using 1
      have h1 : ((((D : ℤ) ^ 2 : ℤ) : ℂ) * (D : ℂ)⁻¹ * (D : ℂ)⁻¹) = 1 := by push_cast; field_simp
      rw [h1, one_smul, Nat.cast_one, one_smul] at e
      rw [sub_eq_iff_eq_add']; exact e)
  have link : ∀ N, 0 < N → MatrixLinearNs774 N (tensorLiouvilleDef_56 N * A) (B * u₁ N) := fun N hN => matrix_zmod_iff_lem_18.2 (by
    rw [map_mul _ B, matrix_zmod_iff_lem_18.1 (hB N hN)]
    simp only [b, map_mul, mul_assoc, (hw₁ N hN).1, mul_one])
  have hBs : Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω := matrix_linear_exists_of_matrix_lem_56 fun N hN => matrix_zmod_iff_lem_18.2 (by
    obtain ⟨k₁, e₁, c₁⟩ := h₁.mul N hN
    obtain ⟨k₂, e₂, c₂⟩ := h₂.mul N hN
    have hk := zmod_eq_lem_1032 hN (e₁.symm.trans e₂)
    rw [matrix_zmod_iff_lem_18, map_mul, map_mul, matrix_zmod_eq_lem_50, matrix_zmod_iff_lem] at c₁ c₂
    have c₃ := congrArg (rho N) hA
    rw [map_mul, map_mul, matrix_zmod_eq_lem_50, matrix_zmod_iff_lem] at c₃ ⊢
    rw [matrix_zmod_iff_lem_18.1 (hB N hN)]
    simp only [b, map_mul]
    have c₄ := (hw₁ N hN).2
    generalize rho N (u₁ N) = U at *
    generalize rho N (tensorLiouvilleDef_56 N) = V at *
    generalize rho N (w₁ N) = W at *
    generalize rho N A = X at *
    generalize rho N Ω = O at *
    calc (V * X * W)ᵀ * O * (V * X * W) = Wᵀ * (Xᵀ * (Vᵀ * O * V) * X) * W := by
          simp only [transpose_mul, mul_assoc]
      _ = Wᵀ * ((((D : ℤ) ^ 2 : ℤ) : ZMod N) • (Uᵀ * O * U)) * W := by
          rw [c₂, c₁, mul_smul_comm, smul_mul_assoc, c₃, hk, smul_comm]
      _ = (((D : ℤ) ^ 2 : ℤ) : ZMod N) • ((U * W)ᵀ * O * (U * W)) := by
          simp only [transpose_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]
      _ = _ := by rw [c₄]; simp)
  refine ⟨B, hBs, link, ?_⟩
  have hβ := linear_recurrence_eq_of_matrix_lem_2 hD hBs
  set β := (D : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 B with h_eq_hyp_6626
  have core_arithmetic_eq_lem_7230 : ∀ y, κ * h_step_hyp_3756 (β *ᵥ y) = G y := by
    refine ComplexAnalyticNs196.sum_eq_of_matrix_lem_2 ((complex_analytic_eq_lem_110 κ).mul (by simpa using D₂'.artin_galois_prop_lem_1672.1.comp β.mulVecLin 0)) hG.1 fun y hy => ?_
    obtain ⟨N, hN, ht⟩ := hy.core_arithmetic_eq_lem_300 hD
    have ht' := complex_analytic_mem_lem_70 (Dvd.intro N₀ rfl) ht
    have c : 0 < 2 * (N * N₀) ^ 2 := by positivity
    obtain ⟨v, core_arithmetic_eq_lem_15176, e⟩ := (hB _ c).matrix_linear_exists_of_matrix_lem_40 dvd_rfl ht'
    rw [h_eq_hyp_6626, smul_mulVec, ← mulVec_smul, e, D₂'.convex_measure_exists_lem_240 (complex_analytic_mem_of_matrix_lem_2 _ ht') core_arithmetic_eq_lem_15176,
      star _ _ (Dvd.intro_left _ rfl) c dvd_rfl _ ht', smul_inv_smul₀ h0]
  have h_step_hyp_7524 : ∀ p q, artinGaloisDef_26 Ω (polynomial_rings_eq_of_matrix_lem_166 B *ᵥ (matrixMatrixDef_14 J₁' *ᵥ p + I • p)) (matrixMatrixDef_14 h_matrix_hyp_26 *ᵥ q + I • q) = 0 := fun p q => by
    refine IsCoreArithmeticEqPred2 hF D₂'.ne (fun c y => ?_) (D₂'.artin_galois_prop_lem_1672.2 _ (complex_analytic_eq_lem_636 D₂'.sq q))
    set v := (c * D) • (matrixMatrixDef_14 J₁' *ᵥ p + I • p) with h_eq_hyp_6104
    have e1 : c • polynomial_rings_eq_of_matrix_lem_166 B *ᵥ (matrixMatrixDef_14 J₁' *ᵥ p + I • p) = β *ᵥ v := by
      rw [h_eq_hyp_6626, h_eq_hyp_6104, smul_mulVec, mulVec_smul, smul_smul]; congr 1; field_simp
    obtain ⟨z, rfl⟩ : ∃ z, y = β *ᵥ z := ⟨-(polynomial_rings_eq_of_matrix_lem_166 Ω * βᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω) *ᵥ y, by rw [mulVec_mulVec, (matrix_norm_le_lem hF hβ).2, one_mulVec]⟩
    have e2 := hG.2 v (by rw [h_eq_hyp_6104, mulVec_smul, complex_analytic_eq_lem_636 D₁'.sq, smul_comm]) z
    rw [← core_arithmetic_eq_lem_7230, ← core_arithmetic_eq_lem_7230, mulVec_add, mul_left_comm] at e2
    rw [e1, mul_left_cancel₀ hκ e2, matrix_exists_lem_178, hβ]; rfl
  have h_step_hyp_61992 : artin_galois_iff_lem_86 Ω * artin_galois_iff_lem_86 Ω = -1 := by rw [← map_mul, hF.sq]; simp
  have h3 : (artin_galois_iff_lem_86 B * J₁')ᵀ * artin_galois_iff_lem_86 Ω + (artin_galois_iff_lem_86 B)ᵀ * (artin_galois_iff_lem_86 Ω * h_matrix_hyp_26) = 0 := by
    ext i j
    have := congrArg im (h_step_hyp_7524 (sumDef (Pi.single i 1)) (sumDef (Pi.single j 1)))
    rw [← matrix_eq_lem_2388 B, mulVec_add, mulVec_smul] at this
    simp only [complex_analytic_eq_of_matrix_lem_26, complex_analytic_eq_lem_564, complex_analytic_eq_lem_866, complex_analytic_eq_lem_218, complex_analytic_eq_zero_lem_10, artinGaloisDef_26, ← matrix_eq_lem_2388 Ω, mulVec_add, mulVec_smul] at this
    simpa [dotProduct, sumDef, mul_apply, mulVec, Pi.single_apply, Finset.sum_add_distrib, add_comm, mul_comm] using this
  rw [eq_neg_of_add_eq_zero_right D₂'.sp, mul_neg, ← mul_assoc, ← transpose_mul, ← sub_eq_add_neg, ← sub_mul] at h3
  have h4 := congrArg (· * artin_galois_iff_lem_86 Ω) h3
  simp only [mul_assoc, h_step_hyp_61992, mul_neg, mul_one, zero_mul, neg_eq_zero, sub_eq_zero] at h4
  exact transpose_injective h4

variable {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ witt_fld h_step_hyp_34896 : (ι → ℂ) → ℂ} {u u' : ℕ → Matrix ι ι ℤ}
theorem matrix_det_ne_zero_lem_32 (n : ℤ) (X : Matrix ι ι ℤ) : artin_galois_iff_lem_86 (n • X) = (n : ℝ) • artin_galois_iff_lem_86 X := by
  ext i j; rw [matrix_eq_lem_1920, Matrix.smul_apply, Matrix.smul_apply, matrix_eq_lem_1920]; simp
theorem matrix_det_exists_lem_8 {S : Matrix ι ι ℤ} (h : S.det ≠ 0) : IsUnit (artin_galois_iff_lem_86 S) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, artin_galois_iff_lem_86, ← RingHom.map_det]; simpa using h
theorem matrix_exists_lem_208 (D₁ : SchemesCurvesNs262 Ω χ J Θ) (D₁' : SchemesCurvesNs262 Ω χ' J' witt_fld) (h : MatrixLinearNs1674 Ω σ Θ witt_fld u) {t : Matrix ι ι ℤ}
    (ht : tᵀ * Ω + Ω * t = 0) (matrix_eq_zero_lem_168 : artin_galois_iff_lem_86 t * J = J * artin_galois_iff_lem_86 t) : ∃ (Δ : ℤ) (T : Matrix ι ι ℤ), Δ ≠ 0 ∧
      (∀ N, 0 < N → MatrixLinearNs774 N (u N * (Δ • t)) (T * u N)) ∧ artin_galois_iff_lem_86 T * J' = J' * artin_galois_iff_lem_86 T := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (insert 0 t.charpoly.roots.toFinset)
  simp only [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_roots t.charpoly_monic.ne_zero, not_or,
    Polynomial.IsRoot, eval_charpoly, scalar_apply, ← smul_one_eq_diagonal] at hc
  obtain ⟨hc, hδ⟩ := hc
  set P := c • (1 : Matrix ι ι ℤ) + t with hP
  set Q := c • (1 : Matrix ι ι ℤ) - t with hQ
  have hD : 0 < Q.det.natAbs ^ 2 := by positivity
  have hD' : ((Q.det.natAbs ^ 2 : ℕ) : ℤ) = Q.det * Q.det := by push_cast; rw [sq_abs, sq]
  set D := Q.det.natAbs ^ 2
  set A := Q.det • (P * Q.adjugate) with hA
  have h_eq_hyp_7572 : A * Q = (D : ℤ) • P := by
    rw [hA, smul_mul_assoc, mul_assoc, adjugate_mul, mul_smul_comm, mul_one, smul_smul, hD']
  have hPQ : Pᵀ * Ω * P = Qᵀ * Ω * Q := by
    simp only [hP, hQ, transpose_add, transpose_sub, transpose_smul, transpose_one, add_mul, mul_add, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, eq_neg_of_add_eq_zero_left ht]
    module
  have mvpoly_poly_eq_lem_1628 : artin_galois_iff_lem_86 P * J = J * artin_galois_iff_lem_86 P := by simp only [hP, map_add, matrix_det_ne_zero_lem_32, map_one, add_mul, mul_add, matrix_eq_zero_lem_168]; simp
  have IsZmodLePred10 : artin_galois_iff_lem_86 Q * J = J * artin_galois_iff_lem_86 Q := by simp only [hQ, map_sub, matrix_det_ne_zero_lem_32, map_one, sub_mul, mul_sub, matrix_eq_zero_lem_168]; simp
  obtain ⟨B, -, hB, h_le_hyp_8136⟩ := sum_eq_lem_20 D₁ D₁ D₁' D₁' h h (A := A) hD (by
      calc Aᵀ * Ω * A = (Q.det * Q.det) • (Q.adjugateᵀ * (Pᵀ * Ω * P) * Q.adjugate) := by
            simp only [hA, transpose_smul, transpose_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        _ = (Q.det * Q.det) • ((Q * Q.adjugate)ᵀ * Ω * (Q * Q.adjugate)) := by
            rw [hPQ]; simp only [transpose_mul, mul_assoc]
        _ = _ := by
            simp only [mul_adjugate, transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
              mul_one, hD', sq])
    ((matrix_det_exists_lem_8 hδ).mul_right_cancel (by
      rw [mul_assoc, ← IsZmodLePred10, ← mul_assoc, mul_assoc J, ← map_mul, h_eq_hyp_7572, matrix_det_ne_zero_lem_32, smul_mul_assoc, mul_smul_comm, mvpoly_poly_eq_lem_1628]))
  set S := (D : ℤ) • (1 : Matrix ι ι ℤ) + B with hS
  have hE : ∀ N, 0 < N → ((D : ℤ) : ZMod N) • (rho N (u N) * ((c : ZMod N) • 1 + rho N t)) =
      rho N B * rho N (u N) * ((c : ZMod N) • 1 - rho N t) := fun N hN => by
    have e1 := congrArg (rho N) h_eq_hyp_7572
    have e2 := matrix_zmod_iff_lem_18.1 (hB N hN)
    simp only [map_mul, matrix_zmod_iff_lem, hP, hQ, map_add, map_sub, map_one] at e1 e2
    rw [← e2, mul_assoc, e1, mul_smul_comm]
  have h_step_hyp_39036 : ∀ N, rho N S = ((D : ℤ) : ZMod N) • 1 + rho N B := fun N => by rw [hS, map_add, matrix_zmod_iff_lem, map_one]
  have hΔ : S.det ≠ 0 := fun h0 => by
    obtain ⟨w, -, hw⟩ := h.core_arithmetic_eq_lem_90 D₁'
    have : (2 * c * D) ^ Fintype.card ι = 0 := matrix_eq_zero_lem_14 fun N hN => by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have e1 : rho N S * (rho N (u N) * ((c : ZMod N) • 1 - rho N t)) = ((2 * c * D : ℤ) : ZMod N) • rho N (u N) := by
        rw [h_step_hyp_39036, add_mul, ← mul_assoc (rho N B), ← hE N hN]
        simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add, mul_sub]
        push_cast; module
      have e2 := congrArg (fun X => (X * rho N (w N)).det) e1
      have matrix_linear_eq_lem_9940 : (rho N S).det = 0 := by rw [rho, ← RingHom.map_det, h0, map_zero]
      simp only [smul_mul_assoc, (hw N hN).2, det_mul, matrix_linear_eq_lem_9940, zero_mul, det_smul, det_one, mul_one] at e2
      rw [Int.cast_pow, ← e2]
    have h2 := pow_eq_zero_iff (M₀ := ℤ) (n := Fintype.card ι + 1) (a := 2 * c * D) (by omega)
    rw [pow_succ, this, zero_mul] at h2
    exact mul_ne_zero (mul_ne_zero two_ne_zero hc) (by exact_mod_cast hD.ne') (h2.1 rfl)
  refine ⟨S.det, S.adjugate * (c • (B - (D : ℤ) • 1)), hΔ, fun N hN => matrix_zmod_iff_lem_18.2 ?_, (matrix_det_exists_lem_8 hΔ).mul_left_cancel ?_⟩
  · have e1 : rho N S * (rho N (u N) * rho N t) = rho N (c • (B - (D : ℤ) • 1)) * rho N (u N) := by
      have := hE N hN
      simp only [h_step_hyp_39036, matrix_zmod_iff_lem, map_sub, map_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_add, mul_sub,
        add_mul, sub_mul, mul_assoc] at this ⊢
      linear_combination (norm := module) this
    rw [map_mul, map_mul, map_mul, mul_assoc, ← e1, ← mul_assoc, ← map_mul _ S.adjugate, adjugate_mul, matrix_zmod_iff_lem,
      matrix_zmod_iff_lem, map_one, smul_mul_assoc, mul_smul_comm, one_mul]
  · have cS : artin_galois_iff_lem_86 S * J' = J' * artin_galois_iff_lem_86 S := by simp only [hS, map_add, matrix_det_ne_zero_lem_32, map_one, add_mul, mul_add, h_le_hyp_8136]; simp
    rw [← mul_assoc, ← mul_assoc _ J', cS,           mul_assoc J', ← map_mul, ← mul_assoc, mul_adjugate]
    simp only [map_mul, matrix_det_ne_zero_lem_32, map_sub, map_one,   smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_sub, sub_mul,
      h_le_hyp_8136]
theorem MatrixLinearNs1674.sum_prod_mem_of_mvpoly_poly_lem (h : MatrixLinearNs1674 Ω σ Θ witt_fld u) : MatrixLinearNs1674 (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => witt_fld (y ∘ .inl) * witt_fld (y ∘ .inr)) fun N => fromBlocks (u N) 0 0 (u N) := by
  obtain ⟨κ, hκ, core_arithmetic_eq_lem_15176⟩ := h.val
  refine ⟨fun N N' a b => ?_, fun N hN => ?_, κ * κ, mul_ne_zero hκ hκ, fun N N' a b y ⟨m, hm⟩ => ?_⟩
  · have := h.core_arithmetic_ne_zero_lem_468 N N' a b
    rintro (i | i) (j | j) <;> first | exact this i j | simp
  · obtain ⟨k, h1, h2⟩ := h.mul N hN
    refine ⟨k, h1, ?_⟩
    simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul, transpose_zero, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, smul_zero]
    rintro (i | i) (j | j) <;> first | exact h2 i j | simp
  · have e1 : (polynomial_rings_eq_of_matrix_lem_166 (fromBlocks (u N') 0 0 (u N')) *ᵥ y) ∘ .inl = polynomial_rings_eq_of_matrix_lem_166 (u N') *ᵥ (y ∘ .inl) := by
      ext i; simp [mulVec, dotProduct, matrix_eq_lem_2764]
    have e2 : (polynomial_rings_eq_of_matrix_lem_166 (fromBlocks (u N') 0 0 (u N')) *ᵥ y) ∘ .inr = polynomial_rings_eq_of_matrix_lem_166 (u N') *ᵥ (y ∘ .inr) := by
      ext i; simp [mulVec, dotProduct, matrix_eq_lem_2764]
    rw [map_mul, e1, e2, core_arithmetic_eq_lem_15176 N N' a b (y ∘ .inl) ⟨m ∘ .inl, funext fun i => congrFun hm (.inl i)⟩,
      core_arithmetic_eq_lem_15176 N N' a b (y ∘ .inr) ⟨m ∘ .inr, funext fun i => congrFun hm (.inr i)⟩]
    ring
theorem matrix_exists_lem_180 (D₁ : SchemesCurvesNs262 Ω χ J Θ) (D₁' : SchemesCurvesNs262 Ω χ' J' witt_fld) (h : MatrixLinearNs1674 Ω σ Θ witt_fld u) {φ : Matrix ι ι ℤ}
    (matrix_eq_zero_lem_168 : artin_galois_iff_lem_86 φ * J = J * artin_galois_iff_lem_86 φ) : ∃ (Δ : ℤ) (T : Matrix ι ι ℤ), Δ ≠ 0 ∧
      (∀ N, 0 < N → MatrixLinearNs774 N (u N * (Δ • φ)) (T * u N)) ∧ artin_galois_iff_lem_86 T * J' = J' * artin_galois_iff_lem_86 T := by
  have hb : ∀ a b c d : Matrix ι ι ℤ, artin_galois_iff_lem_86 (fromBlocks a b c d) = fromBlocks (artin_galois_iff_lem_86 a) (artin_galois_iff_lem_86 b) (artin_galois_iff_lem_86 c) (artin_galois_iff_lem_86 d) := fun a b c d => by
    ext (i | i) (j | j) <;> rfl
  have h_step_hyp_61992 : artin_galois_iff_lem_86 Ω * artin_galois_iff_lem_86 Ω = -1 := by rw [← map_mul, D₁.form.sq]; simp
  have a1 := eq_neg_of_add_eq_zero_right D₁.sp
  have a2 : J * artin_galois_iff_lem_86 Ω = -(artin_galois_iff_lem_86 Ω * Jᵀ) := by
    have := congrArg (fun X => artin_galois_iff_lem_86 Ω * X * artin_galois_iff_lem_86 Ω) a1
    simp only [← mul_assoc, h_step_hyp_61992, mul_neg, neg_mul, one_mul] at this
    rw [mul_assoc _ (artin_galois_iff_lem_86 Ω), h_step_hyp_61992] at this
    simpa [neg_eq_iff_eq_neg] using this
  obtain ⟨Δ, T, h1, h2, h3⟩ := matrix_exists_lem_208 D₁.sum_prod_mem_of_mvpoly_poly_lem D₁'.sum_prod_mem_of_mvpoly_poly_lem h.sum_prod_mem_of_mvpoly_poly_lem (t := fromBlocks 0 φ (Ω * φᵀ * Ω) 0) (by
      have mvpoly_poly_eq_lem_1986 : (Ω * φᵀ * Ω)ᵀ * Ω + Ω * φ = 0 := by simp [D₁.form.mvpolyPolySumDef_28, mul_assoc, D₁.form.sq]
      have polynomial_rings_eq_lem_4406 : φᵀ * Ω + Ω * (Ω * φᵀ * Ω) = 0 := by simp [← mul_assoc, D₁.form.sq]
      simp only [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, transpose_zero, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, fromBlocks_zero]) (by
      have mvpoly_poly_eq_lem_1986 : artin_galois_iff_lem_86 (Ω * φᵀ * Ω) * J = J * artin_galois_iff_lem_86 (Ω * φᵀ * Ω) := by
        rw [map_mul, map_mul, matrix_eq_lem_1882, mul_assoc, a1, ← mul_assoc J, ← mul_assoc J, a2, mul_neg, neg_mul, neg_mul,
          ← mul_assoc, mul_assoc (artin_galois_iff_lem_86 Ω), mul_assoc (artin_galois_iff_lem_86 Ω) Jᵀ, ← transpose_mul, ← transpose_mul, matrix_eq_zero_lem_168]
      simp only [hb, fromBlocks_multiply, map_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, mvpoly_poly_eq_lem_1986, matrix_eq_zero_lem_168])
  refine ⟨Δ, T.toBlocks₁₂, h1, fun N hN i j => ?_, ?_⟩
  · have := h2 N hN (.inl i) (.inr j)
    rw [← fromBlocks_toBlocks T] at this
    simp only [fromBlocks_smul, fromBlocks_multiply, smul_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add] at this
    exact this
  · rw [← fromBlocks_toBlocks T, hb] at h3
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_inj] at h3
    exact h3.2.1
theorem MatrixLinearNs1674.trans {σ' : ℂ ≃+* ℂ} (h : MatrixLinearNs1674 Ω σ Θ witt_fld u) (h' : MatrixLinearNs1674 Ω σ' witt_fld h_step_hyp_34896 u') :
    MatrixLinearNs1674 Ω (σ.trans σ') Θ h_step_hyp_34896 fun N => u' N * u N := by
  obtain ⟨κ, hκ, core_arithmetic_eq_lem_15176⟩ := h.val
  obtain ⟨κ', hκ', hv'⟩ := h'.val
  refine ⟨fun N N' a b => matrix_zmod_iff_lem_18.2 ?_, fun N hN => ?_, σ' κ * κ', by simp [hκ, hκ'], fun N N' a b y hy => ?_⟩
  · simp only [map_mul, matrix_zmod_iff_lem_18.1 (h.core_arithmetic_ne_zero_lem_468 N N' a b), matrix_zmod_iff_lem_18.1 (h'.core_arithmetic_ne_zero_lem_468 N N' a b)]
  · obtain ⟨k, a, b⟩ := h.mul N hN
    obtain ⟨k', a', b'⟩ := h'.mul N hN
    refine ⟨k * k', ?_, ?_⟩
    · rw [RingEquiv.trans_apply, a, ← mul_one_div, zmod_lt_lem_6 a', Int.cast_mul, mul_div_assoc]
    · simp only [matrix_zmod_iff_lem_18, map_mul, matrix_zmod_eq_lem_50, matrix_zmod_iff_lem, transpose_mul] at b b' ⊢
      rw [mul_assoc, mul_assoc, ← mul_assoc (rho N Ω), ← mul_assoc (rho N (u' N))ᵀ, ← mul_assoc (rho N (u' N))ᵀ, b',
        smul_mul_assoc, mul_smul_comm, ← mul_assoc, b, smul_smul, Int.cast_mul, mul_comm]
  · rw [RingEquiv.trans_apply, core_arithmetic_eq_lem_15176 N N' a b y hy, map_mul, hv' N N' a b _ (complex_analytic_mem_of_matrix_lem_2 _ hy), map_mul, mulVec_mulVec,
      mul_assoc]
theorem linear_recurrence_ne_zero_of_matrix_lem_2 (D₁ : SchemesCurvesNs262 Ω χ J Θ) (D₁' : SchemesCurvesNs262 Ω χ' J' witt_fld) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω)
    (hχ : ∀ m, χ' (γ *ᵥ m) = χ m) (matrix_eq_zero_lem_168 : artin_galois_iff_lem_86 γ * J = J' * artin_galois_iff_lem_86 γ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, Θ y = κ * witt_fld (polynomial_rings_eq_of_matrix_lem_166 γ *ᵥ y) := by
  have ha : (polynomial_rings_eq_of_matrix_lem_166 γ)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * polynomial_rings_eq_of_matrix_lem_166 γ = polynomial_rings_eq_of_matrix_lem_166 Ω := by rw [← matrix_eq_lem_1354, ← map_mul, ← map_mul, hγ]
  obtain ⟨c, hc⟩ := D₁.uniq _ (complex_analytic_mem_of_matrix_lem_4 ha (by rw [← matrix_eq_lem_2388, ← map_mul, ← map_mul, matrix_eq_zero_lem_168]) D₁'.artin_galois_prop_lem_1672) fun m =>
    funext fun y => by rw [complex_analytic_eq_of_matrix_lem_14 ha, matrix_eq_lem_1022, D₁'.law, hχ]; rfl
  have h0 : c ≠ 0 := fun h => D₁'.ne (funext fun y => by
    simpa [h, (matrix_norm_le_lem D₁.form ha).2, -mul_neg] using congrFun hc ((-(polynomial_rings_eq_of_matrix_lem_166 Ω * (polynomial_rings_eq_of_matrix_lem_166 γ)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω)) *ᵥ y))
  refine ⟨c⁻¹, inv_ne_zero h0, fun y => ?_⟩
  rw [show witt_fld (polynomial_rings_eq_of_matrix_lem_166 γ *ᵥ y) = c * Θ y from congrFun hc y, inv_mul_cancel_left₀ h0]
theorem linear_recurrence_eq_of_matrix_lem (D₁ : SchemesCurvesNs262 Ω χ J Θ) (D₁' : SchemesCurvesNs262 Ω χ' J' witt_fld) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) {κ : ℂ}
    (h : ∀ y, ComplexAnalyticNs62 y → Θ y = κ * witt_fld (polynomial_rings_eq_of_matrix_lem_166 γ *ᵥ y)) (m : ι → ℤ) : χ' (γ *ᵥ m) = χ m := by
  have ha : (polynomial_rings_eq_of_matrix_lem_166 γ)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * polynomial_rings_eq_of_matrix_lem_166 γ = polynomial_rings_eq_of_matrix_lem_166 Ω := by rw [← matrix_eq_lem_1354, ← map_mul, ← map_mul, hγ]
  have h' := D₁.artin_galois_prop_lem_1672.1.sum_eq_of_matrix_lem_2 ((complex_analytic_eq_lem_110 κ).mul (by simpa using D₁'.artin_galois_prop_lem_1672.1.comp (polynomial_rings_eq_of_matrix_lem_166 γ).mulVecLin 0)) h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 D₁.ne
  have := h' (y + submoduleDef_248 m)
  rw [mulVec_add, matrix_eq_lem_1022, D₁.complex_analytic_mem_lem_106, D₁'.complex_analytic_mem_lem_106, ← matrix_eq_lem_1022, matrix_exists_lem_178, ha, mul_left_comm, ← h'] at this
  exact (mul_right_cancel₀ (torus_fourier_ne_zero_lem_4 _) (mul_right_cancel₀ hy this)).symm
theorem linear_recurrence_eq_of_matrix_lem_8 {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) (h : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, Θ y = κ * witt_fld (polynomial_rings_eq_of_matrix_lem_166 γ *ᵥ y)) :
    MatrixLinearNs1674 Ω (RingEquiv.refl ℂ) Θ witt_fld fun _ => γ := by
  obtain ⟨κ, hκ, h⟩ := h
  exact ⟨fun _ _ _ _ => matrix_zmod_iff_lem_18.2 rfl, fun N _ => ⟨1, by simp, matrix_zmod_iff_lem_18.2 (by rw [hγ, one_smul])⟩, κ, hκ,
    fun _ _ _ _ y _ => h y⟩

end MatrixLinearNs2372.CoreArithmeticNs4000
