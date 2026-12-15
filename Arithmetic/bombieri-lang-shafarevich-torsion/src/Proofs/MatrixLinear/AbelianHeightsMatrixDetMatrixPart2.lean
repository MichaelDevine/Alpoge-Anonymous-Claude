module
public import Proofs.CoreArithmetic.CoreArithmeticNs3174CoreArithmeticEq

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex CoreArithmeticNs3174

variable {g : ℕ}

private def IsMatrixDetMatrixExistsPred (g M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  ∃ (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ζ : CoreArithmeticNs3768 g M → ℂ),
    (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
    (∀ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T →
      IsMvpolyPolyAbsLtPred M (T.map σ.toEmbedding)) ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∃ h : ℂ, h ^ 2 = (matrixMatrixDef_46 γ τ).det ∧
        ∀ c, matrixDef_668 M (matrixMatrixDef_50 γ τ) c = h * ζ c * matrixDef_668 M τ (σ c)

private lemma matrix_linear_prop_of_matrix_lem_280 (hsym : IsMatrixEqPred50) {M : ℕ} (hM : 0 < M)
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (p q : CoreArithmeticNs3768 g M → Fin g → ℤ)
    (ξ : CoreArithmeticNs3768 g M → ℂ) (hξ : ∀ c, ξ c ^ (8 * M ^ 2) = 1)
    (hinj : ∀ c c', (∀ j, (M : ℤ) ∣ p c j - p c' j) → (∀ j, (M : ℤ) ∣ q c j - q c' j) → c = c')
    (h_step_hyp_48920 : ∀ c, IsPolynomialRingsDvdPred2 M c → ∀ j, (M : ℤ) ∣ 4 * p c j ∧ (M : ℤ) ∣ 4 * q c j)
    (h_step_hyp_13042 : ∀ c c', IsPolynomialRingsDvdPred2 M c → IsPolynomialRingsDvdPred2 M c' →
      (∀ j, (2 : ℤ) ∣ 4 * p c j / M - 4 * p c' j / M) →
      (∀ j, (2 : ℤ) ∣ 4 * q c j / M - 4 * q c' j / M) → polynomialRingsDef_768 M c = polynomialRingsDef_768 M c')
    (hf : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ h : ℂ,
      h ^ 2 = (matrixMatrixDef_46 γ τ).det ∧ ∀ c, matrixDef_668 M (matrixMatrixDef_50 γ τ) c =
        h * ξ c * matrixSumMatrixDef_32 τ (fun j => (p c j : ℝ) / M) (fun j => (q c j : ℝ) / M)) :
    IsMatrixDetMatrixExistsPred g M γ := by
  let f : CoreArithmeticNs3768 g M → CoreArithmeticNs3768 g M :=
    fun c => (coreArithmeticDef_1358 M hM (p c), coreArithmeticDef_1358 M hM (q c))
  have finj : Function.Injective f := by
    intro c c' hcc
    simp only [f, Prod.mk.injEq] at hcc
    apply hinj
    · intro j
      have e := congrArg (fun v => ((v j : ℕ) : ℤ)) hcc.1
      simp only [core_arithmetic_eq_lem_10936] at e
      exact Int.ModEq.dvd e.symm
    · intro j
      have e := congrArg (fun v => ((v j : ℕ) : ℤ)) hcc.2
      simp only [core_arithmetic_eq_lem_10936] at e
      exact Int.ModEq.dvd e.symm
  have hq : ∀ c, IsPolynomialRingsDvdPred2 M c → IsPolynomialRingsDvdPred2 M (f c) := by
    intro c hc j
    obtain ⟨h1, h2⟩ := h_step_hyp_48920 c hc j
    have e1 := (core_arithmetic_dvd_lem_96 hM h1).1
    have e2 := (core_arithmetic_dvd_lem_96 hM h2).1
    rw [← core_arithmetic_eq_lem_10936 hM (p c) j] at e1
    rw [← core_arithmetic_eq_lem_10936 hM (q c) j] at e2
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
  have polynomial_rings_eq_lem_148 : ∀ c c', IsPolynomialRingsDvdPred2 M c → IsPolynomialRingsDvdPred2 M c' →
      polynomialRingsDef_768 M (f c) = polynomialRingsDef_768 M (f c') → polynomialRingsDef_768 M c = polynomialRingsDef_768 M c' := by
    intro c c' hc hc' h
    obtain ⟨h1, h2⟩ := (core_arithmetic_iff_lem_750 _ _).mp h
    apply h_step_hyp_13042 c c' hc hc'
    · intro j
      have h := h1 j
      have e1 := (core_arithmetic_dvd_lem_96 hM (h_step_hyp_48920 c hc j).1).2
      have e2 := (core_arithmetic_dvd_lem_96 hM (h_step_hyp_48920 c' hc' j).1).2
      simp only [f, core_arithmetic_eq_lem_10936] at h
      generalize 4 * (p c j % (M : ℤ)) / (M : ℤ) = A at h e1
      generalize 4 * (p c' j % (M : ℤ)) / (M : ℤ) = A' at h e2
      generalize 4 * p c j / (M : ℤ) = B at e1 ⊢
      generalize 4 * p c' j / (M : ℤ) = B' at e2 ⊢
      omega
    · intro j
      have h := h2 j
      have e1 := (core_arithmetic_dvd_lem_96 hM (h_step_hyp_48920 c hc j).2).2
      have e2 := (core_arithmetic_dvd_lem_96 hM (h_step_hyp_48920 c' hc' j).2).2
      simp only [f, core_arithmetic_eq_lem_10936] at h
      generalize 4 * (q c j % (M : ℤ)) / (M : ℤ) = A at h e1
      generalize 4 * (q c' j % (M : ℤ)) / (M : ℤ) = A' at h e2
      generalize 4 * q c j / (M : ℤ) = B at e1 ⊢
      generalize 4 * q c' j / (M : ℤ) = B' at e2 ⊢
      omega
  refine ⟨Equiv.ofBijective f ⟨finj, Finite.injective_iff_surjective.mp finj⟩,
    fun c => ξ c * exp (2 * Real.pi * I * (((fun j => ((p c j % M : ℤ) : ℝ) / M) ⬝ᵥ
      fun j => ((q c j / M : ℤ) : ℝ) : ℝ) : ℂ)), fun c => ?_, fun T hT => ?_, fun τ hτ => ?_⟩
  · rw [mul_pow, hξ, one_mul]
    exact core_arithmetic_eq_lem_14392 M (fun j => p c j % M) (fun j => q c j / M)
  · have e : T.map (Equiv.ofBijective f ⟨finj, Finite.injective_iff_surjective.mp finj⟩).toEmbedding
        = T.image f := by
      rw [Finset.map_eq_image]
      rfl
    rw [e]
    exact core_arithmetic_prop_of_inj_lem_32 f finj hq polynomial_rings_eq_lem_148 T hT
  · obtain ⟨h, hh, hc⟩ := hf τ hτ
    refine ⟨h, hh, fun c => ?_⟩
    rw [hc, core_arithmetic_eq_of_matrix_lem_516 hsym hM]
    simp only [mul_assoc]
    rfl

private lemma matrix_eq_lem_1110 (M : ℕ) : IsMatrixDetMatrixExistsPred g M 1 := by
  have h_step_hyp_13094 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j
    simp [toBlocks₁₁, one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j
    simp [toBlocks₁₂, one_apply]
  refine ⟨Equiv.refl _, fun _ => 1, fun _ => one_pow _, fun T hT => by simpa using hT,
    fun τ _ => ⟨1, ?_, fun c => ?_⟩⟩
  · simp [core_arithmetic_eq_of_matrix_lem_424]
  · simp [matrixMatrixDef_50, matrixMatrixDef_42, core_arithmetic_eq_of_matrix_lem_424, h_step_hyp_13094, h12]

private lemma matrix_linear_prop_of_matrix_lem_18 (hact : IsMatrixDetMemPred8) {M : ℕ}
    {γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ)
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h' : IsMatrixDetMatrixExistsPred g M γ')
    (h : IsMatrixDetMatrixExistsPred g M γ) : IsMatrixDetMatrixExistsPred g M (γ' * γ) := by
  obtain ⟨σ', ζ', hζ', ht', hf'⟩ := h'
  obtain ⟨σ, ζ, hζ, ht, hf⟩ := h
  refine ⟨σ'.trans σ, fun c => ζ' c * ζ (σ' c), fun c => by rw [mul_pow, hζ', hζ, one_mul],
    fun T hT => ?_, fun τ hτ => ?_⟩
  · rw [Equiv.trans_toEmbedding, ← Finset.map_map]
    exact ht _ (ht' T hT)
  obtain ⟨hu, hs, hcomp⟩ := hact g γ hγ τ hτ
  obtain ⟨k, hk, h_cont_hyp_248⟩ := hf τ hτ
  obtain ⟨k', hk', h_eq_hyp_6302⟩ := hf' _ hs
  refine ⟨k' * k, ?_, fun c => ?_⟩
  · rw [matrix_linear_eq_of_matrix_lem_1024 _ _ _ hu, det_mul, mul_pow, hk', hk]
  · rw [hcomp γ' hγ', h_eq_hyp_6302, h_cont_hyp_248, Equiv.trans_apply]
    ring

private lemma matrix_linear_prop_of_matrix_lem_22 (hact : IsMatrixDetMemPred8) {M : ℕ} (hM : 0 < M)
    {γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hδ : δ ∈ symplecticGroup (Fin g) ℤ) (h_step_hyp_61664 : γ * δ = 1) (h : IsMatrixDetMatrixExistsPred g M γ) :
    IsMatrixDetMatrixExistsPred g M δ := by
  obtain ⟨σ, ζ, hζ, ht, hf⟩ := h
  have prop_fld_972 : ∀ c, ζ c ≠ 0 := by
    intro c h0
    have := hζ c
    rw [h0, zero_pow (by positivity)] at this
    exact zero_ne_one this
  refine ⟨σ.symm, fun d => (ζ (σ.symm d))⁻¹, fun d => by rw [inv_pow, hζ, inv_one],
    core_arithmetic_prop_lem_1888 σ ht, fun τ hτ => ?_⟩
  obtain ⟨h_mem_hyp_4244, hsδ, h_step_hyp_55822⟩ := hact g δ hδ τ hτ
  obtain ⟨h_step_hyp_49796, -, -⟩ := hact g γ hγ _ hsδ
  have h_step_hyp_16948 : matrixMatrixDef_50 γ (matrixMatrixDef_50 δ τ) = τ := by
    rw [← h_step_hyp_55822 γ hγ, h_step_hyp_61664]
    have h_step_hyp_13094 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
      ext i j
      simp [toBlocks₁₁, one_apply]
    have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
      ext i j
      simp [toBlocks₁₂, one_apply]
    simp [matrixMatrixDef_50, matrixMatrixDef_42, core_arithmetic_eq_of_matrix_lem_424, h_step_hyp_13094, h12]
  obtain ⟨k, hk, h_cont_hyp_248⟩ := hf _ hsδ
  rw [h_step_hyp_16948] at h_cont_hyp_248
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hk
    exact h_step_hyp_49796.ne_zero hk.symm
  have h_card_exists_hyp := matrix_linear_eq_of_matrix_lem_1024 γ δ τ h_mem_hyp_4244
  rw [h_step_hyp_61664, core_arithmetic_eq_of_matrix_lem_424] at h_card_exists_hyp
  have diff_det_eq_of_matrix_lem_6 := congrArg Matrix.det h_card_exists_hyp
  rw [det_one, det_mul, ← hk] at diff_det_eq_of_matrix_lem_6
  refine ⟨k⁻¹, ?_, fun d => ?_⟩
  · rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right diff_det_eq_of_matrix_lem_6.symm
  · have e := h_cont_hyp_248 (σ.symm d)
    rw [Equiv.apply_symm_apply] at e
    rw [e]
    field_simp [prop_fld_972 (σ.symm d), core_arithmetic_exists_lem_758]

private lemma matrix_linear_prop_lem_1340 (hinv : IsMatrixDetExistsPred56) (hsym : IsMatrixEqPred50)
    {M : ℕ} (hM : 0 < M) : IsMatrixDetMatrixExistsPred g M (J (Fin g) ℤ) := by
  have e1 : exp (Real.pi / 4 * I) ^ 2 = I := by
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  set κ : ℂ := exp (Real.pi / 4 * I) ^ g with hκ
  have h_le_hyp_5262 : κ ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have h_step_hyp_44066 : κ ^ 2 = I ^ g := by rw [hκ, ← pow_mul, mul_comm g 2, pow_mul, e1]
  have h_step_hyp_33190 : κ ^ 8 = 1 := by
    rw [show 8 = 2 * 4 from rfl, pow_mul, h_step_hyp_44066, ← pow_mul, mul_comm g 4, pow_mul,
      Complex.I_pow_four, one_pow]
  have hden : ∀ τ, matrixMatrixDef_46 (J (Fin g) ℤ) τ = τ := by
    intro τ
    simp [matrixMatrixDef_46, J]
  have hact : ∀ τ, matrixMatrixDef_50 (J (Fin g) ℤ) τ = -τ⁻¹ := by
    intro τ
    have hm : ((-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ)) = -1 := by
      ext i j
      by_cases h : i = j <;> simp [one_apply, h]
    rw [matrixMatrixDef_50, hden]
    simp [matrixMatrixDef_42, J, hm]
  have hdvd : ∀ c : CoreArithmeticNs3768 g M, IsPolynomialRingsDvdPred2 M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  apply matrix_linear_prop_of_matrix_lem_280 hsym hM _ (fun c j => ((c.2 j : ℕ) : ℤ))
    (fun c j => -((c.1 j : ℕ) : ℤ)) (fun c => κ⁻¹ * exp (2 * Real.pi * I *
      (((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ fun j => (((c.2 j : ℕ) : ℤ) : ℝ) / M : ℝ) : ℂ)))
  · intro c
    rw [mul_pow, core_arithmetic_eq_lem_22016 hM, inv_pow, show 8 * M ^ 2 = 8 * M ^ 2 from rfl, pow_mul,
      h_step_hyp_33190, one_pow, inv_one, one_mul]
  · intro c c' h1 h2
    refine Prod.ext (funext fun j => ?_) (funext fun j => core_arithmetic_eq_lem_11160 (h1 j))
    have := h2 j
    rw [neg_sub_neg] at this
    exact (core_arithmetic_eq_lem_11160 this).symm
  · intro c hc j
    refine ⟨(hdvd c hc j).2, ?_⟩
    rw [mul_neg]
    exact (dvd_neg).mpr (hdvd c hc j).1
  · intro c c' hc hc' h1 h2
    rw [core_arithmetic_iff_lem_750]
    refine ⟨fun j => ?_, h1⟩
    have := h2 j
    simp only [mul_neg] at this
    rw [Int.neg_ediv_of_dvd (hdvd c hc j).1, Int.neg_ediv_of_dvd (hdvd c' hc' j).1,
      neg_sub_neg] at this
    exact dvd_sub_comm.mp this
  · intro τ hτ
    obtain ⟨h, hh, hθ⟩ := hinv g τ hτ
    refine ⟨h * κ, ?_, fun c => ?_⟩
    · rw [hden, mul_pow, hh, h_step_hyp_44066, det_neg, det_smul, Fintype.card_fin]
      calc (-1 : ℂ) ^ g * (I ^ g * τ.det) * I ^ g = ((-1) * I * I) ^ g * τ.det := by ring
        _ = τ.det := by
          rw [show (-1 : ℂ) * I * I = 1 by rw [mul_assoc, I_mul_I]; ring, one_pow, one_mul]
    · rw [hact, (hsym g).2.2, hθ]
      have hneg : -(fun j => ((c.1 j : ℕ) : ℝ) / M) =
          fun j => ((-((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M := by
        funext j
        simp [neg_div]
      rw [hneg, core_arithmetic_eq_lem_20936 c.1, core_arithmetic_eq_lem_20936 c.2, mul_assoc h κ, ← mul_assoc κ,
        mul_inv_cancel₀ h_le_hyp_5262, one_mul]

private lemma matrix_linear_prop_of_matrix_lem_92 (matrix_linear_mem_lem_1702 : IsMatrixEqPred30)
    (hsym : IsMatrixEqPred50) {M : ℕ} (hM2 : 2 ∣ M) (hM : 0 < M)
    (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) :
    IsMatrixDetMatrixExistsPred g M (fromBlocks 1 B 0 1) := by
  obtain ⟨m, hm⟩ := hM2
  have prop_fld_1538 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_mem_hyp_2948 : (M : ℤ) = 2 * m := by exact_mod_cast hm
  have h_abs_hyp_162 : (M : ℝ) = 2 * m := by exact_mod_cast hm
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hden : ∀ τ, matrixMatrixDef_46 (fromBlocks 1 B 0 1) τ = 1 := by
    intro τ
    simp [matrixMatrixDef_46]
  have hact : ∀ τ, matrixMatrixDef_50 (fromBlocks 1 B 0 1) τ = τ + B.map Int.cast := by
    intro τ
    simp [matrixMatrixDef_50, matrixMatrixDef_42, hden]
  have hdvd : ∀ c : CoreArithmeticNs3768 g M, IsPolynomialRingsDvdPred2 M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  have h_step_hyp_42998 : ∀ c : CoreArithmeticNs3768 g M, IsPolynomialRingsDvdPred2 M c → ∀ j,
      (M : ℤ) ∣ 4 * (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j := by
    intro c hc j
    rw [core_arithmetic_eq_of_matrix_lem_474]
    exact core_arithmetic_dvd_of_matrix_lem_4 B (fun k => (hdvd c hc k).1) j
  have h_abs_le_hyp_60 : ∀ j, (M : ℤ) ∣ 4 * (m * B j j) := fun j => ⟨2 * B j j, by rw [h_mem_hyp_2948]; ring⟩
  have hq4 : ∀ c : CoreArithmeticNs3768 g M, IsPolynomialRingsDvdPred2 M c → ∀ j,
      4 * (((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j) / M =
        4 * ((c.2 j : ℕ) : ℤ) / M + (B *ᵥ fun k => 4 * ((c.1 k : ℕ) : ℤ) / M) j + 2 * B j j := by
    intro c hc j
    rw [mul_add, mul_add, Int.add_ediv_of_dvd_right (h_abs_le_hyp_60 j),
      Int.add_ediv_of_dvd_right (h_step_hyp_42998 c hc j), core_arithmetic_eq_of_matrix_lem_474,
      core_arithmetic_eq_of_matrix_lem_418 B prop_fld_1538 (fun k => by exact (hdvd c hc k).1),
      show 4 * ((m : ℤ) * B j j) = M * (2 * B j j) by rw [h_mem_hyp_2948]; ring,
      Int.mul_ediv_cancel_left _ prop_fld_1538]
  apply matrix_linear_prop_of_matrix_lem_280 hsym hM _ (fun c j => ((c.1 j : ℕ) : ℤ))
    (fun c j => ((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j)
    (fun c => exp (-(Real.pi * I *
      (((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ
          fun i => ((B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) i : ℝ) / M : ℝ) +
        ((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))))
  · intro c
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    refine core_arithmetic_eq_lem_18280 (-(4 * ((fun j => ((c.1 j : ℕ) : ℤ)) ⬝ᵥ
      B *ᵥ fun j => ((c.1 j : ℕ) : ℤ)) + 4 * M * ((fun j => ((c.1 j : ℕ) : ℤ)) ⬝ᵥ
        fun j => B j j))) ?_
    rw [core_arithmetic_eq_lem_17740, core_arithmetic_eq_lem_15338]
    push_cast
    field_simp
    ring
  · intro c c' h1 h2
    have e1 : c.1 = c'.1 := funext fun j => core_arithmetic_eq_lem_11160 (h1 j)
    simp only [e1, add_sub_add_right_eq_sub] at h2
    exact Prod.ext e1 (funext fun j => core_arithmetic_eq_lem_11160 (h2 j))
  · intro c hc j
    refine ⟨(hdvd c hc j).1, ?_⟩
    rw [mul_add, mul_add]
    exact dvd_add (dvd_add (hdvd c hc j).2 (h_step_hyp_42998 c hc j)) (h_abs_le_hyp_60 j)
  · intro c c' hc hc' h1 h2
    rw [core_arithmetic_iff_lem_750]
    refine ⟨h1, fun j => ?_⟩
    have h2' := h2 j
    rw [hq4 c hc j, hq4 c' hc' j] at h2'
    have val_fld_2436 : (2 : ℤ) ∣ (B *ᵥ fun k => 4 * ((c.1 k : ℕ) : ℤ) / M) j -
        (B *ᵥ fun k => 4 * ((c'.1 k : ℕ) : ℤ) / M) j := by
      rw [← Pi.sub_apply, ← mulVec_sub]
      exact core_arithmetic_dvd_of_matrix_lem_4 B (fun k => h1 k) j
    have := dvd_sub h2' val_fld_2436
    convert this using 1
    ring
  · intro τ hτ
    refine ⟨1, by rw [hden, det_one, one_pow], fun c => ?_⟩
    rw [hact, (hsym g).2.2, matrix_linear_mem_lem_1702 g τ hτ B hB, core_arithmetic_eq_lem_20936 c.1, core_arithmetic_eq_lem_20936 c.2,
      core_arithmetic_eq_of_matrix_lem_478, one_mul]
    congr 2
    funext j
    simp only [Pi.add_apply]
    push_cast
    have hm0 : (m : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h_abs_hyp_162
      exact hMr h_abs_hyp_162
    rw [h_abs_hyp_162]
    field_simp

private lemma matrix_linear_prop_of_matrix_det_lem_54 (huni : IsMatrixDetEqPred4)
    (hsym : IsMatrixEqPred50) {M : ℕ} (hM : 0 < M) (U : Matrix (Fin g) (Fin g) ℤ)
    (hU : IsUnit U.det) : IsMatrixDetMatrixExistsPred g M (fromBlocks U 0 0 (U⁻¹)ᵀ) := by
  have prop_fld_1538 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hUinv : U⁻¹ * U = 1 := nonsing_inv_mul U hU
  have h_step_hyp_58498 : U * U⁻¹ = 1 := mul_nonsing_inv U hU
  have h_le_hyp_10942 : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← transpose_mul, h_step_hyp_58498, transpose_one]
  have hden : ∀ τ, matrixMatrixDef_46 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      ((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ) := by
    intro τ
    simp [matrixMatrixDef_46]
  have hV : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ))⁻¹ = (U.map Int.cast)ᵀ := by
    refine inv_eq_left_inv ?_
    rw [← transpose_map]
    refine (matrix_linear_eq_of_matrix_lem_536 (R := ℂ) _ _).symm.trans ?_
    rw [← transpose_mul, hUinv, transpose_one, Matrix.map_one] <;> simp
  have hact : ∀ τ, matrixMatrixDef_50 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      U.map Int.cast * τ * (U.map Int.cast)ᵀ := by
    intro τ
    rw [matrixMatrixDef_50, hden, hV]
    simp [matrixMatrixDef_42]
  have hR : (U.map (Int.cast : ℤ → ℝ))⁻¹ = (U⁻¹).map Int.cast := by
    refine inv_eq_left_inv ?_
    refine (matrix_linear_eq_of_matrix_lem_536 (R := ℝ) _ _).symm.trans ?_
    rw [hUinv, Matrix.map_one] <;> simp
  have diff_det_eq_of_matrix_lem_6 : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det = (((U⁻¹)ᵀ).det : ℂ) :=
    (RingHom.map_det (Int.castRingHom ℂ) ((U⁻¹)ᵀ)).symm
  have hu : IsUnit ((U⁻¹)ᵀ).det := by
    rw [det_transpose]
    exact isUnit_nonsing_inv_det U hU
  obtain ⟨k, core_arithmetic_eq_lem_1694, h_le_hyp_14932⟩ : ∃ k : ℂ, k ^ 2 = (((U⁻¹)ᵀ).det : ℂ) ∧ k ^ 4 = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h
    · exact ⟨1, by simp [h], by simp⟩
    · exact ⟨I, by simp [h], Complex.I_pow_four⟩
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rintro rfl
    norm_num at h_le_hyp_14932
  have hdvd : ∀ c : CoreArithmeticNs3768 g M, IsPolynomialRingsDvdPred2 M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  apply matrix_linear_prop_of_matrix_lem_280 hsym hM _ (fun c => Uᵀ *ᵥ fun j => ((c.1 j : ℕ) : ℤ))
    (fun c => U⁻¹ *ᵥ fun j => ((c.2 j : ℕ) : ℤ)) (fun _ => k⁻¹)
  · intro c
    rw [inv_pow, show 8 * M ^ 2 = 4 * (2 * M ^ 2) by ring, pow_mul, h_le_hyp_14932, one_pow, inv_one]
  · intro c c' h1 h2
    exact Prod.ext (funext fun j => core_arithmetic_eq_lem_11160 (core_arithmetic_dvd_of_matrix_lem_8 _ _ h_le_hyp_10942 h1 j))
      (funext fun j => core_arithmetic_eq_lem_11160 (core_arithmetic_dvd_of_matrix_lem_8 _ _ h_step_hyp_58498 h2 j))
  · intro c hc j
    constructor
    · rw [core_arithmetic_eq_of_matrix_lem_474]
      exact core_arithmetic_dvd_of_matrix_lem_4 _ (fun k => (hdvd c hc k).1) j
    · rw [core_arithmetic_eq_of_matrix_lem_474]
      exact core_arithmetic_dvd_of_matrix_lem_4 _ (fun k => (hdvd c hc k).2) j
  · intro c c' hc hc' h1 h2
    rw [core_arithmetic_iff_lem_750]
    constructor
    · refine core_arithmetic_dvd_of_matrix_lem_8 _ _ h_le_hyp_10942 (fun j => ?_)
      have := h1 j
      rwa [core_arithmetic_eq_of_matrix_lem_474, core_arithmetic_eq_of_matrix_lem_474, core_arithmetic_eq_of_matrix_lem_418 _ prop_fld_1538 (fun k => (hdvd c hc k).1),
        core_arithmetic_eq_of_matrix_lem_418 _ prop_fld_1538 (fun k => (hdvd c' hc' k).1)] at this
    · refine core_arithmetic_dvd_of_matrix_lem_8 _ _ h_step_hyp_58498 (fun j => ?_)
      have := h2 j
      rwa [core_arithmetic_eq_of_matrix_lem_474, core_arithmetic_eq_of_matrix_lem_474, core_arithmetic_eq_of_matrix_lem_418 _ prop_fld_1538 (fun k => (hdvd c hc k).2),
        core_arithmetic_eq_of_matrix_lem_418 _ prop_fld_1538 (fun k => (hdvd c' hc' k).2)] at this
  · intro τ hτ
    refine ⟨k, by rw [hden, diff_det_eq_of_matrix_lem_6, core_arithmetic_eq_lem_1694], fun c => ?_⟩
    rw [hact, (hsym g).2.2, huni g τ hτ U hU, hR, core_arithmetic_eq_lem_20936 c.1, core_arithmetic_eq_lem_20936 c.2,
      ← transpose_map, core_arithmetic_eq_of_matrix_lem_478, core_arithmetic_eq_of_matrix_lem_478, mul_inv_cancel₀ core_arithmetic_exists_lem_758, one_mul]

theorem matrix_det_abs_exists_lem_2 : IsWittSubspaceEqPred1038 := by
  intro hinv matrix_linear_mem_lem_1702 huni hsym hgen hact g M hM2 hM γ hγ
  suffices key : ∀ x : symplecticGroup (Fin g) ℤ, IsMatrixDetMatrixExistsPred g M x.1 from key ⟨γ, hγ⟩
  intro x
  have hx : x ∈ Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ} := by
    rw [hgen g]
    exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with h | ⟨B, hB, h⟩ | ⟨U, hU, h⟩
    · rw [h]
      exact matrix_linear_prop_lem_1340 hinv hsym hM
    · rw [h]
      exact matrix_linear_prop_of_matrix_lem_92 matrix_linear_mem_lem_1702 hsym hM2 hM B hB
    · rw [h]
      exact matrix_linear_prop_of_matrix_det_lem_54 huni hsym hM U hU
  | one => exact matrix_eq_lem_1110 M
  | mul y z _ _ hy hz => exact matrix_linear_prop_of_matrix_lem_18 hact y.2 z.2 hy hz
  | inv y _ hy =>
    exact matrix_linear_prop_of_matrix_lem_22 hact hM y.2 (y⁻¹).2 (congrArg Subtype.val (mul_inv_cancel y)) hy

end Arithmetic2.AbelianHeights
