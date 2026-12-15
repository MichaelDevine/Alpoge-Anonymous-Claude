module
public import Proofs.PolynomialRings.AbelianHeightsMatrixSumMatrixPart2

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g M : ℕ}

private def IsMatrixDetNormExistsPred2 (M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  ∃ (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ζ : CoreArithmeticNs3768 g M → ℂ),
    (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∃ h : ℂ, h ^ 2 = (matrixMatrixDef_46 γ τ).det ∧
        ∀ c, matrixDef_668 M (matrixMatrixDef_50 γ τ) c = h * ζ c * matrixDef_668 M τ (σ c)

private lemma matrix_linear_eq_of_matrix_lem_664 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₁ * γ₂).toBlocks₂₁ = γ₁.toBlocks₂₁ * γ₂.toBlocks₁₁ + γ₁.toBlocks₂₂ * γ₂.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma matrix_linear_eq_of_matrix_lem_1430 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₁ * γ₂).toBlocks₂₂ = γ₁.toBlocks₂₁ * γ₂.toBlocks₁₂ + γ₁.toBlocks₂₂ * γ₂.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma matrix_linear_eq_of_matrix_lem_536 {R : Type*} [Ring R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

private lemma core_arithmetic_eq_of_matrix_lem_76 {R : Type*} [Ring R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    (A + B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) + B.map (Int.cast : ℤ → R) :=
  Matrix.map_add _ (fun a b => Int.cast_add a b) A B

private lemma matrix_linear_eq_of_matrix_det_lem_2 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hD : IsUnit (matrixMatrixDef_46 γ₂ τ).det) :
    matrixMatrixDef_46 (γ₁ * γ₂) τ =
      matrixMatrixDef_46 γ₁ (matrixMatrixDef_50 γ₂ τ) * matrixMatrixDef_46 γ₂ τ := by
  have hinv : (matrixMatrixDef_46 γ₂ τ)⁻¹ * matrixMatrixDef_46 γ₂ τ = 1 :=
    Matrix.nonsing_inv_mul _ hD
  have key : ∀ C E N D : Matrix (Fin g) (Fin g) ℂ, D⁻¹ * D = 1 →
      (C * (N * D⁻¹) + E) * D = C * N + E * D := by
    intro C E N D h
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]
  rw [show matrixMatrixDef_46 γ₁ (matrixMatrixDef_50 γ₂ τ) * matrixMatrixDef_46 γ₂ τ =
    (γ₁.toBlocks₂₁.map (Int.cast : ℤ → ℂ) *
      (matrixMatrixDef_42 γ₂ τ * (matrixMatrixDef_46 γ₂ τ)⁻¹) +
        γ₁.toBlocks₂₂.map (Int.cast : ℤ → ℂ)) * matrixMatrixDef_46 γ₂ τ from rfl,
    key _ _ _ _ hinv]
  simp only [matrixMatrixDef_46, matrixMatrixDef_42, matrix_linear_eq_of_matrix_lem_664, matrix_linear_eq_of_matrix_lem_1430,
    core_arithmetic_eq_of_matrix_lem_76, matrix_linear_eq_of_matrix_lem_536, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

private lemma matrix_eq_lem_1998 (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_46 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = 1 := by
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j; simp [toBlocks₂₁]
  have h_step_hyp_13280 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j; simp [toBlocks₂₂, Matrix.one_apply]
  simp [matrixMatrixDef_46, h21, h_step_hyp_13280]

private lemma matrix_eq_lem_2132 (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_50 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have h_step_hyp_13094 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j; simp [toBlocks₁₁, Matrix.one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j; simp [toBlocks₁₂]
  simp [matrixMatrixDef_50, matrix_eq_lem_1998, matrixMatrixDef_42, h_step_hyp_13094, h12]

private lemma exp_norm_exists_lem_2 {z : ℂ} (hz : z.re = 0) : ‖exp z‖ = 1 := by
  rw [Complex.norm_exp, hz, Real.exp_zero]

private lemma norm_eq_lem_412 (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ w : ℂ, w ^ 2 = z ∧ ‖w‖ = 1 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  refine ⟨w, hw, ?_⟩
  have h2 : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, hw, hz]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).mp h2

private def matrixLinearDef_530 (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) : Fin g → Fin M :=
  fun j => ⟨(u j % M).toNat, by
    have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (u j) (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

private lemma matrix_linear_eq_lem_7944 (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    ((matrixLinearDef_530 M hM u j : ℕ) : ℤ) = u j - M * (u j / M) := by
  have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
  simp only [matrixLinearDef_530]
  rw [Int.toNat_of_nonneg h1, Int.emod_def]

private lemma matrix_linear_eq_lem_9258 (hM : 0 < M) (u : Fin g → ℤ) :
    (fun j => (u j : ℝ) / M) =
      (fun j => ((matrixLinearDef_530 M hM u j : ℕ) : ℝ) / M) + fun j => ((u j / M : ℤ) : ℝ) := by
  funext j
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h := congrArg (fun x : ℤ => (x : ℝ)) (matrix_linear_eq_lem_7944 hM u j)
  simp only [Int.cast_natCast, Int.cast_sub, Int.cast_mul] at h
  simp only [Pi.add_apply, h]
  field_simp
  ring

private lemma matrix_linear_dvd_lem_44 (hM : 0 < M) {u u' : Fin g → ℤ}
    (h : matrixLinearDef_530 M hM u = matrixLinearDef_530 M hM u') (j : Fin g) : (M : ℤ) ∣ u j - u' j := by
  have h1 := congrArg (fun w => ((w j : ℕ) : ℤ)) h
  simp only [matrix_linear_eq_lem_7944] at h1
  exact ⟨u j / M - u' j / M, by rw [mul_sub]; linarith⟩

private lemma matrix_linear_eq_lem_13466 {a a' : Fin g → Fin M}
    (h : ∀ j, (M : ℤ) ∣ ((a j : ℕ) : ℤ) - ((a' j : ℕ) : ℤ)) : a = a' := by
  funext j
  apply Fin.ext
  have absDef_164 := Int.modEq_iff_dvd.mpr (h j)
  unfold Int.ModEq at absDef_164
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a' j).isLt),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a j).isLt)] at absDef_164
  exact_mod_cast absDef_164.symm

private lemma matrix_norm_exists_lem_4 (x : ℝ) : ‖exp (2 * Real.pi * I * (x : ℂ))‖ = 1 :=
  exp_norm_exists_lem_2 (by simp)

private lemma matrix_eq_of_norm_lem_2 (hS : IsMatrixEqPred50) (hM : 0 < M) (u v : Fin g → ℤ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      matrixSumMatrixDef_32 τ (fun j => (u j : ℝ) / M) (fun j => (v j : ℝ) / M) =
        ζ * matrixDef_668 M τ (matrixLinearDef_530 M hM u, matrixLinearDef_530 M hM v) := by
  obtain ⟨hshift, -, hconst⟩ := hS g
  refine ⟨exp (2 * Real.pi * I * ((fun j => ((matrixLinearDef_530 M hM u j : ℕ) : ℝ) / M) ⬝ᵥ
    fun j => ((v j / M : ℤ) : ℝ) : ℝ)), matrix_norm_exists_lem_4 _, fun τ => ?_⟩
  have h1 := (hshift τ (fun j => ((matrixLinearDef_530 M hM u j : ℕ) : ℝ) / M)
    (fun j => (v j : ℝ) / M) (fun j => u j / M)).1
  have h2 := (hshift τ (fun j => ((matrixLinearDef_530 M hM u j : ℕ) : ℝ) / M)
    (fun j => ((matrixLinearDef_530 M hM v j : ℕ) : ℝ) / M) (fun j => v j / M)).2
  rw [hconst, matrix_linear_eq_lem_9258 hM u, h1, matrix_linear_eq_lem_9258 hM v, h2]

private lemma matrix_linear_prop_of_matrix_det_lem_86 (hS : IsMatrixEqPred50) (hM : 0 < M)
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (u v : CoreArithmeticNs3768 g M → Fin g → ℤ)
    (hinj : ∀ c c', (∀ j, (M : ℤ) ∣ u c j - u c' j) → (∀ j, (M : ℤ) ∣ v c j - v c' j) → c = c')
    (h_step_hyp_11688 : CoreArithmeticNs3768 g M → ℂ) (h_norm_hyp_150 : ∀ c, ‖h_step_hyp_11688 c‖ = 1)
    (hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∃ h : ℂ, h ^ 2 = (matrixMatrixDef_46 γ τ).det ∧ ∀ c,
        matrixDef_668 M (matrixMatrixDef_50 γ τ) c =
          h * h_step_hyp_11688 c * matrixSumMatrixDef_32 τ (fun j => (u c j : ℝ) / M) (fun j => (v c j : ℝ) / M)) :
    IsMatrixDetNormExistsPred2 M γ := by
  choose ζ₁ hζ₁ h_step_hyp_26672 using fun c => matrix_eq_of_norm_lem_2 hS hM (u c) (v c)
  have h_inj_hyp_128 : Function.Injective
      fun c => (matrixLinearDef_530 M hM (u c), matrixLinearDef_530 M hM (v c)) := by
    intro c c' hcc
    simp only [Prod.mk.injEq] at hcc
    exact hinj c c' (matrix_linear_dvd_lem_44 hM hcc.1) (matrix_linear_dvd_lem_44 hM hcc.2)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h_inj_hyp_128), fun c => h_step_hyp_11688 c * ζ₁ c,
    fun c => by rw [norm_mul, h_norm_hyp_150, hζ₁, one_mul], fun τ hτ => ?_⟩
  obtain ⟨h, hh, hc⟩ := hθ τ hτ
  refine ⟨h, hh, fun c => ?_⟩
  rw [hc, h_step_hyp_26672, Equiv.ofBijective_apply]
  ring

private lemma matrix_linear_prop_of_matrix_lem_198 (h_step_hyp_19088 : IsMatrixDetMemPred8)
    {γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (h₁ : γ₁ ∈ symplecticGroup (Fin g) ℤ)
    (h₂ : γ₂ ∈ symplecticGroup (Fin g) ℤ) (P₁ : IsMatrixDetNormExistsPred2 M γ₁)
    (P₂ : IsMatrixDetNormExistsPred2 M γ₂) : IsMatrixDetNormExistsPred2 M (γ₁ * γ₂) := by
  obtain ⟨σ₁, ζ₁, hζ₁, hθ₁⟩ := P₁
  obtain ⟨σ₂, ζ₂, hζ₂, h_step_hyp_42058⟩ := P₂
  refine ⟨σ₁.trans σ₂, fun c => ζ₁ c * ζ₂ (σ₁ c),
    fun c => by rw [norm_mul, hζ₁, hζ₂, one_mul], fun τ hτ => ?_⟩
  obtain ⟨h_le_hyp_440, hS₂, hcomp⟩ := h_step_hyp_19088 g γ₂ h₂ τ hτ
  obtain ⟨k₁, hk₁, hc₁⟩ := hθ₁ _ hS₂
  obtain ⟨k₂, hk₂, hc₂⟩ := h_step_hyp_42058 τ hτ
  refine ⟨k₁ * k₂, ?_, fun c => ?_⟩
  · rw [mul_pow, hk₁, hk₂, ← Matrix.det_mul, matrix_linear_eq_of_matrix_det_lem_2 _ _ _ h_le_hyp_440]
  · rw [hcomp γ₁ h₁, hc₁, hc₂, Equiv.trans_apply]
    ring

private lemma matrix_linear_prop_of_matrix_lem_202 (h_step_hyp_19088 : IsMatrixDetMemPred8)
    {γ γ' : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ) (hmul : γ * γ' = 1) (P : IsMatrixDetNormExistsPred2 M γ) :
    IsMatrixDetNormExistsPred2 M γ' := by
  obtain ⟨σ, ζ, hζ, hθ⟩ := P
  refine ⟨σ.symm, fun c => (ζ (σ.symm c))⁻¹, fun c => by rw [norm_inv, hζ, inv_one],
    fun τ hτ => ?_⟩
  obtain ⟨hD', hS', hcomp⟩ := h_step_hyp_19088 g γ' hγ' τ hτ
  obtain ⟨k, hk, hc⟩ := hθ _ hS'
  have h_step_hyp_16948 : matrixMatrixDef_50 γ (matrixMatrixDef_50 γ' τ) = τ := by
    rw [← hcomp γ hγ, hmul, matrix_eq_lem_2132]
  have hden := congrArg Matrix.det (matrix_linear_eq_of_matrix_det_lem_2 γ γ' τ hD')
  rw [hmul, matrix_eq_lem_1998, Matrix.det_one, Matrix.det_mul, ← hk] at hden
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rintro rfl
    simp at hden
  refine ⟨k⁻¹, ?_, fun c => ?_⟩
  · rw [inv_pow]
    exact (eq_inv_of_mul_eq_one_right hden.symm).symm
  · have hz : ζ (σ.symm c) ≠ 0 := by
      intro h0
      have := hζ (σ.symm c)
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have := hc (σ.symm c)
    rw [h_step_hyp_16948, Equiv.apply_symm_apply] at this
    rw [this]
    field_simp

private lemma matrix_prop_lem_78 :
    IsMatrixDetNormExistsPred2 M (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
  ⟨Equiv.refl _, fun _ => 1, fun _ => norm_one, fun τ _ => ⟨1, by
    rw [matrix_eq_lem_1998, Matrix.det_one, one_pow], fun c => by
    rw [matrix_eq_lem_2132, Equiv.refl_apply, one_mul, one_mul]⟩⟩

private lemma matrix_linear_eq_of_matrix_lem_654 (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_50 (J (Fin g) ℤ) τ = -τ⁻¹ := by
  have h : (-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = -1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  simp [matrixMatrixDef_50, matrixMatrixDef_42, matrixMatrixDef_46, Matrix.J, h]

private lemma matrix_linear_eq_of_matrix_lem_1166 (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_46 (J (Fin g) ℤ) τ = τ := by
  simp [matrixMatrixDef_46, Matrix.J]

private lemma matrix_linear_prop_lem_2262 (hInv : IsMatrixDetExistsPred56) (hS : IsMatrixEqPred50)
    (hM : 0 < M) : IsMatrixDetNormExistsPred2 M (J (Fin g) ℤ) := by
  obtain ⟨w, hw, hw1⟩ := norm_eq_lem_412 (I ^ g) (by simp)
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw1
  refine matrix_linear_prop_of_matrix_det_lem_86 hS hM _ (fun c j => ((c.2 j : ℕ) : ℤ))
    (fun c j => -((c.1 j : ℕ) : ℤ)) (fun c c' h1 h2 => ?_)
    (fun c => w⁻¹ * exp (2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℝ) / M) ⬝ᵥ
      (fun j => ((c.2 j : ℕ) : ℝ) / M) : ℝ))) (fun c => ?_) (fun τ hτ => ?_)
  · refine Prod.ext (matrix_linear_eq_lem_13466 fun j => ?_) (matrix_linear_eq_lem_13466 h1)
    have := (h2 j).neg_right
    convert this using 1
    ring
  · rw [norm_mul, norm_inv, hw1, matrix_norm_exists_lem_4, inv_one, one_mul]
  · obtain ⟨h, hh, hθ⟩ := hInv g τ hτ
    refine ⟨h * w, ?_, fun c => ?_⟩
    · rw [matrix_linear_eq_of_matrix_lem_1166, mul_pow, hh, hw, ← neg_smul, Matrix.det_smul, Fintype.card_fin,
        mul_comm, ← mul_assoc, ← mul_pow]
      simp
    · rw [matrix_linear_eq_of_matrix_lem_654, (hS g).2.2, hθ]
      have e1 : (fun j => (((c.2 j : ℕ) : ℤ) : ℝ) / M) = fun j => ((c.2 j : ℕ) : ℝ) / M := by
        funext j
        simp
      have e2 : (fun j => ((-((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M) =
          -fun j => ((c.1 j : ℕ) : ℝ) / M := by
        funext j
        simp [neg_div]
      rw [e1, e2]
      field_simp

private lemma matrix_linear_eq_of_matrix_lem_1314 (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_50 (fromBlocks 1 B 0 1) τ = τ + B.map (Int.cast : ℤ → ℂ) := by
  simp [matrixMatrixDef_50, matrixMatrixDef_42, matrixMatrixDef_46]

private lemma matrix_linear_eq_of_matrix_lem_110 (B : Matrix (Fin g) (Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : matrixMatrixDef_46 (fromBlocks 1 B 0 1) τ = 1 := by
  simp [matrixMatrixDef_46]

private lemma core_arithmetic_eq_of_matrix_lem_478 (L : Matrix (Fin g) (Fin g) ℤ) (w : Fin g → ℤ) :
    L.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (w j : ℝ) / M) = fun j => ((L *ᵥ w) j : ℝ) / M := by
  funext j
  simp only [mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div,
    mul_div_assoc]

private lemma matrix_linear_prop_of_matrix_lem_46 (h_le_hyp_5486 : IsMatrixEqPred30) (hS : IsMatrixEqPred50)
    (hM2 : 2 ∣ M) (hM : 0 < M) (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) :
    IsMatrixDetNormExistsPred2 M (fromBlocks 1 B 0 1) := by
  obtain ⟨m, rfl⟩ := hM2
  have hm : (m : ℝ) ≠ 0 := by
    have : 0 < m := by omega
    positivity
  refine matrix_linear_prop_of_matrix_det_lem_86 hS hM _ (fun c j => ((c.1 j : ℕ) : ℤ))
    (fun c j => ((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j)
    (fun c c' h1 h2 => ?_) (fun c => exp (-(Real.pi * I *
      (((fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) ⬝ᵥ B.map (Int.cast : ℤ → ℝ) *ᵥ
        (fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) : ℝ) +
      ((fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))))
    (fun c => exp_norm_exists_lem_2 (by simp))
    (fun τ hτ => ⟨1, by rw [matrix_linear_eq_of_matrix_lem_110, Matrix.det_one, one_pow], fun c => ?_⟩)
  · obtain ⟨a, b⟩ := c
    obtain ⟨a', b'⟩ := c'
    have ha : a = a' := matrix_linear_eq_lem_13466 h1
    subst ha
    refine Prod.ext rfl (matrix_linear_eq_lem_13466 fun j => ?_)
    convert h2 j using 1
    ring
  · have e1 : (fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / ((2 * m : ℕ) : ℝ)) =
        fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) := by
      funext j
      simp
    have e2 : (fun j => ((((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j +
        m * B j j : ℤ) : ℝ) / ((2 * m : ℕ) : ℝ)) =
        (fun j => ((c.2 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) + B.map (Int.cast : ℤ → ℝ) *ᵥ
          (fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) + fun j => (B j j : ℝ) / 2 := by
      funext j
      simp only [Pi.add_apply, mulVec, dotProduct, Matrix.map_apply, Int.cast_add, Int.cast_sum,
        Int.cast_mul, Int.cast_natCast, add_div, Finset.sum_div, mul_div_assoc]
      push_cast
      field_simp
    rw [matrix_linear_eq_of_matrix_lem_1314, (hS g).2.2, h_le_hyp_5486 g τ hτ B hB, one_mul, e1, e2]

private lemma core_arithmetic_dvd_of_matrix_lem_8 (L K : Matrix (Fin g) (Fin g) ℤ) (hKL : K * L = 1)
    (x y : Fin g → ℤ) (h : ∀ j, (M : ℤ) ∣ (L *ᵥ x) j - (L *ᵥ y) j) (j : Fin g) :
    (M : ℤ) ∣ x j - y j := by
  have e : x - y = K *ᵥ (L *ᵥ x - L *ᵥ y) := by
    rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec, hKL, Matrix.one_mulVec]
  have e' : x j - y j = (K *ᵥ (L *ᵥ x - L *ᵥ y)) j := by rw [← e]; rfl
  rw [e']
  simp only [mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (by simpa [mulVec, dotProduct] using h k) _

private lemma matrix_linear_prop_of_matrix_det_lem_34 (h_step_hyp_37278 : IsMatrixDetEqPred4) (hS : IsMatrixEqPred50)
    (hM : 0 < M) (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    IsMatrixDetNormExistsPred2 M (fromBlocks U 0 0 (U⁻¹)ᵀ) := by
  have hUV : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  have hdet' : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det = ((U⁻¹).det : ℂ) := by
    rw [← Matrix.det_transpose (U⁻¹)]
    exact ((Int.castRingHom ℂ).map_det _).symm
  have diff_det_eq_of_matrix_lem_6 : ‖(((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det‖ = 1 := by
    rw [hdet']
    rcases Int.isUnit_iff.mp (Matrix.isUnit_nonsing_inv_det U hU) with h | h <;> simp [h]
  obtain ⟨w, hw, hw1⟩ := norm_eq_lem_412 _ diff_det_eq_of_matrix_lem_6
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw1
  have hden : ∀ τ : Matrix (Fin g) (Fin g) ℂ, matrixMatrixDef_46 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      ((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ) := by
    intro τ
    simp [matrixMatrixDef_46]
  have h_step_hyp_40080 : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ))⁻¹ = (U.map (Int.cast : ℤ → ℂ))ᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [← Matrix.transpose_map, ← matrix_linear_eq_of_matrix_lem_536, ← Matrix.transpose_mul, hVU,
      Matrix.transpose_one, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have hact : ∀ τ : Matrix (Fin g) (Fin g) ℂ, matrixMatrixDef_50 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      U.map (Int.cast : ℤ → ℂ) * τ * (U.map (Int.cast : ℤ → ℂ))ᵀ := by
    intro τ
    rw [matrixMatrixDef_50, hden, h_step_hyp_40080]
    simp [matrixMatrixDef_42]
  have h_eq_hyp_6026 : (U.map (Int.cast : ℤ → ℝ))⁻¹ = (U⁻¹).map (Int.cast : ℤ → ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [← matrix_linear_eq_of_matrix_lem_536, hUV, Matrix.map_one _ Int.cast_zero Int.cast_one]
  refine matrix_linear_prop_of_matrix_det_lem_86 hS hM _ (fun c => Uᵀ *ᵥ fun j => ((c.1 j : ℕ) : ℤ))
    (fun c => U⁻¹ *ᵥ fun j => ((c.2 j : ℕ) : ℤ)) (fun c c' h1 h2 => ?_) (fun _ => w⁻¹)
    (fun _ => by rw [norm_inv, hw1, inv_one])
    (fun τ hτ => ⟨w, by rw [hw, hden], fun c => ?_⟩)
  · refine Prod.ext (matrix_linear_eq_lem_13466 (core_arithmetic_dvd_of_matrix_lem_8 Uᵀ (U⁻¹)ᵀ ?_ _ _ h1))
      (matrix_linear_eq_lem_13466 (core_arithmetic_dvd_of_matrix_lem_8 U⁻¹ U hUV _ _ h2))
    rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
  · have e1 : ∀ a : Fin g → Fin M, (fun j => ((a j : ℕ) : ℝ) / M) =
        fun j => ((((a j : ℕ) : ℤ)) : ℝ) / M := by
      intro a
      funext j
      simp
    rw [hact, (hS g).2.2, h_step_hyp_37278 g τ hτ U hU, h_eq_hyp_6026, ← Matrix.transpose_map, e1, e1,
      core_arithmetic_eq_of_matrix_lem_478, core_arithmetic_eq_of_matrix_lem_478, mul_inv_cancel₀ hw0, one_mul]

public theorem matrix_linear_eq_lem_5670 : IsPolynomialRingsEqPred718 := by
  intro hInv h_le_hyp_5486 h_step_hyp_37278 hS h_step_hyp_20206 h_step_hyp_19088 g M hM2 hM γ hγ
  suffices key : ∀ x : symplecticGroup (Fin g) ℤ, IsMatrixDetNormExistsPred2 M x.1 from key ⟨γ, hγ⟩
  intro x
  have hx := (Subgroup.eq_top_iff' _).mp (h_step_hyp_20206 g) x
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | ⟨B, hB, hy⟩ | ⟨U, hU, hy⟩
    · rw [hy]
      exact matrix_linear_prop_lem_2262 hInv hS hM
    · rw [hy]
      exact matrix_linear_prop_of_matrix_lem_46 h_le_hyp_5486 hS hM2 hM B hB
    · rw [hy]
      exact matrix_linear_prop_of_matrix_det_lem_34 h_step_hyp_37278 hS hM U hU
  | one => exact matrix_prop_lem_78
  | mul y z _ _ hy hz => exact matrix_linear_prop_of_matrix_lem_198 h_step_hyp_19088 y.2 z.2 hy hz
  | inv y _ hy =>
    have h_step_hyp_19990 : (y : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) *
        ((y⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1 := by
      rw [← MulMemClass.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
    exact matrix_linear_prop_of_matrix_lem_202 h_step_hyp_19088 y.2 (y⁻¹).2 h_step_hyp_19990 hy

end Arithmetic2.AbelianHeights
