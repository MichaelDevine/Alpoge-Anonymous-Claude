module
public import Proofs.Integration.IntegralMvpolyMatrix

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g M : ℕ}

private def matrixDetComplexDef_34 (M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  ∃ (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ζ : aux_sym_10374 g M → ℂ),
    (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ∃ h : ℂ, h ^ 2 = (matrixComplexDef_19 γ τ).det ∧
        ∀ c, matrixComplexDef_138 M (matrixComplexDef_22 γ τ) c = h * ζ c * matrixComplexDef_138 M τ (σ c)

private lemma eq_of_matrix_lem_426 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₁ * γ₂).toBlocks₂₁ = γ₁.toBlocks₂₁ * γ₂.toBlocks₁₁ + γ₁.toBlocks₂₂ * γ₂.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma eq_of_matrix_lem_940 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₁ * γ₂).toBlocks₂₂ = γ₁.toBlocks₂₁ * γ₂.toBlocks₁₂ + γ₁.toBlocks₂₂ * γ₂.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma aux_eq_lem_6163 {R : Type*} [Ring R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

private lemma eq_of_matrix_lem_85 {R : Type*} [Ring R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    (A + B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) + B.map (Int.cast : ℤ → R) :=
  Matrix.map_add _ (fun a b => Int.cast_add a b) A B

private lemma aux_sym_880 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hD : IsUnit (matrixComplexDef_19 γ₂ τ).det) :
    matrixComplexDef_19 (γ₁ * γ₂) τ =
      matrixComplexDef_19 γ₁ (matrixComplexDef_22 γ₂ τ) * matrixComplexDef_19 γ₂ τ := by
  have hinv : (matrixComplexDef_19 γ₂ τ)⁻¹ * matrixComplexDef_19 γ₂ τ = 1 :=
    Matrix.nonsing_inv_mul _ hD
  have key : ∀ C E N D : Matrix (Fin g) (Fin g) ℂ, D⁻¹ * D = 1 →
      (C * (N * D⁻¹) + E) * D = C * N + E * D := by
    intro C E N D h
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]
  rw [show matrixComplexDef_19 γ₁ (matrixComplexDef_22 γ₂ τ) * matrixComplexDef_19 γ₂ τ =
    (γ₁.toBlocks₂₁.map (Int.cast : ℤ → ℂ) *
      (matrixComplexDef_17 γ₂ τ * (matrixComplexDef_19 γ₂ τ)⁻¹) +
        γ₁.toBlocks₂₂.map (Int.cast : ℤ → ℂ)) * matrixComplexDef_19 γ₂ τ from rfl,
    key _ _ _ _ hinv]
  simp only [matrixComplexDef_19, matrixComplexDef_17, eq_of_matrix_lem_426, eq_of_matrix_lem_940,
    eq_of_matrix_lem_85, aux_eq_lem_6163, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

private lemma matrix_eq_of_complex_lem_14 (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_19 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = 1 := by
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j; simp [toBlocks₂₁]
  have h_step_11716 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j; simp [toBlocks₂₂, Matrix.one_apply]
  simp [matrixComplexDef_19, h21, h_step_11716]

private lemma matrix_eq_of_complex_lem_16 (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_22 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have h_step_11541 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j; simp [toBlocks₁₁, Matrix.one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j; simp [toBlocks₁₂]
  simp [matrixComplexDef_22, matrix_eq_of_complex_lem_14, matrixComplexDef_17, h_step_11541, h12]

private lemma norm_exp_eq_of_complex_lem_4 {z : ℂ} (hz : z.re = 0) : ‖exp z‖ = 1 := by
  rw [Complex.norm_exp, hz, Real.exp_zero]

private lemma complex_norm_eq_lem_50 (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ w : ℂ, w ^ 2 = z ∧ ‖w‖ = 1 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  refine ⟨w, hw, ?_⟩
  have h2 : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, hw, hz]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).mp h2

private def auxDef_4624 (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) : Fin g → Fin M :=
  fun j => ⟨(u j % M).toNat, by
    have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (u j) (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

private lemma aux_eq_lem_9303 (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    ((auxDef_4624 M hM u j : ℕ) : ℤ) = u j - M * (u j / M) := by
  have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
  simp only [auxDef_4624]
  rw [Int.toNat_of_nonneg h1, Int.emod_def]

private lemma aux_lem_21833 (hM : 0 < M) (u : Fin g → ℤ) :
    (fun j => (u j : ℝ) / M) =
      (fun j => ((auxDef_4624 M hM u j : ℕ) : ℝ) / M) + fun j => ((u j / M : ℤ) : ℝ) := by
  funext j
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h := congrArg (fun x : ℤ => (x : ℝ)) (aux_eq_lem_9303 hM u j)
  simp only [Int.cast_natCast, Int.cast_sub, Int.cast_mul] at h
  simp only [Pi.add_apply, h]
  field_simp
  ring

private lemma aux_lem_15819 (hM : 0 < M) {u u' : Fin g → ℤ}
    (h : auxDef_4624 M hM u = auxDef_4624 M hM u') (j : Fin g) : (M : ℤ) ∣ u j - u' j := by
  have h1 := congrArg (fun w => ((w j : ℕ) : ℤ)) h
  simp only [aux_eq_lem_9303] at h1
  exact ⟨u j / M - u' j / M, by rw [mul_sub]; linarith⟩

private lemma aux_eq_lem_15941 {a a' : Fin g → Fin M}
    (h : ∀ j, (M : ℤ) ∣ ((a j : ℕ) : ℤ) - ((a' j : ℕ) : ℤ)) : a = a' := by
  funext j
  apply Fin.ext
  have aux_sym_3024 := Int.modEq_iff_dvd.mpr (h j)
  unfold Int.ModEq at aux_sym_3024
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a' j).isLt),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a j).isLt)] at aux_sym_3024
  exact_mod_cast aux_sym_3024.symm

private lemma complex_norm_eq_lem_38 (x : ℝ) : ‖exp (2 * Real.pi * I * (x : ℂ))‖ = 1 :=
  norm_exp_eq_of_complex_lem_4 (by simp)

private lemma matrix_complex_eq_lem_34 (hS : matrixComplexExpDef_21) (hM : 0 < M) (u v : Fin g → ℤ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      matrixComplexExpDef_30 τ (fun j => (u j : ℝ) / M) (fun j => (v j : ℝ) / M) =
        ζ * matrixComplexDef_138 M τ (auxDef_4624 M hM u, auxDef_4624 M hM v) := by
  obtain ⟨hshift, -, hconst⟩ := hS g
  refine ⟨exp (2 * Real.pi * I * ((fun j => ((auxDef_4624 M hM u j : ℕ) : ℝ) / M) ⬝ᵥ
    fun j => ((v j / M : ℤ) : ℝ) : ℝ)), complex_norm_eq_lem_38 _, fun τ => ?_⟩
  have h1 := (hshift τ (fun j => ((auxDef_4624 M hM u j : ℕ) : ℝ) / M)
    (fun j => (v j : ℝ) / M) (fun j => u j / M)).1
  have h2 := (hshift τ (fun j => ((auxDef_4624 M hM u j : ℕ) : ℝ) / M)
    (fun j => ((auxDef_4624 M hM v j : ℕ) : ℝ) / M) (fun j => v j / M)).2
  rw [hconst, aux_lem_21833 hM u, h1, aux_lem_21833 hM v, h2]

private lemma of_matrix_det_lem_57 (hS : matrixComplexExpDef_21) (hM : 0 < M)
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (u v : aux_sym_10374 g M → Fin g → ℤ)
    (hinj : ∀ c c', (∀ j, (M : ℤ) ∣ u c j - u c' j) → (∀ j, (M : ℤ) ∣ v c j - v c' j) → c = c')
    (h_step_10285 : aux_sym_10374 g M → ℂ) (h_step_48321 : ∀ c, ‖h_step_10285 c‖ = 1)
    (hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ∃ h : ℂ, h ^ 2 = (matrixComplexDef_19 γ τ).det ∧ ∀ c,
        matrixComplexDef_138 M (matrixComplexDef_22 γ τ) c =
          h * h_step_10285 c * matrixComplexExpDef_30 τ (fun j => (u c j : ℝ) / M) (fun j => (v c j : ℝ) / M)) :
    matrixDetComplexDef_34 M γ := by
  choose ζ₁ hζ₁ h_step_23599 using fun c => matrix_complex_eq_lem_34 hS hM (u c) (v c)
  have h_step_21209 : Function.Injective
      fun c => (auxDef_4624 M hM (u c), auxDef_4624 M hM (v c)) := by
    intro c c' hcc
    simp only [Prod.mk.injEq] at hcc
    exact hinj c c' (aux_lem_15819 hM hcc.1) (aux_lem_15819 hM hcc.2)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h_step_21209), fun c => h_step_10285 c * ζ₁ c,
    fun c => by rw [norm_mul, h_step_48321, hζ₁, one_mul], fun τ hτ => ?_⟩
  obtain ⟨h, hh, hc⟩ := hθ τ hτ
  refine ⟨h, hh, fun c => ?_⟩
  rw [hc, h_step_23599, Equiv.ofBijective_apply]
  ring

private lemma of_matrix_lem_260 (h_step_16885 : matrixDetComplexDef_61)
    {γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (h₁ : γ₁ ∈ symplecticGroup (Fin g) ℤ)
    (h₂ : γ₂ ∈ symplecticGroup (Fin g) ℤ) (P₁ : matrixDetComplexDef_34 M γ₁)
    (P₂ : matrixDetComplexDef_34 M γ₂) : matrixDetComplexDef_34 M (γ₁ * γ₂) := by
  obtain ⟨σ₁, ζ₁, hζ₁, hθ₁⟩ := P₁
  obtain ⟨σ₂, ζ₂, hζ₂, h_step_37093⟩ := P₂
  refine ⟨σ₁.trans σ₂, fun c => ζ₁ c * ζ₂ (σ₁ c),
    fun c => by rw [norm_mul, hζ₁, hζ₂, one_mul], fun τ hτ => ?_⟩
  obtain ⟨h_step_1551, hS₂, hcomp⟩ := h_step_16885 g γ₂ h₂ τ hτ
  obtain ⟨k₁, hk₁, hc₁⟩ := hθ₁ _ hS₂
  obtain ⟨k₂, hk₂, hc₂⟩ := h_step_37093 τ hτ
  refine ⟨k₁ * k₂, ?_, fun c => ?_⟩
  · rw [mul_pow, hk₁, hk₂, ← Matrix.det_mul, aux_sym_880 _ _ _ h_step_1551]
  · rw [hcomp γ₁ h₁, hc₁, hc₂, Equiv.trans_apply]
    ring

private lemma of_matrix_lem_267 (h_step_16885 : matrixDetComplexDef_61)
    {γ γ' : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ) (hmul : γ * γ' = 1) (P : matrixDetComplexDef_34 M γ) :
    matrixDetComplexDef_34 M γ' := by
  obtain ⟨σ, ζ, hζ, hθ⟩ := P
  refine ⟨σ.symm, fun c => (ζ (σ.symm c))⁻¹, fun c => by rw [norm_inv, hζ, inv_one],
    fun τ hτ => ?_⟩
  obtain ⟨hD', hS', hcomp⟩ := h_step_16885 g γ' hγ' τ hτ
  obtain ⟨k, hk, hc⟩ := hθ _ hS'
  have h_step_14939 : matrixComplexDef_22 γ (matrixComplexDef_22 γ' τ) = τ := by
    rw [← hcomp γ hγ, hmul, matrix_eq_of_complex_lem_16]
  have hden := congrArg Matrix.det (aux_sym_880 γ γ' τ hD')
  rw [hmul, matrix_eq_of_complex_lem_14, Matrix.det_one, Matrix.det_mul, ← hk] at hden
  have aux_sym_6142 : k ≠ 0 := by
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
    rw [h_step_14939, Equiv.apply_symm_apply] at this
    rw [this]
    field_simp

private lemma matrix_lem_145 :
    matrixDetComplexDef_34 M (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
  ⟨Equiv.refl _, fun _ => 1, fun _ => norm_one, fun τ _ => ⟨1, by
    rw [matrix_eq_of_complex_lem_14, Matrix.det_one, one_pow], fun c => by
    rw [matrix_eq_of_complex_lem_16, Equiv.refl_apply, one_mul, one_mul]⟩⟩

private lemma eq_of_matrix_complex_lem_142 (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_22 (J (Fin g) ℤ) τ = -τ⁻¹ := by
  have h : (-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = -1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  simp [matrixComplexDef_22, matrixComplexDef_17, matrixComplexDef_19, Matrix.J, h]

private lemma eq_of_matrix_complex_lem_249 (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_19 (J (Fin g) ℤ) τ = τ := by
  simp [matrixComplexDef_19, Matrix.J]

private lemma aux_lem_29575 (hInv : matrixDetComplexDef_57) (hS : matrixComplexExpDef_21)
    (hM : 0 < M) : matrixDetComplexDef_34 M (J (Fin g) ℤ) := by
  obtain ⟨w, hw, hw1⟩ := complex_norm_eq_lem_50 (I ^ g) (by simp)
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw1
  refine of_matrix_det_lem_57 hS hM _ (fun c j => ((c.2 j : ℕ) : ℤ))
    (fun c j => -((c.1 j : ℕ) : ℤ)) (fun c c' h1 h2 => ?_)
    (fun c => w⁻¹ * exp (2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℝ) / M) ⬝ᵥ
      (fun j => ((c.2 j : ℕ) : ℝ) / M) : ℝ))) (fun c => ?_) (fun τ hτ => ?_)
  · refine Prod.ext (aux_eq_lem_15941 fun j => ?_) (aux_eq_lem_15941 h1)
    have := (h2 j).neg_right
    convert this using 1
    ring
  · rw [norm_mul, norm_inv, hw1, complex_norm_eq_lem_38, inv_one, one_mul]
  · obtain ⟨h, hh, hθ⟩ := hInv g τ hτ
    refine ⟨h * w, ?_, fun c => ?_⟩
    · rw [eq_of_matrix_complex_lem_249, mul_pow, hh, hw, ← neg_smul, Matrix.det_smul, Fintype.card_fin,
        mul_comm, ← mul_assoc, ← mul_pow]
      simp
    · rw [eq_of_matrix_complex_lem_142, (hS g).2.2, hθ]
      have e1 : (fun j => (((c.2 j : ℕ) : ℤ) : ℝ) / M) = fun j => ((c.2 j : ℕ) : ℝ) / M := by
        funext j
        simp
      have e2 : (fun j => ((-((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M) =
          -fun j => ((c.1 j : ℕ) : ℝ) / M := by
        funext j
        simp [neg_div]
      rw [e1, e2]
      field_simp

private lemma complex_eq_of_matrix_lem_87 (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_22 (fromBlocks 1 B 0 1) τ = τ + B.map (Int.cast : ℤ → ℂ) := by
  simp [matrixComplexDef_22, matrixComplexDef_17, matrixComplexDef_19]

private lemma eq_of_matrix_complex_lem_18 (B : Matrix (Fin g) (Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : matrixComplexDef_19 (fromBlocks 1 B 0 1) τ = 1 := by
  simp [matrixComplexDef_19]

private lemma eq_of_matrix_lem_478 (L : Matrix (Fin g) (Fin g) ℤ) (w : Fin g → ℤ) :
    L.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (w j : ℝ) / M) = fun j => ((L *ᵥ w) j : ℝ) / M := by
  funext j
  simp only [mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div,
    mul_div_assoc]

private lemma of_matrix_lem_75 (h_step_19766 : matrixComplexExpDef_8) (hS : matrixComplexExpDef_21)
    (hM2 : 2 ∣ M) (hM : 0 < M) (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) :
    matrixDetComplexDef_34 M (fromBlocks 1 B 0 1) := by
  obtain ⟨m, rfl⟩ := hM2
  have hm : (m : ℝ) ≠ 0 := by
    have : 0 < m := by omega
    positivity
  refine of_matrix_det_lem_57 hS hM _ (fun c j => ((c.1 j : ℕ) : ℤ))
    (fun c j => ((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j)
    (fun c c' h1 h2 => ?_) (fun c => exp (-(Real.pi * I *
      (((fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) ⬝ᵥ B.map (Int.cast : ℤ → ℝ) *ᵥ
        (fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) : ℝ) +
      ((fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))))
    (fun c => norm_exp_eq_of_complex_lem_4 (by simp))
    (fun τ hτ => ⟨1, by rw [eq_of_matrix_complex_lem_18, Matrix.det_one, one_pow], fun c => ?_⟩)
  · obtain ⟨a, b⟩ := c
    obtain ⟨a', b'⟩ := c'
    have ha : a = a' := aux_eq_lem_15941 h1
    subst ha
    refine Prod.ext rfl (aux_eq_lem_15941 fun j => ?_)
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
    rw [complex_eq_of_matrix_lem_87, (hS g).2.2, h_step_19766 g τ hτ B hB, one_mul, e1, e2]

private lemma of_matrix_lem_252 (L K : Matrix (Fin g) (Fin g) ℤ) (hKL : K * L = 1)
    (x y : Fin g → ℤ) (h : ∀ j, (M : ℤ) ∣ (L *ᵥ x) j - (L *ᵥ y) j) (j : Fin g) :
    (M : ℤ) ∣ x j - y j := by
  have e : x - y = K *ᵥ (L *ᵥ x - L *ᵥ y) := by
    rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec, hKL, Matrix.one_mulVec]
  have e' : x j - y j = (K *ᵥ (L *ᵥ x - L *ᵥ y)) j := by rw [← e]; rfl
  rw [e']
  simp only [mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (by simpa [mulVec, dotProduct] using h k) _

private lemma of_matrix_det_lem_21 (h_step_32912 : matrixDetComplexDef_50) (hS : matrixComplexExpDef_21)
    (hM : 0 < M) (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    matrixDetComplexDef_34 M (fromBlocks U 0 0 (U⁻¹)ᵀ) := by
  have hUV : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  have hdet' : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det = ((U⁻¹).det : ℂ) := by
    rw [← Matrix.det_transpose (U⁻¹)]
    exact ((Int.castRingHom ℂ).map_det _).symm
  have aux_sym_6395 : ‖(((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det‖ = 1 := by
    rw [hdet']
    rcases Int.isUnit_iff.mp (Matrix.isUnit_nonsing_inv_det U hU) with h | h <;> simp [h]
  obtain ⟨w, hw, hw1⟩ := complex_norm_eq_lem_50 _ aux_sym_6395
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw1
  have hden : ∀ τ : Matrix (Fin g) (Fin g) ℂ, matrixComplexDef_19 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      ((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ) := by
    intro τ
    simp [matrixComplexDef_19]
  have h_step_35368 : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ))⁻¹ = (U.map (Int.cast : ℤ → ℂ))ᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [← Matrix.transpose_map, ← aux_eq_lem_6163, ← Matrix.transpose_mul, hVU,
      Matrix.transpose_one, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have hact : ∀ τ : Matrix (Fin g) (Fin g) ℂ, matrixComplexDef_22 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      U.map (Int.cast : ℤ → ℂ) * τ * (U.map (Int.cast : ℤ → ℂ))ᵀ := by
    intro τ
    rw [matrixComplexDef_22, hden, h_step_35368]
    simp [matrixComplexDef_17]
  have h_step_34613 : (U.map (Int.cast : ℤ → ℝ))⁻¹ = (U⁻¹).map (Int.cast : ℤ → ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [← aux_eq_lem_6163, hUV, Matrix.map_one _ Int.cast_zero Int.cast_one]
  refine of_matrix_det_lem_57 hS hM _ (fun c => Uᵀ *ᵥ fun j => ((c.1 j : ℕ) : ℤ))
    (fun c => U⁻¹ *ᵥ fun j => ((c.2 j : ℕ) : ℤ)) (fun c c' h1 h2 => ?_) (fun _ => w⁻¹)
    (fun _ => by rw [norm_inv, hw1, inv_one])
    (fun τ hτ => ⟨w, by rw [hw, hden], fun c => ?_⟩)
  · refine Prod.ext (aux_eq_lem_15941 (of_matrix_lem_252 Uᵀ (U⁻¹)ᵀ ?_ _ _ h1))
      (aux_eq_lem_15941 (of_matrix_lem_252 U⁻¹ U hUV _ _ h2))
    rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
  · have e1 : ∀ a : Fin g → Fin M, (fun j => ((a j : ℕ) : ℝ) / M) =
        fun j => ((((a j : ℕ) : ℤ)) : ℝ) / M := by
      intro a
      funext j
      simp
    rw [hact, (hS g).2.2, h_step_32912 g τ hτ U hU, h_step_34613, ← Matrix.transpose_map, e1, e1,
      eq_of_matrix_lem_478, eq_of_matrix_lem_478, mul_inv_cancel₀ hw0, one_mul]

public theorem aux_lem_13447 : auxDef_6497 := by
  intro hInv h_step_19766 h_step_32912 hS h_step_17875 h_step_16885 g M hM2 hM γ hγ
  suffices key : ∀ x : symplecticGroup (Fin g) ℤ, matrixDetComplexDef_34 M x.1 from key ⟨γ, hγ⟩
  intro x
  have hx := (Subgroup.eq_top_iff' _).mp (h_step_17875 g) x
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | ⟨B, hB, hy⟩ | ⟨U, hU, hy⟩
    · rw [hy]
      exact aux_lem_29575 hInv hS hM
    · rw [hy]
      exact of_matrix_lem_75 h_step_19766 hS hM2 hM B hB
    · rw [hy]
      exact of_matrix_det_lem_21 h_step_32912 hS hM U hU
  | one => exact matrix_lem_145
  | mul y z _ _ hy hz => exact of_matrix_lem_260 h_step_16885 y.2 z.2 hy hz
  | inv y _ hy =>
    have h_step_17688 : (y : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) *
        ((y⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1 := by
      rw [← MulMemClass.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
    exact of_matrix_lem_267 h_step_16885 y.2 (y⁻¹).2 h_step_17688 hy

end aux_sym_5167.aux_sym_6953
