module
public import Proofs.Matrix.MatrixDetComplexEq26

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MatrixDetNs43

variable {g : ℕ}

private def matrixDetComplexDef_8 (g M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  ∃ (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ζ : aux_sym_10374 g M → ℂ),
    (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
    (∀ T : Finset (aux_sym_10374 g M), finsetDef_323 M T →
      finsetDef_323 M (T.map σ.toEmbedding)) ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ∃ h : ℂ, h ^ 2 = (matrixComplexDef_19 γ τ).det ∧
        ∀ c, matrixComplexDef_138 M (matrixComplexDef_22 γ τ) c = h * ζ c * matrixComplexDef_138 M τ (σ c)

private lemma of_matrix_det_lem_63 (hsym : matrixComplexExpDef_21) {M : ℕ} (hM : 0 < M)
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (p q : aux_sym_10374 g M → Fin g → ℤ)
    (ξ : aux_sym_10374 g M → ℂ) (hξ : ∀ c, ξ c ^ (8 * M ^ 2) = 1)
    (hinj : ∀ c c', (∀ j, (M : ℤ) ∣ p c j - p c' j) → (∀ j, (M : ℤ) ∣ q c j - q c' j) → c = c')
    (h_step_43288 : ∀ c, auxDef_6642 M c → ∀ j, (M : ℤ) ∣ 4 * p c j ∧ (M : ℤ) ∣ 4 * q c j)
    (h_step_11500 : ∀ c c', auxDef_6642 M c → auxDef_6642 M c' →
      (∀ j, (2 : ℤ) ∣ 4 * p c j / M - 4 * p c' j / M) →
      (∀ j, (2 : ℤ) ∣ 4 * q c j / M - 4 * q c' j / M) → auxDef_8465 M c = auxDef_8465 M c')
    (hf : ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∃ h : ℂ,
      h ^ 2 = (matrixComplexDef_19 γ τ).det ∧ ∀ c, matrixComplexDef_138 M (matrixComplexDef_22 γ τ) c =
        h * ξ c * matrixComplexExpDef_30 τ (fun j => (p c j : ℝ) / M) (fun j => (q c j : ℝ) / M)) :
    matrixDetComplexDef_8 g M γ := by
  let f : aux_sym_10374 g M → aux_sym_10374 g M :=
    fun c => (auxDef_6455 M hM (p c), auxDef_6455 M hM (q c))
  have finj : Function.Injective f := by
    intro c c' hcc
    simp only [f, Prod.mk.injEq] at hcc
    apply hinj
    · intro j
      have e := congrArg (fun v => ((v j : ℕ) : ℤ)) hcc.1
      simp only [aux_eq_lem_7035] at e
      exact Int.ModEq.dvd e.symm
    · intro j
      have e := congrArg (fun v => ((v j : ℕ) : ℤ)) hcc.2
      simp only [aux_eq_lem_7035] at e
      exact Int.ModEq.dvd e.symm
  have hq : ∀ c, auxDef_6642 M c → auxDef_6642 M (f c) := by
    intro c hc j
    obtain ⟨h1, h2⟩ := h_step_43288 c hc j
    have e1 := (aux_eq_lem_9472 hM h1).1
    have e2 := (aux_eq_lem_9472 hM h2).1
    rw [← aux_eq_lem_7035 hM (p c) j] at e1
    rw [← aux_eq_lem_7035 hM (q c) j] at e2
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
  have aux_sym_446 : ∀ c c', auxDef_6642 M c → auxDef_6642 M c' →
      auxDef_8465 M (f c) = auxDef_8465 M (f c') → auxDef_8465 M c = auxDef_8465 M c' := by
    intro c c' hc hc' h
    obtain ⟨h1, h2⟩ := (aux_iff_lem_1518 _ _).mp h
    apply h_step_11500 c c' hc hc'
    · intro j
      have h := h1 j
      have e1 := (aux_eq_lem_9472 hM (h_step_43288 c hc j).1).2
      have e2 := (aux_eq_lem_9472 hM (h_step_43288 c' hc' j).1).2
      simp only [f, aux_eq_lem_7035] at h
      generalize 4 * (p c j % (M : ℤ)) / (M : ℤ) = A at h e1
      generalize 4 * (p c' j % (M : ℤ)) / (M : ℤ) = A' at h e2
      generalize 4 * p c j / (M : ℤ) = B at e1 ⊢
      generalize 4 * p c' j / (M : ℤ) = B' at e2 ⊢
      omega
    · intro j
      have h := h2 j
      have e1 := (aux_eq_lem_9472 hM (h_step_43288 c hc j).2).2
      have e2 := (aux_eq_lem_9472 hM (h_step_43288 c' hc' j).2).2
      simp only [f, aux_eq_lem_7035] at h
      generalize 4 * (q c j % (M : ℤ)) / (M : ℤ) = A at h e1
      generalize 4 * (q c' j % (M : ℤ)) / (M : ℤ) = A' at h e2
      generalize 4 * q c j / (M : ℤ) = B at e1 ⊢
      generalize 4 * q c' j / (M : ℤ) = B' at e2 ⊢
      omega
  refine ⟨Equiv.ofBijective f ⟨finj, Finite.injective_iff_surjective.mp finj⟩,
    fun c => ξ c * exp (2 * Real.pi * I * (((fun j => ((p c j % M : ℤ) : ℝ) / M) ⬝ᵥ
      fun j => ((q c j / M : ℤ) : ℝ) : ℝ) : ℂ)), fun c => ?_, fun T hT => ?_, fun τ hτ => ?_⟩
  · rw [mul_pow, hξ, one_mul]
    exact complex_exp_eq_lem_24 M (fun j => p c j % M) (fun j => q c j / M)
  · have e : T.map (Equiv.ofBijective f ⟨finj, Finite.injective_iff_surjective.mp finj⟩).toEmbedding
        = T.image f := by
      rw [Finset.map_eq_image]
      rfl
    rw [e]
    exact of_finset_lem_212 f finj hq aux_sym_446 T hT
  · obtain ⟨h, hh, hc⟩ := hf τ hτ
    refine ⟨h, hh, fun c => ?_⟩
    rw [hc, complex_exp_of_matrix_lem_22 hsym hM]
    simp only [mul_assoc]
    rfl

private lemma aux_lem_12029 (M : ℕ) : matrixDetComplexDef_8 g M 1 := by
  have h_step_11541 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j
    simp [toBlocks₁₁, one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j
    simp [toBlocks₁₂, one_apply]
  refine ⟨Equiv.refl _, fun _ => 1, fun _ => one_pow _, fun T hT => by simpa using hT,
    fun τ _ => ⟨1, ?_, fun c => ?_⟩⟩
  · simp [eq_of_matrix_complex_lem_145]
  · simp [matrixComplexDef_22, matrixComplexDef_17, eq_of_matrix_complex_lem_145, h_step_11541, h12]

private lemma of_matrix_lem_30 (hact : matrixDetComplexDef_61) {M : ℕ}
    {γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ)
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h' : matrixDetComplexDef_8 g M γ')
    (h : matrixDetComplexDef_8 g M γ) : matrixDetComplexDef_8 g M (γ' * γ) := by
  obtain ⟨σ', ζ', hζ', ht', hf'⟩ := h'
  obtain ⟨σ, ζ, hζ, ht, hf⟩ := h
  refine ⟨σ'.trans σ, fun c => ζ' c * ζ (σ' c), fun c => by rw [mul_pow, hζ', hζ, one_mul],
    fun T hT => ?_, fun τ hτ => ?_⟩
  · rw [Equiv.trans_toEmbedding, ← Finset.map_map]
    exact ht _ (ht' T hT)
  obtain ⟨hu, hs, hcomp⟩ := hact g γ hγ τ hτ
  obtain ⟨k, hk, h_step_48542⟩ := hf τ hτ
  obtain ⟨k', hk', h_step_36231⟩ := hf' _ hs
  refine ⟨k' * k, ?_, fun c => ?_⟩
  · rw [of_matrix_complex_lem_94 _ _ _ hu, det_mul, mul_pow, hk', hk]
  · rw [hcomp γ' hγ', h_step_36231, h_step_48542, Equiv.trans_apply]
    ring

private lemma of_matrix_lem_31 (hact : matrixDetComplexDef_61) {M : ℕ} (hM : 0 < M)
    {γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hδ : δ ∈ symplecticGroup (Fin g) ℤ) (h_step_54570 : γ * δ = 1) (h : matrixDetComplexDef_8 g M γ) :
    matrixDetComplexDef_8 g M δ := by
  obtain ⟨σ, ζ, hζ, ht, hf⟩ := h
  have aux_sym_4691 : ∀ c, ζ c ≠ 0 := by
    intro c h0
    have := hζ c
    rw [h0, zero_pow (by positivity)] at this
    exact zero_ne_one this
  refine ⟨σ.symm, fun d => (ζ (σ.symm d))⁻¹, fun d => by rw [inv_pow, hζ, inv_one],
    of_finset_lem_182 σ ht, fun τ hτ => ?_⟩
  obtain ⟨h_step_54639, hsδ, h_step_49446⟩ := hact g δ hδ τ hτ
  obtain ⟨h_step_44081, -, -⟩ := hact g γ hγ _ hsδ
  have h_step_14939 : matrixComplexDef_22 γ (matrixComplexDef_22 δ τ) = τ := by
    rw [← h_step_49446 γ hγ, h_step_54570]
    have h_step_11541 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
      ext i j
      simp [toBlocks₁₁, one_apply]
    have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
      ext i j
      simp [toBlocks₁₂, one_apply]
    simp [matrixComplexDef_22, matrixComplexDef_17, eq_of_matrix_complex_lem_145, h_step_11541, h12]
  obtain ⟨k, hk, h_step_48542⟩ := hf _ hsδ
  rw [h_step_14939] at h_step_48542
  have aux_sym_6142 : k ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hk
    exact h_step_44081.ne_zero hk.symm
  have h_step_45800 := of_matrix_complex_lem_94 γ δ τ h_step_54639
  rw [h_step_54570, eq_of_matrix_complex_lem_145] at h_step_45800
  have aux_sym_6395 := congrArg Matrix.det h_step_45800
  rw [det_one, det_mul, ← hk] at aux_sym_6395
  refine ⟨k⁻¹, ?_, fun d => ?_⟩
  · rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right aux_sym_6395.symm
  · have e := h_step_48542 (σ.symm d)
    rw [Equiv.apply_symm_apply] at e
    rw [e]
    field_simp [aux_sym_4691 (σ.symm d), aux_sym_6142]

private lemma aux_lem_18315 (hinv : matrixDetComplexDef_57) (hsym : matrixComplexExpDef_21)
    {M : ℕ} (hM : 0 < M) : matrixDetComplexDef_8 g M (J (Fin g) ℤ) := by
  have e1 : exp (Real.pi / 4 * I) ^ 2 = I := by
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  set κ : ℂ := exp (Real.pi / 4 * I) ^ g with hκ
  have h_step_18868 : κ ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have h_step_38926 : κ ^ 2 = I ^ g := by rw [hκ, ← pow_mul, mul_comm g 2, pow_mul, e1]
  have h_step_29246 : κ ^ 8 = 1 := by
    rw [show 8 = 2 * 4 from rfl, pow_mul, h_step_38926, ← pow_mul, mul_comm g 4, pow_mul,
      Complex.I_pow_four, one_pow]
  have hden : ∀ τ, matrixComplexDef_19 (J (Fin g) ℤ) τ = τ := by
    intro τ
    simp [matrixComplexDef_19, J]
  have hact : ∀ τ, matrixComplexDef_22 (J (Fin g) ℤ) τ = -τ⁻¹ := by
    intro τ
    have hm : ((-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ)) = -1 := by
      ext i j
      by_cases h : i = j <;> simp [one_apply, h]
    rw [matrixComplexDef_22, hden]
    simp [matrixComplexDef_17, J, hm]
  have hdvd : ∀ c : aux_sym_10374 g M, auxDef_6642 M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  apply of_matrix_det_lem_63 hsym hM _ (fun c j => ((c.2 j : ℕ) : ℤ))
    (fun c j => -((c.1 j : ℕ) : ℤ)) (fun c => κ⁻¹ * exp (2 * Real.pi * I *
      (((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ fun j => (((c.2 j : ℕ) : ℤ) : ℝ) / M : ℝ) : ℂ)))
  · intro c
    rw [mul_pow, complex_exp_eq_lem_36 hM, inv_pow, show 8 * M ^ 2 = 8 * M ^ 2 from rfl, pow_mul,
      h_step_29246, one_pow, inv_one, one_mul]
  · intro c c' h1 h2
    refine Prod.ext (funext fun j => ?_) (funext fun j => aux_eq_lem_7167 (h1 j))
    have := h2 j
    rw [neg_sub_neg] at this
    exact (aux_eq_lem_7167 this).symm
  · intro c hc j
    refine ⟨(hdvd c hc j).2, ?_⟩
    rw [mul_neg]
    exact (dvd_neg).mpr (hdvd c hc j).1
  · intro c c' hc hc' h1 h2
    rw [aux_iff_lem_1518]
    refine ⟨fun j => ?_, h1⟩
    have := h2 j
    simp only [mul_neg] at this
    rw [Int.neg_ediv_of_dvd (hdvd c hc j).1, Int.neg_ediv_of_dvd (hdvd c' hc' j).1,
      neg_sub_neg] at this
    exact dvd_sub_comm.mp this
  · intro τ hτ
    obtain ⟨h, hh, hθ⟩ := hinv g τ hτ
    refine ⟨h * κ, ?_, fun c => ?_⟩
    · rw [hden, mul_pow, hh, h_step_38926, det_neg, det_smul, Fintype.card_fin]
      calc (-1 : ℂ) ^ g * (I ^ g * τ.det) * I ^ g = ((-1) * I * I) ^ g * τ.det := by ring
        _ = τ.det := by
          rw [show (-1 : ℂ) * I * I = 1 by rw [mul_assoc, I_mul_I]; ring, one_pow, one_mul]
    · rw [hact, (hsym g).2.2, hθ]
      have hneg : -(fun j => ((c.1 j : ℕ) : ℝ) / M) =
          fun j => ((-((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M := by
        funext j
        simp [neg_div]
      rw [hneg, aux_eq_lem_13492 c.1, aux_eq_lem_13492 c.2, mul_assoc h κ, ← mul_assoc κ,
        mul_inv_cancel₀ h_step_18868, one_mul]

private lemma of_matrix_lem_136 (aux_sym_6778 : matrixComplexExpDef_8)
    (hsym : matrixComplexExpDef_21) {M : ℕ} (hM2 : 2 ∣ M) (hM : 0 < M)
    (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) :
    matrixDetComplexDef_8 g M (fromBlocks 1 B 0 1) := by
  obtain ⟨m, hm⟩ := hM2
  have aux_sym_7333 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have h_step_38147 : (M : ℤ) = 2 * m := by exact_mod_cast hm
  have h_step_53201 : (M : ℝ) = 2 * m := by exact_mod_cast hm
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hden : ∀ τ, matrixComplexDef_19 (fromBlocks 1 B 0 1) τ = 1 := by
    intro τ
    simp [matrixComplexDef_19]
  have hact : ∀ τ, matrixComplexDef_22 (fromBlocks 1 B 0 1) τ = τ + B.map Int.cast := by
    intro τ
    simp [matrixComplexDef_22, matrixComplexDef_17, hden]
  have hdvd : ∀ c : aux_sym_10374 g M, auxDef_6642 M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  have h_step_37978 : ∀ c : aux_sym_10374 g M, auxDef_6642 M c → ∀ j,
      (M : ℤ) ∣ 4 * (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j := by
    intro c hc j
    rw [eq_of_matrix_lem_474]
    exact of_matrix_lem_141 B (fun k => (hdvd c hc k).1) j
  have h_step_9677 : ∀ j, (M : ℤ) ∣ 4 * (m * B j j) := fun j => ⟨2 * B j j, by rw [h_step_38147]; ring⟩
  have hq4 : ∀ c : aux_sym_10374 g M, auxDef_6642 M c → ∀ j,
      4 * (((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j) / M =
        4 * ((c.2 j : ℕ) : ℤ) / M + (B *ᵥ fun k => 4 * ((c.1 k : ℕ) : ℤ) / M) j + 2 * B j j := by
    intro c hc j
    rw [mul_add, mul_add, Int.add_ediv_of_dvd_right (h_step_9677 j),
      Int.add_ediv_of_dvd_right (h_step_37978 c hc j), eq_of_matrix_lem_474,
      eq_of_matrix_lem_414 B aux_sym_7333 (fun k => by exact (hdvd c hc k).1),
      show 4 * ((m : ℤ) * B j j) = M * (2 * B j j) by rw [h_step_38147]; ring,
      Int.mul_ediv_cancel_left _ aux_sym_7333]
  apply of_matrix_det_lem_63 hsym hM _ (fun c j => ((c.1 j : ℕ) : ℤ))
    (fun c j => ((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j)
    (fun c => exp (-(Real.pi * I *
      (((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ
          fun i => ((B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) i : ℝ) / M : ℝ) +
        ((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))))
  · intro c
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    refine exp_eq_of_complex_lem_10 (-(4 * ((fun j => ((c.1 j : ℕ) : ℤ)) ⬝ᵥ
      B *ᵥ fun j => ((c.1 j : ℕ) : ℤ)) + 4 * M * ((fun j => ((c.1 j : ℕ) : ℤ)) ⬝ᵥ
        fun j => B j j))) ?_
    rw [aux_eq_lem_11449, aux_eq_lem_9890]
    push_cast
    field_simp
    ring
  · intro c c' h1 h2
    have e1 : c.1 = c'.1 := funext fun j => aux_eq_lem_7167 (h1 j)
    simp only [e1, add_sub_add_right_eq_sub] at h2
    exact Prod.ext e1 (funext fun j => aux_eq_lem_7167 (h2 j))
  · intro c hc j
    refine ⟨(hdvd c hc j).1, ?_⟩
    rw [mul_add, mul_add]
    exact dvd_add (dvd_add (hdvd c hc j).2 (h_step_37978 c hc j)) (h_step_9677 j)
  · intro c c' hc hc' h1 h2
    rw [aux_iff_lem_1518]
    refine ⟨h1, fun j => ?_⟩
    have h2' := h2 j
    rw [hq4 c hc j, hq4 c' hc' j] at h2'
    have aux_sym_4104 : (2 : ℤ) ∣ (B *ᵥ fun k => 4 * ((c.1 k : ℕ) : ℤ) / M) j -
        (B *ᵥ fun k => 4 * ((c'.1 k : ℕ) : ℤ) / M) j := by
      rw [← Pi.sub_apply, ← mulVec_sub]
      exact of_matrix_lem_141 B (fun k => h1 k) j
    have := dvd_sub h2' aux_sym_4104
    convert this using 1
    ring
  · intro τ hτ
    refine ⟨1, by rw [hden, det_one, one_pow], fun c => ?_⟩
    rw [hact, (hsym g).2.2, aux_sym_6778 g τ hτ B hB, aux_eq_lem_13492 c.1, aux_eq_lem_13492 c.2,
      eq_of_matrix_lem_478, one_mul]
    congr 2
    funext j
    simp only [Pi.add_apply]
    push_cast
    have hm0 : (m : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h_step_53201
      exact hMr h_step_53201
    rw [h_step_53201]
    field_simp

private lemma of_matrix_det_lem_42 (huni : matrixDetComplexDef_50)
    (hsym : matrixComplexExpDef_21) {M : ℕ} (hM : 0 < M) (U : Matrix (Fin g) (Fin g) ℤ)
    (hU : IsUnit U.det) : matrixDetComplexDef_8 g M (fromBlocks U 0 0 (U⁻¹)ᵀ) := by
  have aux_sym_7333 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hUinv : U⁻¹ * U = 1 := nonsing_inv_mul U hU
  have h_step_51785 : U * U⁻¹ = 1 := mul_nonsing_inv U hU
  have h_step_39105 : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← transpose_mul, h_step_51785, transpose_one]
  have hden : ∀ τ, matrixComplexDef_19 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      ((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ) := by
    intro τ
    simp [matrixComplexDef_19]
  have hV : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ))⁻¹ = (U.map Int.cast)ᵀ := by
    refine inv_eq_left_inv ?_
    rw [← transpose_map]
    refine (aux_eq_lem_6163 (R := ℂ) _ _).symm.trans ?_
    rw [← transpose_mul, hUinv, transpose_one, Matrix.map_one] <;> simp
  have hact : ∀ τ, matrixComplexDef_22 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      U.map Int.cast * τ * (U.map Int.cast)ᵀ := by
    intro τ
    rw [matrixComplexDef_22, hden, hV]
    simp [matrixComplexDef_17]
  have hR : (U.map (Int.cast : ℤ → ℝ))⁻¹ = (U⁻¹).map Int.cast := by
    refine inv_eq_left_inv ?_
    refine (aux_eq_lem_6163 (R := ℝ) _ _).symm.trans ?_
    rw [hUinv, Matrix.map_one] <;> simp
  have aux_sym_6395 : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det = (((U⁻¹)ᵀ).det : ℂ) :=
    (RingHom.map_det (Int.castRingHom ℂ) ((U⁻¹)ᵀ)).symm
  have hu : IsUnit ((U⁻¹)ᵀ).det := by
    rw [det_transpose]
    exact isUnit_nonsing_inv_det U hU
  obtain ⟨k, aux_sym_969, h_step_54209⟩ : ∃ k : ℂ, k ^ 2 = (((U⁻¹)ᵀ).det : ℂ) ∧ k ^ 4 = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h
    · exact ⟨1, by simp [h], by simp⟩
    · exact ⟨I, by simp [h], Complex.I_pow_four⟩
  have aux_sym_6142 : k ≠ 0 := by
    rintro rfl
    norm_num at h_step_54209
  have hdvd : ∀ c : aux_sym_10374 g M, auxDef_6642 M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  apply of_matrix_det_lem_63 hsym hM _ (fun c => Uᵀ *ᵥ fun j => ((c.1 j : ℕ) : ℤ))
    (fun c => U⁻¹ *ᵥ fun j => ((c.2 j : ℕ) : ℤ)) (fun _ => k⁻¹)
  · intro c
    rw [inv_pow, show 8 * M ^ 2 = 4 * (2 * M ^ 2) by ring, pow_mul, h_step_54209, one_pow, inv_one]
  · intro c c' h1 h2
    exact Prod.ext (funext fun j => aux_eq_lem_7167 (of_matrix_lem_252 _ _ h_step_39105 h1 j))
      (funext fun j => aux_eq_lem_7167 (of_matrix_lem_252 _ _ h_step_51785 h2 j))
  · intro c hc j
    constructor
    · rw [eq_of_matrix_lem_474]
      exact of_matrix_lem_141 _ (fun k => (hdvd c hc k).1) j
    · rw [eq_of_matrix_lem_474]
      exact of_matrix_lem_141 _ (fun k => (hdvd c hc k).2) j
  · intro c c' hc hc' h1 h2
    rw [aux_iff_lem_1518]
    constructor
    · refine of_matrix_lem_252 _ _ h_step_39105 (fun j => ?_)
      have := h1 j
      rwa [eq_of_matrix_lem_474, eq_of_matrix_lem_474, eq_of_matrix_lem_414 _ aux_sym_7333 (fun k => (hdvd c hc k).1),
        eq_of_matrix_lem_414 _ aux_sym_7333 (fun k => (hdvd c' hc' k).1)] at this
    · refine of_matrix_lem_252 _ _ h_step_51785 (fun j => ?_)
      have := h2 j
      rwa [eq_of_matrix_lem_474, eq_of_matrix_lem_474, eq_of_matrix_lem_414 _ aux_sym_7333 (fun k => (hdvd c hc k).2),
        eq_of_matrix_lem_414 _ aux_sym_7333 (fun k => (hdvd c' hc' k).2)] at this
  · intro τ hτ
    refine ⟨k, by rw [hden, aux_sym_6395, aux_sym_969], fun c => ?_⟩
    rw [hact, (hsym g).2.2, huni g τ hτ U hU, hR, aux_eq_lem_13492 c.1, aux_eq_lem_13492 c.2,
      ← transpose_map, eq_of_matrix_lem_478, eq_of_matrix_lem_478, mul_inv_cancel₀ aux_sym_6142, one_mul]

theorem aux_lem_8285 : auxDef_9183 := by
  intro hinv aux_sym_6778 huni hsym hgen hact g M hM2 hM γ hγ
  suffices key : ∀ x : symplecticGroup (Fin g) ℤ, matrixDetComplexDef_8 g M x.1 from key ⟨γ, hγ⟩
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
      exact aux_lem_18315 hinv hsym hM
    · rw [h]
      exact of_matrix_lem_136 aux_sym_6778 hsym hM2 hM B hB
    · rw [h]
      exact of_matrix_det_lem_42 huni hsym hM U hU
  | one => exact aux_lem_12029 M
  | mul y z _ _ hy hz => exact of_matrix_lem_30 hact y.2 z.2 hy hz
  | inv y _ hy =>
    exact of_matrix_lem_31 hact hM y.2 (y⁻¹).2 (congrArg Subtype.val (mul_inv_cancel y)) hy

end aux_sym_5167.aux_sym_6953
