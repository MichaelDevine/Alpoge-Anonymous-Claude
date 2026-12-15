import Proofs.MatrixLinear.CombinatoricsGraphNsCoreArithmeticNs186

noncomputable section

namespace Arithmetic2.Parshin.CombinatoricsGraphNs

open Module

theorem first : IsWittSubspaceLtPred18 := by
  intro hW K W N _ _ _ _ _ Z IsConvexMeasureExistsPred82 A hA η hη
  have : Module.Finite K W := IsConvexMeasureExistsPred82.fin
  obtain ⟨C, val_fld_5594, hC⟩ := hW K W N Z IsConvexMeasureExistsPred82 (finrank K W)
  set n : ℝ := (finrank K W : ℝ) with hn
  have core_arithmetic_le_lem_1142 : 0 ≤ n := Nat.cast_nonneg _
  have core_arithmetic_le_lem_1216 : ∀ A' A'' : Submodule K W, A' ≤ A'' → 0 ≤ artinGaloisDef_56 A' A'' := by
    intro A' A'' h
    have h1 : (finrank K A' : ℝ) ≤ finrank K A'' := by
      exact_mod_cast Submodule.finrank_mono h
    simp only [artinGaloisDef_56]; linarith
  have h_step_hyp_59946 : ∀ A' A'' : Submodule K W, A' < A'' → 1 ≤ artinGaloisDef_56 A' A'' := by
    intro A' A'' h
    have h1 : (finrank K A' : ℝ) + 1 ≤ finrank K A'' := by
      exact_mod_cast Submodule.finrank_lt_finrank_of_lt h
    simp only [artinGaloisDef_56]; linarith
  have finrank_le_lem_280 : ∀ A' A'' : Submodule K W, artinGaloisDef_56 A' A'' ≤ n := by
    intro A' A''
    have h1 : (finrank K A'' : ℝ) ≤ n := by
      rw [hn]; exact_mod_cast Submodule.finrank_le A''
    have h2 : (0 : ℝ) ≤ finrank K A' := Nat.cast_nonneg _
    simp only [artinGaloisDef_56]; linarith
  have h_step_hyp_4436 : ∀ A' : Submodule K W, artinGaloisDef_56 A' A' = 0 := by intro A'; simp [artinGaloisDef_56]
  have h_step_hyp_54814 : ∀ A' : Submodule K W, matrix_linear_le_lem_12 Z 0 A' A' = 0 := by intro A'; simp [matrix_linear_le_lem_12]
  have finrank_lt_lem_72 : ∀ A' A'' : Submodule K W,
      matrix_linear_le_lem_12 Z 0 A' A'' = Z.B Z.H (Z.c A'') - Z.B Z.H (Z.c A') := by
    intro A' A''; simp [matrix_linear_le_lem_12, map_sub]
  set d : ℝ := Z.B Z.H (Z.c ⊤) - Z.B Z.H (Z.c A) with hd
  have core_arithmetic_exists_lem_828 : 0 ≤ d := by have := IsConvexMeasureExistsPred82.pos A; linarith
  have matrix_linear_le_lem_882 : ∀ A'', matrix_linear_le_lem_12 Z 0 A A'' ≤ d := by
    intro A''; rw [finrank_lt_lem_72]; have := IsConvexMeasureExistsPred82.pos A''; linarith
  set S : Set ℝ := (fun A'' => matrix_linear_le_lem_12 Z 0 A A'' / artinGaloisDef_56 A A'') '' {A'' | A < A''} with hS
  have h_ne_hyp_24 : A < ⊤ := lt_top_iff_ne_top.mpr hA
  have h_nonempty_hyp_44 : S.Nonempty := ⟨_, ⊤, h_ne_hyp_24, rfl⟩
  have h_step_hyp_9554 : BddAbove S := by
    refine ⟨d, ?_⟩
    rintro x ⟨A'', h_step_hyp_55504, rfl⟩
    have h1 := h_step_hyp_59946 A A'' h_step_hyp_55504
    rw [div_le_iff₀ (by linarith)]
    have := matrix_linear_le_lem_882 A''
    nlinarith
  set μs := sSup S with hμs
  have h_le_hyp_1192 : 0 ≤ μs := by
    have h1 : matrix_linear_le_lem_12 Z 0 A ⊤ / artinGaloisDef_56 A ⊤ ∈ S := ⟨⊤, h_ne_hyp_24, rfl⟩
    have h2 := le_csSup h_step_hyp_9554 h1
    have h3 : 0 ≤ matrix_linear_le_lem_12 Z 0 A ⊤ / artinGaloisDef_56 A ⊤ := by
      apply div_nonneg
      · rw [finrank_lt_lem_72]; exact core_arithmetic_exists_lem_828
      · exact core_arithmetic_le_lem_1216 A ⊤ le_top
    linarith
  have core_arithmetic_eq_lem_7230 : ∀ A'', A ≤ A'' → matrix_linear_le_lem_12 Z 0 A A'' ≤ μs * artinGaloisDef_56 A A'' := by
    intro A'' h
    rcases eq_or_lt_of_le h with h' | h'
    · subst h'; rw [h_step_hyp_54814, h_step_hyp_4436]; simp
    · have h1 : matrix_linear_le_lem_12 Z 0 A A'' / artinGaloisDef_56 A A'' ∈ S := ⟨A'', h', rfl⟩
      have h2 := le_csSup h_step_hyp_9554 h1
      have h3 := h_step_hyp_59946 A A'' h'
      exact (div_le_iff₀ (by linarith)).mp h2
  set η' : ℝ := min (η / (n + 1)) (min 1 (η / (C * n ^ 4 + 1))) with val_fld_128
  have h_le_hyp_2696 : 0 ≤ C * n ^ 4 := by positivity
  have h_lt_hyp_558 : 0 < η' := by
    simp only [val_fld_128, lt_min_iff]
    refine ⟨by positivity, by norm_num, by positivity⟩
  have h_step_hyp_32118 : η' * (n + 1) ≤ η := by
    have : η' ≤ η / (n + 1) := min_le_left _ _
    rwa [le_div_iff₀ (by linarith)] at this
  have h_le_hyp_7822 : η' ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h_step_hyp_4440 : η' * (C * n ^ 4 + 1) ≤ η := by
    have : η' ≤ η / (C * n ^ 4 + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
    rwa [le_div_iff₀ (by linarith)] at this
  have h_le_hyp_10936 : η' ≤ η := by nlinarith
  obtain ⟨x, ⟨A₁, hA₁, rfl⟩, hx⟩ :=
    exists_lt_of_lt_csSup h_nonempty_hyp_44 (show μs - η' < μs by linarith)
  have hr1 := h_step_hyp_59946 A A₁ hA₁
  set μ := matrix_linear_le_lem_12 Z 0 A A₁ / artinGaloisDef_56 A A₁ with hμ
  have hx' : μs - η' < μ := hx
  have h_step_hyp_3334 : matrix_linear_le_lem_12 Z 0 A A₁ = μ * artinGaloisDef_56 A A₁ := by
    rw [hμ, div_mul_cancel₀]; linarith
  have h_le_hyp_198 : μ ≤ μs := by
    have := core_arithmetic_eq_lem_7230 A₁ hA₁.le
    rw [hμ, div_le_iff₀ (by linarith)]; exact this
  refine ⟨A₁, μ, hA₁, h_step_hyp_3334, by linarith, ?_, ?_, ?_⟩
  · intro A'' h
    have h1 := core_arithmetic_eq_lem_7230 A'' h
    have h2 := core_arithmetic_le_lem_1216 A A'' h
    nlinarith
  · intro A'' h
    rcases eq_or_lt_of_le h with h' | h'
    · subst h'; rw [h_step_hyp_54814, h_step_hyp_4436]; simp
    · have h_step_hyp_55504 : A ≤ A'' := le_trans hA₁.le h
      have h1 := core_arithmetic_eq_lem_7230 A'' h_step_hyp_55504
      have h2 : matrix_linear_le_lem_12 Z 0 A₁ A'' = matrix_linear_le_lem_12 Z 0 A A'' - matrix_linear_le_lem_12 Z 0 A A₁ := by
        rw [finrank_lt_lem_72, finrank_lt_lem_72, finrank_lt_lem_72]; ring
      have h3 : artinGaloisDef_56 A₁ A'' = artinGaloisDef_56 A A'' - artinGaloisDef_56 A A₁ := by simp only [artinGaloisDef_56]; ring
      have h4 := h_step_hyp_59946 A₁ A'' h'
      have h5 := finrank_le_lem_280 A A₁
      rw [h2, h_step_hyp_3334]
      have core_arithmetic_eq_lem_23628 : (μs - μ) * artinGaloisDef_56 A A₁ ≤ η' * n := by
        apply mul_le_mul (by linarith) h5 (by linarith) h_lt_hyp_558.le
      have h7 : (η - η') * 1 ≤ (η - η') * artinGaloisDef_56 A₁ A'' :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
      have h_dvd_hyp_98 : (η - η') * artinGaloisDef_56 A₁ A'' ≤ (μ + η - μs) * artinGaloisDef_56 A₁ A'' :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h_eq_hyp_32 : μs * artinGaloisDef_56 A A'' = μs * artinGaloisDef_56 A₁ A'' + μs * artinGaloisDef_56 A A₁ := by rw [h3]; ring
      nlinarith
  · have h_step_hyp_40516 : ∀ A'', A ≤ A'' → A'' ≤ A₁ →
        artinGaloisDef_56 A A₁ * matrix_linear_le_lem_12 Z 0 A A'' ≤ artinGaloisDef_56 A A'' * matrix_linear_le_lem_12 Z 0 A A₁ + η' * n ^ 2 := by
      intro A'' h1 h2
      have g1 := core_arithmetic_eq_lem_7230 A'' h1
      have g2 := core_arithmetic_le_lem_1216 A A'' h1
      have coreArithmeticDef_2204 := finrank_le_lem_280 A A''
      have artin_galois_eq_lem_10278 := finrank_le_lem_280 A A₁
      have artin_galois_eq_lem_1364 : artinGaloisDef_56 A A₁ * matrix_linear_le_lem_12 Z 0 A A'' ≤ artinGaloisDef_56 A A₁ * (μs * artinGaloisDef_56 A A'') :=
        mul_le_mul_of_nonneg_left g1 (by linarith)
      have artin_galois_eq_lem_4184 : μs * artinGaloisDef_56 A A₁ ≤ matrix_linear_le_lem_12 Z 0 A A₁ + η' * artinGaloisDef_56 A A₁ := by
        rw [h_step_hyp_3334]; nlinarith
      have matrix_linear_eq_lem_266 : artinGaloisDef_56 A A'' * (μs * artinGaloisDef_56 A A₁) ≤ artinGaloisDef_56 A A'' * (matrix_linear_le_lem_12 Z 0 A A₁ + η' * artinGaloisDef_56 A A₁) :=
        mul_le_mul_of_nonneg_left artin_galois_eq_lem_4184 g2
      have matrix_linear_eq_lem_11610 : artinGaloisDef_56 A A'' * artinGaloisDef_56 A A₁ ≤ n * n :=
        mul_le_mul coreArithmeticDef_2204 artin_galois_eq_lem_10278 (by linarith) core_arithmetic_le_lem_1142
      have finrank_eq_lem_10 : η' * (artinGaloisDef_56 A A'' * artinGaloisDef_56 A A₁) ≤ η' * (n * n) :=
        mul_le_mul_of_nonneg_left matrix_linear_eq_lem_11610 h_lt_hyp_558.le
      nlinarith
    have key := hC 0 (η' * n ^ 2) le_rfl (by positivity) A A₁ hA₁.le (finrank_le_lem_280 A A₁) h_step_hyp_40516
    have e1 : C * (η' * n ^ 2) ^ 2 ≤ η' * (C * n ^ 4) := by
      have : C * (η' * n ^ 2) ^ 2 = η' * (η' * (C * n ^ 4)) := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ h_lt_hyp_558.le
      nlinarith
    simp only [mul_zero, zero_mul, add_zero] at key
    nlinarith

end Arithmetic2.Parshin.CombinatoricsGraphNs
