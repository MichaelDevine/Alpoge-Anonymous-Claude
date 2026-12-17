import Proofs.Submodule.FinrankSubmoduleSum

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_25

open Module

theorem first : auxDef_2660 := by
  intro hW K W N _ _ _ _ _ Z aux_sym_5944 A hA η hη
  have : Module.Finite K W := aux_sym_5944.fin
  obtain ⟨C, aux_sym_9176, hC⟩ := hW K W N Z aux_sym_5944 (finrank K W)
  set n : ℝ := (finrank K W : ℝ) with hn
  have aux_sym_1930 : 0 ≤ n := Nat.cast_nonneg _
  have aux_sym_2038 : ∀ A' A'' : Submodule K W, A' ≤ A'' → 0 ≤ aux_sym_332 A' A'' := by
    intro A' A'' h
    have h1 : (finrank K A' : ℝ) ≤ finrank K A'' := by
      exact_mod_cast Submodule.finrank_mono h
    simp only [aux_sym_332]; linarith
  have h_step_53059 : ∀ A' A'' : Submodule K W, A' < A'' → 1 ≤ aux_sym_332 A' A'' := by
    intro A' A'' h
    have h1 : (finrank K A' : ℝ) + 1 ≤ finrank K A'' := by
      exact_mod_cast Submodule.finrank_lt_finrank_of_lt h
    simp only [aux_sym_332]; linarith
  have aux_sym_8621 : ∀ A' A'' : Submodule K W, aux_sym_332 A' A'' ≤ n := by
    intro A' A''
    have h1 : (finrank K A'' : ℝ) ≤ n := by
      rw [hn]; exact_mod_cast Submodule.finrank_le A''
    have h2 : (0 : ℝ) ≤ finrank K A' := Nat.cast_nonneg _
    simp only [aux_sym_332]; linarith
  have h_step_3896 : ∀ A' : Submodule K W, aux_sym_332 A' A' = 0 := by intro A'; simp [aux_sym_332]
  have h_step_48532 : ∀ A' : Submodule K W, aux_sym_92 Z 0 A' A' = 0 := by intro A'; simp [aux_sym_92]
  have aux_sym_7060 : ∀ A' A'' : Submodule K W,
      aux_sym_92 Z 0 A' A'' = Z.B Z.H (Z.c A'') - Z.B Z.H (Z.c A') := by
    intro A' A''; simp [aux_sym_92, map_sub]
  set d : ℝ := Z.B Z.H (Z.c ⊤) - Z.B Z.H (Z.c A) with hd
  have aux_sym_6653 : 0 ≤ d := by have := aux_sym_5944.pos A; linarith
  have aux_sym_4155 : ∀ A'', aux_sym_92 Z 0 A A'' ≤ d := by
    intro A''; rw [aux_sym_7060]; have := aux_sym_5944.pos A''; linarith
  set S : Set ℝ := (fun A'' => aux_sym_92 Z 0 A A'' / aux_sym_332 A A'') '' {A'' | A < A''} with hS
  have h_step_3440 : A < ⊤ := lt_top_iff_ne_top.mpr hA
  have h_step_50788 : S.Nonempty := ⟨_, ⊤, h_step_3440, rfl⟩
  have h_step_8400 : BddAbove S := by
    refine ⟨d, ?_⟩
    rintro x ⟨A'', h_step_49142, rfl⟩
    have h1 := h_step_53059 A A'' h_step_49142
    rw [div_le_iff₀ (by linarith)]
    have := aux_sym_4155 A''
    nlinarith
  set μs := sSup S with hμs
  have h_step_4298 : 0 ≤ μs := by
    have h1 : aux_sym_92 Z 0 A ⊤ / aux_sym_332 A ⊤ ∈ S := ⟨⊤, h_step_3440, rfl⟩
    have h2 := le_csSup h_step_8400 h1
    have h3 : 0 ≤ aux_sym_92 Z 0 A ⊤ / aux_sym_332 A ⊤ := by
      apply div_nonneg
      · rw [aux_sym_7060]; exact aux_sym_6653
      · exact aux_sym_2038 A ⊤ le_top
    linarith
  have aux_sym_3246 : ∀ A'', A ≤ A'' → aux_sym_92 Z 0 A A'' ≤ μs * aux_sym_332 A A'' := by
    intro A'' h
    rcases eq_or_lt_of_le h with h' | h'
    · subst h'; rw [h_step_48532, h_step_3896]; simp
    · have h1 : aux_sym_92 Z 0 A A'' / aux_sym_332 A A'' ∈ S := ⟨A'', h', rfl⟩
      have h2 := le_csSup h_step_8400 h1
      have h3 := h_step_53059 A A'' h'
      exact (div_le_iff₀ (by linarith)).mp h2
  set η' : ℝ := min (η / (n + 1)) (min 1 (η / (C * n ^ 4 + 1))) with aux_sym_600
  have h_step_9951 : 0 ≤ C * n ^ 4 := by positivity
  have h_step_14831 : 0 < η' := by
    simp only [aux_sym_600, lt_min_iff]
    refine ⟨by positivity, by norm_num, by positivity⟩
  have h_step_28327 : η' * (n + 1) ≤ η := by
    have : η' ≤ η / (n + 1) := min_le_left _ _
    rwa [le_div_iff₀ (by linarith)] at this
  have h_step_27975 : η' ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h_step_3898 : η' * (C * n ^ 4 + 1) ≤ η := by
    have : η' ≤ η / (C * n ^ 4 + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
    rwa [le_div_iff₀ (by linarith)] at this
  have h_step_39096 : η' ≤ η := by nlinarith
  obtain ⟨x, ⟨A₁, hA₁, rfl⟩, hx⟩ :=
    exists_lt_of_lt_csSup h_step_50788 (show μs - η' < μs by linarith)
  have hr1 := h_step_53059 A A₁ hA₁
  set μ := aux_sym_92 Z 0 A A₁ / aux_sym_332 A A₁ with hμ
  have hx' : μs - η' < μ := hx
  have h_step_2893 : aux_sym_92 Z 0 A A₁ = μ * aux_sym_332 A A₁ := by
    rw [hμ, div_mul_cancel₀]; linarith
  have h_step_793 : μ ≤ μs := by
    have := aux_sym_3246 A₁ hA₁.le
    rw [hμ, div_le_iff₀ (by linarith)]; exact this
  refine ⟨A₁, μ, hA₁, h_step_2893, by linarith, ?_, ?_, ?_⟩
  · intro A'' h
    have h1 := aux_sym_3246 A'' h
    have h2 := aux_sym_2038 A A'' h
    nlinarith
  · intro A'' h
    rcases eq_or_lt_of_le h with h' | h'
    · subst h'; rw [h_step_48532, h_step_3896]; simp
    · have h_step_49142 : A ≤ A'' := le_trans hA₁.le h
      have h1 := aux_sym_3246 A'' h_step_49142
      have h2 : aux_sym_92 Z 0 A₁ A'' = aux_sym_92 Z 0 A A'' - aux_sym_92 Z 0 A A₁ := by
        rw [aux_sym_7060, aux_sym_7060, aux_sym_7060]; ring
      have h3 : aux_sym_332 A₁ A'' = aux_sym_332 A A'' - aux_sym_332 A A₁ := by simp only [aux_sym_332]; ring
      have h4 := h_step_53059 A₁ A'' h'
      have h5 := aux_sym_8621 A A₁
      rw [h2, h_step_2893]
      have aux_sym_10106 : (μs - μ) * aux_sym_332 A A₁ ≤ η' * n := by
        apply mul_le_mul (by linarith) h5 (by linarith) h_step_14831.le
      have h7 : (η - η') * 1 ≤ (η - η') * aux_sym_332 A₁ A'' :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
      have h_step_21241 : (η - η') * aux_sym_332 A₁ A'' ≤ (μ + η - μs) * aux_sym_332 A₁ A'' :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h_step_256 : μs * aux_sym_332 A A'' = μs * aux_sym_332 A₁ A'' + μs * aux_sym_332 A A₁ := by rw [h3]; ring
      nlinarith
  · have h_step_35776 : ∀ A'', A ≤ A'' → A'' ≤ A₁ →
        aux_sym_332 A A₁ * aux_sym_92 Z 0 A A'' ≤ aux_sym_332 A A'' * aux_sym_92 Z 0 A A₁ + η' * n ^ 2 := by
      intro A'' h1 h2
      have g1 := aux_sym_3246 A'' h1
      have g2 := aux_sym_2038 A A'' h1
      have aux_sym_8244 := aux_sym_8621 A A''
      have aux_sym_10718 := aux_sym_8621 A A₁
      have aux_sym_1654 : aux_sym_332 A A₁ * aux_sym_92 Z 0 A A'' ≤ aux_sym_332 A A₁ * (μs * aux_sym_332 A A'') :=
        mul_le_mul_of_nonneg_left g1 (by linarith)
      have aux_sym_4651 : μs * aux_sym_332 A A₁ ≤ aux_sym_92 Z 0 A A₁ + η' * aux_sym_332 A A₁ := by
        rw [h_step_2893]; nlinarith
      have aux_sym_421 : aux_sym_332 A A'' * (μs * aux_sym_332 A A₁) ≤ aux_sym_332 A A'' * (aux_sym_92 Z 0 A A₁ + η' * aux_sym_332 A A₁) :=
        mul_le_mul_of_nonneg_left aux_sym_4651 g2
      have aux_sym_9160 : aux_sym_332 A A'' * aux_sym_332 A A₁ ≤ n * n :=
        mul_le_mul aux_sym_8244 aux_sym_10718 (by linarith) aux_sym_1930
      have aux_sym_712 : η' * (aux_sym_332 A A'' * aux_sym_332 A A₁) ≤ η' * (n * n) :=
        mul_le_mul_of_nonneg_left aux_sym_9160 h_step_14831.le
      nlinarith
    have key := hC 0 (η' * n ^ 2) le_rfl (by positivity) A A₁ hA₁.le (aux_sym_8621 A A₁) h_step_35776
    have e1 : C * (η' * n ^ 2) ^ 2 ≤ η' * (C * n ^ 4) := by
      have : C * (η' * n ^ 2) ^ 2 = η' * (η' * (C * n ^ 4)) := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ h_step_14831.le
      nlinarith
    simp only [mul_zero, zero_mul, add_zero] at key
    nlinarith

end aux_sym_5167.AuxNs6225.aux_sym_25
