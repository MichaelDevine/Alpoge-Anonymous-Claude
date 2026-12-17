module
public import Proofs.NumberField.NumberFieldMatrixDet20

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField Height Module

def numberFieldMatrixFinrankDef_14 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      finrank ℚ L = d → ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
        2 * logHeight y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C

def finrankDef_4 (g M : ℕ) (a : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (i : L' →+* ℂ)
      (y : aux_sym_10374 g M → L) (w : Frame g M → L'),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) (algebraMap L L' ∘ y) →
      ringHomComplexDef_4 i (auxDef_8630 M τ) w →
        a * logHeight y ≤ numberFieldFinrankDef_41 L w + C (finrank ℚ L)

def auxDef_6959 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ C : ℕ → ℝ, finrankDef_4 g M ((auxDef_4242 g : ℝ) - ε) C

def numberFieldMatrixRingHomDef_4 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
        ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ)
          (w : Frame g M → L'), i'.comp (algebraMap L L') = i ∧
            ringHomComplexDef_4 i' (auxDef_8630 M τ) w

def auxDef_6643 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → numberFieldMatrixRingHomDef_4 g M

def numberFieldLogDef_13 (g M : ℕ) (ε : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (i : L' →+* ℂ)
      (y : aux_sym_10374 g M → L) (w : Frame g M → L'),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) (algebraMap L L' ∘ y) →
      ringHomComplexDef_4 i (auxDef_8630 M τ) w →
        g * numberFieldFinrankDef_41 L w ≤ ((g : ℝ) * auxDef_4242 g - 2) * logHeight y +
          g * Real.log |(discr L : ℝ)| +
          ε * logHeight y + C (finrank ℚ L)

def auxDef_13178 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℕ → ℝ, numberFieldLogDef_13 g M ε C

lemma aux_le_lem_7323 {h D K g ε η : ℝ} (hD : 0 ≤ D) (hg : 0 ≤ g) (hε : 0 < ε)
    (aux_sym_6897 : 0 ≤ η) (hη : η * (g + ε) ≤ ε) (h_step_7688 : (2 - η) * h ≤ g * D + K) :
    2 * h ≤ (g + ε) * D + 2 * |K| := by
  have hη₁ : η ≤ 1 := by nlinarith
  have hpos : 0 < 2 - η := by linarith
  have e2 : 2 * g ≤ (g + ε) * (2 - η) := by nlinarith
  have aux_sym_7858 : 2 * g * D ≤ (g + ε) * (2 - η) * D := mul_le_mul_of_nonneg_right e2 hD
  have aux_sym_755 : 2 * K ≤ (2 - η) * (2 * |K|) := by nlinarith [le_abs_self K, abs_nonneg K]
  have aux_sym_6595 : (2 - η) * (2 * h) ≤ (2 - η) * ((g + ε) * D + 2 * |K|) := by nlinarith
  exact le_of_mul_le_mul_left aux_sym_6595 hpos

lemma log_le_lem_384 (L : Type) [Field L] [NumberField L] : 0 ≤ Real.log |(discr L : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero L)
  have : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
  rw [← this]
  exact_mod_cast h

def matrixComplexDef_90 (τ : Matrix (Fin 1) (Fin 1) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun _ => τ 0 0

def auxDef_11128 (M : ℕ) : aux_sym_10374 2 M ≃ aux_sym_10374 1 M × aux_sym_10374 1 M where
  toFun c := ((fun _ => c.1 0, fun _ => c.2 0), (fun _ => c.1 1, fun _ => c.2 1))
  invFun q := (![q.1.1 0, q.2.1 0], ![q.1.2 0, q.2.2 0])
  left_inv c := by
    ext i <;> fin_cases i <;> rfl
  right_inv q := by
    ext i <;> fin_cases i <;> rfl

def matrixComplexDef_21 : Prop :=
  ∀ (M : ℕ) (τ : Matrix (Fin 1) (Fin 1) ℂ), 0 < M → AuxNs1421 τ → AuxNs1421 (matrixComplexDef_90 τ) ∧
    ∀ c : aux_sym_10374 2 M, matrixComplexDef_138 M (matrixComplexDef_90 τ) c =
      matrixComplexDef_138 M τ (auxDef_11128 M c).1 * matrixComplexDef_138 M τ (auxDef_11128 M c).2

theorem number_field_matrix_le_lem_7 (h₁ : auxDef_6959) (h₂ : auxDef_6643) (h₈ : auxDef_13178)
    (g : ℕ)
    (hg2 : 2 ≤ g) (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
        finrank ℚ L = d → ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
          2 * logHeight y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C := by
  set η : ℝ := ε / (g + ε) with h_step_55017
  have h_step_26777 : 0 < (g : ℝ) + ε := by positivity
  have aux_sym_6897 : 0 ≤ η := by positivity
  have hη : η * (g + ε) ≤ ε := by rw [h_step_55017, div_mul_cancel₀ _ h_step_26777.ne']
  obtain ⟨M₁, hM₁, h_step_9445⟩ := h₁ g hg2 (η / (2 * (g + 1))) (by positivity)
  obtain ⟨M₂, hM₂, halg⟩ := h₂ g hg2
  obtain ⟨h_step_26023, h_step_11977, h_step_6366⟩ := h₈ g hg2
  refine ⟨M₁ * M₂ * h_step_26023, by positivity, fun M h_step_52482 hM d => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * h_step_26023, by ring⟩ hM
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * h_step_26023, by ring⟩ hM
  have h_step_54986 : h_step_26023 ∣ M := Dvd.dvd.trans ⟨M₁ * M₂, by ring⟩ hM
  obtain ⟨C₁, hC₁⟩ := h_step_9445 M h_step_52482 d₁
  obtain ⟨C₈, h_step_8787⟩ := h_step_6366 M h_step_52482 h_step_54986 (η / 2) (by positivity)
  refine ⟨2 * |C₈ d + g * C₁ d|, fun τ hτ L _ _ i y hd hy => ?_⟩
  obtain ⟨L', _, _, _, i', w, hi', hw⟩ := halg M h_step_52482 d₂ τ hτ L i y hy
  have hy' : ringHomComplexDef_4 i' (matrixComplexDef_138 M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi']
    rfl
  have a₁ := hC₁ τ hτ L L' i' y w hy' hw
  have a₈ := h_step_8787 τ hτ L L' i' y w hy' hw
  rw [hd] at a₁ a₈
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have ha₁ := mul_le_mul_of_nonneg_left a₁ hg
  have hε₁ : (g : ℝ) * (η / (2 * (g + 1))) ≤ η / 2 := by
    rw [mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h_step_7688 : (2 - η) * logHeight y ≤ g * Real.log |(discr L : ℝ)| + (C₈ d + g * C₁ d) := by
    have h0 := logHeight_nonneg y
    nlinarith
  exact aux_le_lem_7323 (log_le_lem_384 L) hg hε aux_sym_6897 hη h_step_7688

theorem aux_lem_20690 (h₁ : auxDef_6959) (h₂ : auxDef_6643) (h₈ : auxDef_13178)
    (hd : matrixComplexDef_21) : numberFieldMatrixFinrankDef_14 := by
  intro g ε hε
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g
    · refine ⟨1, one_pos, fun M _ _ d => ⟨0, fun τ _ L _ _ i y _ _ => ?_⟩⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have := log_le_lem_384 L
      push_cast
      nlinarith
    · obtain ⟨M₀, h_step_7816, h2⟩ := number_field_matrix_le_lem_7 h₁ h₂ h₈ 2 le_rfl (2 * ε) (by positivity)
      refine ⟨M₀, h_step_7816, fun M hM hdvd d => ?_⟩
      obtain ⟨C', hC'⟩ := h2 M hM hdvd d
      refine ⟨|C'| / 2, fun τ hτ L _ _ i y aux_sym_8921 hy => ?_⟩
      have hD := log_le_lem_384 L
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        have := abs_nonneg C'
        push_cast
        nlinarith
      obtain ⟨hs, aux_sym_8200⟩ := hd M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : aux_sym_10374 2 M → L :=
        (fun q : aux_sym_10374 1 M × aux_sym_10374 1 M => y q.1 * y q.2) ∘ auxDef_11128 M
        with hY
      have hY' : ringHomComplexDef_4 i (matrixComplexDef_138 M (matrixComplexDef_90 τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [aux_sym_8200 c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := hC' (matrixComplexDef_90 τ) hs L i Y aux_sym_8921 hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have := le_abs_self C'
      push_cast at hb ⊢
      nlinarith
  · exact number_field_matrix_le_lem_7 h₁ h₂ h₈ g hg ε hε

end aux_sym_5167.aux_sym_6953
