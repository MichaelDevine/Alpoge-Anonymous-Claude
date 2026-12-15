module
public import Proofs.AbelianHeights.Siegel

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField Height Module

def IsLogHeightDiscrFinrankExistsPred26 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      finrank ℚ L = d → IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
        2 * logHeight y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C

def IsFinrankLogSumLePred (g M : ℕ) (a : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (i : L' →+* ℂ)
      (y : CoreArithmeticNs3768 g M → L) (w : Frame g M → L'),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) (algebraMap L L' ∘ y) →
      IsAbelianHeightsExistsPred10 i (matrixDetMatrixDef_8 M τ) w →
        a * logHeight y ≤ abelianHeightsDef_280 L w + C (finrank ℚ L)

def IsAbelianHeightsExistsPred138 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ C : ℕ → ℝ, IsFinrankLogSumLePred g M ((abelianHeightsDef_282 g : ℝ) - ε) C

def IsMatrixExistsPred74 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
        ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ)
          (w : Frame g M → L'), i'.comp (algebraMap L L') = i ∧
            IsAbelianHeightsExistsPred10 i' (matrixDetMatrixDef_8 M τ) w

def IsAbelianHeightsExistsPred128 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → IsMatrixExistsPred74 g M

def IsLogHeightDiscrMatrixLePred (g M : ℕ) (ε : ℝ) (C : ℕ → ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (i : L' →+* ℂ)
      (y : CoreArithmeticNs3768 g M → L) (w : Frame g M → L'),
      IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) (algebraMap L L' ∘ y) →
      IsAbelianHeightsExistsPred10 i (matrixDetMatrixDef_8 M τ) w →
        g * abelianHeightsDef_280 L w ≤ ((g : ℝ) * abelianHeightsDef_282 g - 2) * logHeight y +
          g * Real.log |(discr L : ℝ)| +
          ε * logHeight y + C (finrank ℚ L)

def IsAbsExistsPred360 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℕ → ℝ, IsLogHeightDiscrMatrixLePred g M ε C

lemma abs_le_lem_1654 {h D K g ε η : ℝ} (hD : 0 ≤ D) (hg : 0 ≤ g) (hε : 0 < ε)
    (val_fld_4128 : 0 ≤ η) (hη : η * (g + ε) ≤ ε) (h_eq_hyp_1326 : (2 - η) * h ≤ g * D + K) :
    2 * h ≤ (g + ε) * D + 2 * |K| := by
  have hη₁ : η ≤ 1 := by nlinarith
  have hpos : 0 < 2 - η := by linarith
  have e2 : 2 * g ≤ (g + ε) * (2 - η) := by nlinarith
  have matrix_linear_eq_lem_9940 : 2 * g * D ≤ (g + ε) * (2 - η) * D := mul_le_mul_of_nonneg_right e2 hD
  have matrix_linear_eq_lem_662 : 2 * K ≤ (2 - η) * (2 * |K|) := by nlinarith [le_abs_self K, abs_nonneg K]
  have matrix_linear_eq_lem_8308 : (2 - η) * (2 * h) ≤ (2 - η) * ((g + ε) * D + 2 * |K|) := by nlinarith
  exact le_of_mul_le_mul_left matrix_linear_eq_lem_8308 hpos

lemma discr_abs_le_lem_22 (L : Type) [Field L] [NumberField L] : 0 ≤ Real.log |(discr L : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero L)
  have : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
  rw [← this]
  exact_mod_cast h

def matrixMatrixDef_146 (τ : Matrix (Fin 1) (Fin 1) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun _ => τ 0 0

def abelianHeightsDef_672 (M : ℕ) : CoreArithmeticNs3768 2 M ≃ CoreArithmeticNs3768 1 M × CoreArithmeticNs3768 1 M where
  toFun c := ((fun _ => c.1 0, fun _ => c.2 0), (fun _ => c.1 1, fun _ => c.2 1))
  invFun q := (![q.1.1 0, q.2.1 0], ![q.1.2 0, q.2.2 0])
  left_inv c := by
    ext i <;> fin_cases i <;> rfl
  right_inv q := by
    ext i <;> fin_cases i <;> rfl

def IsMatrixExistsPred28 : Prop :=
  ∀ (M : ℕ) (τ : Matrix (Fin 1) (Fin 1) ℂ), 0 < M → Siegel τ → Siegel (matrixMatrixDef_146 τ) ∧
    ∀ c : CoreArithmeticNs3768 2 M, matrixDef_668 M (matrixMatrixDef_146 τ) c =
      matrixDef_668 M τ (abelianHeightsDef_672 M c).1 * matrixDef_668 M τ (abelianHeightsDef_672 M c).2

theorem log_height_discr_finrank_le_lem_4 (h₁ : IsAbelianHeightsExistsPred138) (h₂ : IsAbelianHeightsExistsPred128) (h₈ : IsAbsExistsPred360)
    (g : ℕ)
    (hg2 : 2 ≤ g) (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
        finrank ℚ L = d → IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
          2 * logHeight y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C := by
  set η : ℝ := ε / (g + ε) with h_step_hyp_62146
  have h_lt_hyp_1080 : 0 < (g : ℝ) + ε := by positivity
  have val_fld_4128 : 0 ≤ η := by positivity
  have hη : η * (g + ε) ≤ ε := by rw [h_step_hyp_62146, div_mul_cancel₀ _ h_lt_hyp_1080.ne']
  obtain ⟨M₁, hM₁, h_eq_hyp_1620⟩ := h₁ g hg2 (η / (2 * (g + 1))) (by positivity)
  obtain ⟨M₂, hM₂, halg⟩ := h₂ g hg2
  obtain ⟨h_step_hyp_29460, h_step_hyp_13570, h_step_hyp_7254⟩ := h₈ g hg2
  refine ⟨M₁ * M₂ * h_step_hyp_29460, by positivity, fun M h_lt_hyp_2154 hM d => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * h_step_hyp_29460, by ring⟩ hM
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * h_step_hyp_29460, by ring⟩ hM
  have h_dvd_hyp_258 : h_step_hyp_29460 ∣ M := Dvd.dvd.trans ⟨M₁ * M₂, by ring⟩ hM
  obtain ⟨C₁, hC₁⟩ := h_eq_hyp_1620 M h_lt_hyp_2154 d₁
  obtain ⟨C₈, h_step_hyp_9992⟩ := h_step_hyp_7254 M h_lt_hyp_2154 h_dvd_hyp_258 (η / 2) (by positivity)
  refine ⟨2 * |C₈ d + g * C₁ d|, fun τ hτ L _ _ i y hd hy => ?_⟩
  obtain ⟨L', _, _, _, i', w, hi', hw⟩ := halg M h_lt_hyp_2154 d₂ τ hτ L i y hy
  have hy' : IsAbelianHeightsExistsPred10 i' (matrixDef_668 M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi']
    rfl
  have a₁ := hC₁ τ hτ L L' i' y w hy' hw
  have a₈ := h_step_hyp_9992 τ hτ L L' i' y w hy' hw
  rw [hd] at a₁ a₈
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have ha₁ := mul_le_mul_of_nonneg_left a₁ hg
  have hε₁ : (g : ℝ) * (η / (2 * (g + 1))) ≤ η / 2 := by
    rw [mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h_eq_hyp_1326 : (2 - η) * logHeight y ≤ g * Real.log |(discr L : ℝ)| + (C₈ d + g * C₁ d) := by
    have h0 := logHeight_nonneg y
    nlinarith
  exact abs_le_lem_1654 (discr_abs_le_lem_22 L) hg hε val_fld_4128 hη h_eq_hyp_1326

theorem abelian_heights_prop_lem_454 (h₁ : IsAbelianHeightsExistsPred138) (h₂ : IsAbelianHeightsExistsPred128) (h₈ : IsAbsExistsPred360)
    (hd : IsMatrixExistsPred28) : IsLogHeightDiscrFinrankExistsPred26 := by
  intro g ε hε
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g
    · refine ⟨1, one_pos, fun M _ _ d => ⟨0, fun τ _ L _ _ i y _ _ => ?_⟩⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have := discr_abs_le_lem_22 L
      push_cast
      nlinarith
    · obtain ⟨M₀, h_step_hyp_8892, h2⟩ := log_height_discr_finrank_le_lem_4 h₁ h₂ h₈ 2 le_rfl (2 * ε) (by positivity)
      refine ⟨M₀, h_step_hyp_8892, fun M hM hdvd d => ?_⟩
      obtain ⟨C', hC'⟩ := h2 M hM hdvd d
      refine ⟨|C'| / 2, fun τ hτ L _ _ i y IsPolyCoeffNatDegLePred6 hy => ?_⟩
      have hD := discr_abs_le_lem_22 L
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        have := abs_nonneg C'
        push_cast
        nlinarith
      obtain ⟨hs, mvpoly_poly_tot_deg_le_lem_206⟩ := hd M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : CoreArithmeticNs3768 2 M → L :=
        (fun q : CoreArithmeticNs3768 1 M × CoreArithmeticNs3768 1 M => y q.1 * y q.2) ∘ abelianHeightsDef_672 M
        with hY
      have hY' : IsAbelianHeightsExistsPred10 i (matrixDef_668 M (matrixMatrixDef_146 τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [mvpoly_poly_tot_deg_le_lem_206 c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := hC' (matrixMatrixDef_146 τ) hs L i Y IsPolyCoeffNatDegLePred6 hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have := le_abs_self C'
      push_cast at hb ⊢
      nlinarith
  · exact log_height_discr_finrank_le_lem_4 h₁ h₂ h₈ g hg ε hε

end Arithmetic2.AbelianHeights
