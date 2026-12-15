module
public import Proofs.CoreArithmetic.CorollariesCoreArithmetic246
public import Proofs.AbelianHeights.CorollariesIdealNormIdeal
public import Proofs.WittSubspace.CorollariesLogAbsLe
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumFin
public import Proofs.AbelianHeights.CorollariesLtPrimeSpectrum
public import Proofs.AbelianHeights.CorollariesEqPrimeSpectrumPart2
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart11
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart9
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart15
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLtPart6

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

theorem abelian_heights_le_of_prime_lem_14 {d : ℕ} (hd : 1 ≤ d) {D κ c h : ℝ} (hD : 1 ≤ D) (hκ₁ : 1 ≤ κ)
    (hκ : κ < 6 / 5) (hc : 0 ≤ c) (hh : 0 ≤ h) {p : ℕ} (hprime : p.Prime)
    (hp : abelianHeightsDef_108 d D κ c < p) (hH : h + 1 ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6)) :
    ¬ (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * d * wittSubspaceDef_546 d D h * (h + log p ^ 3) := by
  intro hF
  obtain ⟨-, -, -, h_eq_hyp_6426⟩ := core_arithmetic_le_lem_4856 hd hD hκ₁ hκ hc hp
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := core_arithmetic_le_of_prime_lem_4 hprime hη₁ h_eq_hyp_6426
  have hY : 1 ≤ ((1 + c) / (1 - 5 * κ / 6)) ^ 2 :=
    one_le_pow₀ ((one_le_div hη).2 (by linarith))
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_le_hyp_13730 : (d : ℝ) ≤ (d : ℝ) ^ 6 := le_self_pow₀ hd₁ (by norm_num)
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hX' : (d : ℝ) ≤ (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by
    calc (d : ℝ) = d * 1 * 1 * 1 := by ring
      _ ≤ (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by gcongr
  have hX : 10 ^ 50 * (d : ℝ) ≤
      10 ^ 50 * (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by
    nlinarith
  have h_step_hyp_57970 := core_arithmetic_le_lem_5250 hd hD hc hη hη₁ hh hL hH
  have val_fld_2332 := core_arithmetic_lt_lem_600 hd hX (p := p) hp
  linarith

theorem abelian_heights_lt_lem_146 (hC : AbelianHeightsStruct166) : PrimeStruct44 := by
  intro F _ _ κ c hκ₁ hκ hc habc j p hp h_eq_hyp_6426 hS
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := core_arithmetic_le_of_prime_lem_4 hp hη₁ h_eq_hyp_6426
  have hh : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
  by_cases hj : j = 0 ∨ j = 1728
  · have hj' : ht j ≤ log 1728 := by
      rcases hj with rfl | rfl
      · simp only [ht, Height.logHeight₁_zero, zero_div]
        positivity
      · have h := log_abs_le_lem_140 (F := F) 1728
        push_cast at h
        rw [h]
    have h_dvd_hyp_98 := log_lt_lem_12
    rw [le_div_iff₀ hη]
    have h_eq_hyp_32 : (ht j + 1) * (1 - 5 * κ / 6) ≤ 9 := by nlinarith
    nlinarith
  · obtain ⟨prop_fld_236, hj₁⟩ := not_or.1 hj
    have hM : 0 < ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have hw := abelian_heights_le_lem_232 j p ⌈8 / (1 - 5 * κ / 6)⌉₊
    have hS' := core_arithmetic_le_lem_1804 hη hh (by linarith) h_eq_hyp_6426 hS
    have h_eq_hyp_542 := core_arithmetic_le_lem_4510 hκ₁ hκ
    have hinv : (0 : ℝ) ≤ 1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) := by positivity
    have h2 : (2 : ℝ) / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) =
        2 * (1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ)) := by ring
    have hε : 0 < (1 - 5 * κ / 6) / 10 ^ 4 := by positivity
    have hmono : 5 / 6 + 1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + (1 - 5 * κ / 6) / 10 ^ 4 ≤
        5 / 6 + 2 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + 2 * ((1 - 5 * κ / 6) / 10 ^ 4) := by
      rw [h2]
      linarith
    have hlt : κ * (5 / 6 + 1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + (1 - 5 * κ / 6) / 10 ^ 4) < 1 := by
      calc _ ≤ κ * (5 / 6 + 2 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + 2 * ((1 - 5 * κ / 6) / 10 ^ 4)) :=
            mul_le_mul_of_nonneg_left hmono (by linarith)
        _ ≤ 1 - 3 * (1 - 5 * κ / 6) / 5 := h_eq_hyp_542
        _ < 1 := by linarith
    have hb := hC F κ c habc (by linarith) j (6 * p) ⌈8 / (1 - 5 * κ / 6)⌉₊
      ((1 - 5 * κ / 6) / 10 ^ 4)
      prop_fld_236 hj₁ (dvd_mul_right 6 p) (by have := hp.pos; omega) hM (hw.trans hS') hlt
    exact core_arithmetic_le_lem_734 hκ₁ hκ hc hL hb

private lemma prime_spectrum_abs_le_of_prime_lem (hR : AbelianHeightsStruct20) {F : Type} [Field F] [NumberField F]
    {κ c : ℝ} (habc : IsAbelianHeightsNeZeroPred88 F κ c) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (j j' : F) {p M : ℕ}
    (hp : p.Prime) (hM : 1 ≤ M) :
    ht j ≤ κ * (log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j + IsPrimeSpectrumIdealNormIdealEqZeroPred M p j j' +
      idealNormIdealDiscrDef {v : HeightOneSpectrum (𝓞 F) | valPrimeSpectrumDef_6 v j' ≤ -(M : ℤ)} + 2 * log 1728) + c +
        log 1728 := by
  have hh : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
  have hP : 0 ≤ IsPrimeSpectrumIdealNormIdealEqZeroPred M p j j' :=
    div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have hQ : 0 ≤ idealNormIdealDiscrDef {v : HeightOneSpectrum (𝓞 F) | valPrimeSpectrumDef_6 v j' ≤ -(M : ℤ)} :=
    div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have core_arithmetic_eq_lem_23628 : 0 ≤ log ((6 * p : ℕ) : ℝ) := log_natCast_nonneg _
  have hl : 0 ≤ log (1728 : ℝ) := log_nonneg (by norm_num)
  have h_lt_hyp_2154 : (0 : ℝ) ≤ 5 / 6 + 1 / (M : ℝ) := by positivity
  by_cases hj : j = 0 ∨ j = 1728
  · have hj' : ht j ≤ log 1728 := by
      rcases hj with rfl | rfl
      · simp only [ht, Height.logHeight₁_zero, zero_div]
        positivity
      · have h := log_abs_le_lem_140 (F := F) 1728
        push_cast at h
        rw [h]
    have : 0 ≤ κ * (log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j +
        IsPrimeSpectrumIdealNormIdealEqZeroPred M p j j' +
          idealNormIdealDiscrDef {v : HeightOneSpectrum (𝓞 F) | valPrimeSpectrumDef_6 v j' ≤ -(M : ℤ)} + 2 * log 1728) := by
      have := mul_nonneg h_lt_hyp_2154 hh
      positivity
    linarith
  · obtain ⟨prop_fld_236, hj₁⟩ := not_or.1 hj
    have log_height_le_lem_26 := witt_subspace_le_lem_250 j 1728 (by norm_num)
    push_cast at log_height_le_lem_26
    have hx₀ : j / 1728 ≠ 0 := div_ne_zero prop_fld_236 (by norm_num)
    have hx₁ : j / 1728 ≠ 1 := fun h ↦ hj₁ ((div_eq_one_iff_eq (by norm_num)).1 h)
    have ha := habc (j / 1728) hx₀ hx₁
    have hr := hR F j (6 * p) M prop_fld_236 hj₁ (dvd_mul_right 6 p) (by have := hp.pos; omega) (by omega)
    have hw := prime_spectrum_abs_le_lem j j' p M hM
    have : logarithmicRadical (j / 1728) ≤ log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j +
        IsPrimeSpectrumIdealNormIdealEqZeroPred M p j j' +
          idealNormIdealDiscrDef {v : HeightOneSpectrum (𝓞 F) | valPrimeSpectrumDef_6 v j' ≤ -(M : ℤ)} +
          2 * log 1728 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hκ]

theorem abelian_heights_lt_lem_60 (hR : AbelianHeightsStruct20) : PrimeStruct36 := by
  intro F _ _ κ c hκ₁ hκ hc habc j₁ j₂ p hp h_eq_hyp_6426 hS
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := core_arithmetic_le_of_prime_lem_4 hp hη₁ h_eq_hyp_6426
  have hh₁ : 0 ≤ ht j₁ := div_nonneg (Height.zero_le_logHeight₁ j₁) (Nat.cast_nonneg _)
  have hh₂ : 0 ≤ ht j₂ := div_nonneg (Height.zero_le_logHeight₁ j₂) (Nat.cast_nonneg _)
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hP := core_arithmetic_le_lem_1804 hη (add_nonneg hh₁ hh₂) (by linarith) h_eq_hyp_6426 hS
  have hb₁ := prime_spectrum_abs_le_of_prime_lem hR habc (by linarith) hc j₁ j₂ hp hM
  have hb₂ := prime_spectrum_abs_le_of_prime_lem hR habc (by linarith) hc j₂ j₁ hp hM
  rw [abelian_heights_eq_lem_696] at hb₂
  exact core_arithmetic_prop_lem_3590 hκ₁ hκ hc hL hh₁ hh₂ hP (prime_spectrum_abs_le_lem_2 j₁ hM)
    (prime_spectrum_abs_le_lem_2 j₂ hM) hb₁ hb₂

private lemma discr_finrank_abs_le_lem_16 (F : Type) [Field F] [NumberField F] :
    1 ≤ finrank ℚ F ∧ (1 : ℝ) ≤ |(discr F : ℝ)| := by
  refine ⟨Module.finrank_pos, ?_⟩
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem abelian_heights_eq_lem_2110 : IsPrimeSpectrumEqPred6 := by
  intro hH hS h_step_hyp_39358 F _ _ κ c hκ₁ hκ hc habc W σ p hΔ abs_eq_lem_1044 hp hp'
  by_contra h_eq_hyp_6070
  obtain ⟨hd, hD⟩ := discr_finrank_abs_le_lem_16 F
  obtain ⟨-, h_step_hyp_54196, hM2, h_eq_hyp_6426⟩ := core_arithmetic_le_lem_4856 hd hD hκ₁ hκ hc hp'
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h_eq_hyp_7622 := hH F κ c hκ₁ hκ hc habc (jInv W) p hp h_eq_hyp_6426
    (hS F W σ p _ hΔ abs_eq_lem_1044 hp h_step_hyp_54196 hM hM2 h_eq_hyp_6070)
  have hh : 0 ≤ ht (jInv W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hL : 0 ≤ log p := log_natCast_nonneg p
  have h2 : 100 * (1 + c) * log p / (1 - 5 * κ / 6) ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6) :=
    div_le_div_of_nonneg_right (by nlinarith) hη.le
  exact abelian_heights_le_of_prime_lem_14 hd hD hκ₁ hκ hc hh hp hp' (by linarith) (h_step_hyp_39358 F W σ p hΔ abs_eq_lem_1044 hp h_eq_hyp_6070)

theorem abelian_heights_eq_lem_1516 : IsCoreArithmeticEqPred1502 := by
  intro val_fld_6034 h_step_hyp_51402 h_le_hyp_1434 h_le_hyp_12056 h_step_hyp_54716 h_step_hyp_42678 F _ _ κ c hκ₁ hκ hc habc W₁ W₂ p hΔ₁ h_ne_zero_hyp_408 hp hp' hcong
  obtain ⟨hd, hD⟩ := discr_finrank_abs_le_lem_16 F
  obtain ⟨h_le_hyp_8662, h_step_hyp_54196, hM2, h_eq_hyp_6426⟩ := core_arithmetic_le_lem_4856 hd hD hκ₁ hκ hc hp'
  by_cases hnl : IsAbelianHeightsEqZeroPred6 W₁ W₂
  · exfalso
    have hη : 0 < 1 - 5 * κ / 6 := by linarith
    have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have h_eq_hyp_7622 := h_le_hyp_12056 F κ c hκ₁ hκ hc habc (jInv W₁) (jInv W₂) p hp h_eq_hyp_6426
      (h_le_hyp_1434 F W₁ W₂ p _ hΔ₁ h_ne_zero_hyp_408 hnl hp h_step_hyp_54196 hM hM2 hcong)
    have hh₁ : 0 ≤ ht (jInv W₁) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hh₂ : 0 ≤ ht (jInv W₂) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    exact abelian_heights_le_of_prime_lem_14 hd hD hκ₁ hκ hc (add_nonneg hh₁ hh₂) hp hp' (by linarith)
      (h_step_hyp_51402 F W₁ W₂ p _ hΔ₁ h_ne_zero_hyp_408 hnl hp hcong rfl)
  · exact h_step_hyp_42678 F W₁ W₂ hΔ₁ h_ne_zero_hyp_408 (h_step_hyp_54716 F W₁ W₂ p hΔ₁ h_ne_zero_hyp_408 hp h_le_hyp_8662 hcong hnl fun abs_eq_lem_1044 ↦
      val_fld_6034 F κ c hκ₁ hκ hc habc W₁ (Classical.arbitrary _) p hΔ₁ (abs_eq_lem_1044 _) hp hp')

end Corollaries
