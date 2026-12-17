module
public import Proofs.General.AuxLemmas1085
public import Proofs.NumberField.NumberFieldFinrankIdeal18
public import Proofs.NumberField.NumberFieldPlaceFinrankEq37
public import Proofs.NumberField.NumberFieldPlaceFinrank49
public import Proofs.NumberField.NumberFieldValuationIdealLt
public import Proofs.NumberField.NumberFieldValuationIdealEq4
public import Proofs.NumberField.NumberFieldLogLe7
public import Proofs.NumberField.NumberFieldLogLe9
public import Proofs.NumberField.NumberFieldLe6
public import Proofs.NumberField.NumberFieldLogLt2

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

theorem log_le_of_prime_lem_6 {d : ℕ} (hd : 1 ≤ d) {D κ c h : ℝ} (hD : 1 ≤ D) (hκ₁ : 1 ≤ κ)
    (hκ : κ < 6 / 5) (hc : 0 ≤ c) (hh : 0 ≤ h) {p : ℕ} (hprime : p.Prime)
    (hp : aux_sym_1300 d D κ c < p) (hH : h + 1 ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6)) :
    ¬ (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * d * auxDef_7125 d D h * (h + log p ^ 3) := by
  intro hF
  obtain ⟨-, -, -, h_step_37040⟩ := log_le_lem_628 hd hD hκ₁ hκ hc hp
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := log_le_of_prime_lem_2 hprime hη₁ h_step_37040
  have hY : 1 ≤ ((1 + c) / (1 - 5 * κ / 6)) ^ 2 :=
    one_le_pow₀ ((one_le_div hη).2 (by linarith))
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_step_49710 : (d : ℝ) ≤ (d : ℝ) ^ 6 := le_self_pow₀ hd₁ (by norm_num)
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hX' : (d : ℝ) ≤ (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by
    calc (d : ℝ) = d * 1 * 1 * 1 := by ring
      _ ≤ (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by gcongr
  have hX : 10 ^ 50 * (d : ℝ) ≤
      10 ^ 50 * (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by
    nlinarith
  have h_step_51285 := aux_le_lem_8156 hd hD hc hη hη₁ hh hL hH
  have aux_sym_3898 := log_lt_lem_20 hd hX (p := p) hp
  linarith

theorem aux_lem_31371 (hC : numberFieldLogDef_22) : numberFieldPrimeLogDef_2 := by
  intro F _ _ κ c hκ₁ hκ hc habc j p hp h_step_37040 hS
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := log_le_of_prime_lem_2 hp hη₁ h_step_37040
  have hh : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
  by_cases hj : j = 0 ∨ j = 1728
  · have hj' : ht j ≤ log 1728 := by
      rcases hj with rfl | rfl
      · simp only [ht, Height.logHeight₁_zero, zero_div]
        positivity
      · have h := aux_lem_21960 (F := F) 1728
        push_cast at h
        rw [h]
    have h_step_21241 := log_lt_lem_9
    rw [le_div_iff₀ hη]
    have h_step_256 : (ht j + 1) * (1 - 5 * κ / 6) ≤ 9 := by nlinarith
    nlinarith
  · obtain ⟨aux_sym_1391, hj₁⟩ := not_or.1 hj
    have hM : 0 < ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have hw := aux_le_lem_1792 j p ⌈8 / (1 - 5 * κ / 6)⌉₊
    have hS' := aux_le_lem_2689 hη hh (by linarith) h_step_37040 hS
    have h_step_3340 := aux_le_lem_6960 hκ₁ hκ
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
        _ ≤ 1 - 3 * (1 - 5 * κ / 6) / 5 := h_step_3340
        _ < 1 := by linarith
    have hb := hC F κ c habc (by linarith) j (6 * p) ⌈8 / (1 - 5 * κ / 6)⌉₊
      ((1 - 5 * κ / 6) / 10 ^ 4)
      aux_sym_1391 hj₁ (dvd_mul_right 6 p) (by have := hp.pos; omega) hM (hw.trans hS') hlt
    exact log_le_lem_78 hκ₁ hκ hc hL hb

private lemma log_le_of_number_field_prime_lem (hR : numberFieldLogDef_5) {F : Type} [Field F] [NumberField F]
    {κ c : ℝ} (habc : numberFieldDef_207 F κ c) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (j j' : F) {p M : ℕ}
    (hp : p.Prime) (hM : 1 ≤ M) :
    ht j ≤ κ * (log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j + numberFieldFinrankIdealDef_24 M p j j' +
      auxDef_3661 {v : HeightOneSpectrum (𝓞 F) | aux_sym_7900 v j' ≤ -(M : ℤ)} + 2 * log 1728) + c +
        log 1728 := by
  have hh : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
  have hP : 0 ≤ numberFieldFinrankIdealDef_24 M p j j' :=
    div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have hQ : 0 ≤ auxDef_3661 {v : HeightOneSpectrum (𝓞 F) | aux_sym_7900 v j' ≤ -(M : ℤ)} :=
    div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have aux_sym_10106 : 0 ≤ log ((6 * p : ℕ) : ℝ) := log_natCast_nonneg _
  have hl : 0 ≤ log (1728 : ℝ) := log_nonneg (by norm_num)
  have h_step_52482 : (0 : ℝ) ≤ 5 / 6 + 1 / (M : ℝ) := by positivity
  by_cases hj : j = 0 ∨ j = 1728
  · have hj' : ht j ≤ log 1728 := by
      rcases hj with rfl | rfl
      · simp only [ht, Height.logHeight₁_zero, zero_div]
        positivity
      · have h := aux_lem_21960 (F := F) 1728
        push_cast at h
        rw [h]
    have : 0 ≤ κ * (log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j +
        numberFieldFinrankIdealDef_24 M p j j' +
          auxDef_3661 {v : HeightOneSpectrum (𝓞 F) | aux_sym_7900 v j' ≤ -(M : ℤ)} + 2 * log 1728) := by
      have := mul_nonneg h_step_52482 hh
      positivity
    linarith
  · obtain ⟨aux_sym_1391, hj₁⟩ := not_or.1 hj
    have aux_sym_2075 := log_le_lem_177 j 1728 (by norm_num)
    push_cast at aux_sym_2075
    have hx₀ : j / 1728 ≠ 0 := div_ne_zero aux_sym_1391 (by norm_num)
    have hx₁ : j / 1728 ≠ 1 := fun h ↦ hj₁ ((div_eq_one_iff_eq (by norm_num)).1 h)
    have ha := habc (j / 1728) hx₀ hx₁
    have hr := hR F j (6 * p) M aux_sym_1391 hj₁ (dvd_mul_right 6 p) (by have := hp.pos; omega) (by omega)
    have hw := aux_le_lem_3280 j j' p M hM
    have : finrankIdealLogDef_6 (j / 1728) ≤ log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j +
        numberFieldFinrankIdealDef_24 M p j j' +
          auxDef_3661 {v : HeightOneSpectrum (𝓞 F) | aux_sym_7900 v j' ≤ -(M : ℤ)} +
          2 * log 1728 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hκ]

theorem aux_lem_12379 (hR : numberFieldLogDef_5) : numberFieldPrimeLogDef := by
  intro F _ _ κ c hκ₁ hκ hc habc j₁ j₂ p hp h_step_37040 hS
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := log_le_of_prime_lem_2 hp hη₁ h_step_37040
  have hh₁ : 0 ≤ ht j₁ := div_nonneg (Height.zero_le_logHeight₁ j₁) (Nat.cast_nonneg _)
  have hh₂ : 0 ≤ ht j₂ := div_nonneg (Height.zero_le_logHeight₁ j₂) (Nat.cast_nonneg _)
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hP := aux_le_lem_2689 hη (add_nonneg hh₁ hh₂) (by linarith) h_step_37040 hS
  have hb₁ := log_le_of_number_field_prime_lem hR habc (by linarith) hc j₁ j₂ hp hM
  have hb₂ := log_le_of_number_field_prime_lem hR habc (by linarith) hc j₂ j₁ hp hM
  rw [aux_eq_lem_3668] at hb₂
  exact log_le_lem_816 hκ₁ hκ hc hL hh₁ hh₂ hP (aux_le_lem_10265 j₁ hM)
    (aux_le_lem_10265 j₂ hM) hb₁ hb₂

private lemma finrank_le_of_number_field_lem_18 (F : Type) [Field F] [NumberField F] :
    1 ≤ finrank ℚ F ∧ (1 : ℝ) ≤ |(discr F : ℝ)| := by
  refine ⟨Module.finrank_pos, ?_⟩
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem aux_lem_21824 : auxDef_7948 := by
  intro hH hS h_step_34781 F _ _ κ c hκ₁ hκ hc habc W σ p hΔ aux_sym_7610 hp hp'
  by_contra h_step_34892
  obtain ⟨hd, hD⟩ := finrank_le_of_number_field_lem_18 F
  obtain ⟨-, h_step_40367, hM2, h_step_37040⟩ := log_le_lem_628 hd hD hκ₁ hκ hc hp'
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h_step_43670 := hH F κ c hκ₁ hκ hc habc (aux_sym_4971 W) p hp h_step_37040
    (hS F W σ p _ hΔ aux_sym_7610 hp h_step_40367 hM hM2 h_step_34892)
  have hh : 0 ≤ ht (aux_sym_4971 W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hL : 0 ≤ log p := log_natCast_nonneg p
  have h2 : 100 * (1 + c) * log p / (1 - 5 * κ / 6) ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6) :=
    div_le_div_of_nonneg_right (by nlinarith) hη.le
  exact log_le_of_prime_lem_6 hd hD hκ₁ hκ hc hh hp hp' (by linarith) (h_step_34781 F W σ p hΔ aux_sym_7610 hp h_step_34892)

theorem aux_lem_15289 : auxDef_7136 := by
  intro aux_sym_9862 h_step_45528 h_step_5293 h_step_43303 h_step_48455 h_step_37681 F _ _ κ c hκ₁ hκ hc habc W₁ W₂ p hΔ₁ h_step_12010 hp hp' hcong
  obtain ⟨hd, hD⟩ := finrank_le_of_number_field_lem_18 F
  obtain ⟨h_step_31010, h_step_40367, hM2, h_step_37040⟩ := log_le_lem_628 hd hD hκ₁ hκ hc hp'
  by_cases hnl : weierstrassRingHomComplexDef_2 W₁ W₂
  · exfalso
    have hη : 0 < 1 - 5 * κ / 6 := by linarith
    have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have h_step_43670 := h_step_43303 F κ c hκ₁ hκ hc habc (aux_sym_4971 W₁) (aux_sym_4971 W₂) p hp h_step_37040
      (h_step_5293 F W₁ W₂ p _ hΔ₁ h_step_12010 hnl hp h_step_40367 hM hM2 hcong)
    have hh₁ : 0 ≤ ht (aux_sym_4971 W₁) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hh₂ : 0 ≤ ht (aux_sym_4971 W₂) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    exact log_le_of_prime_lem_6 hd hD hκ₁ hκ hc (add_nonneg hh₁ hh₂) hp hp' (by linarith)
      (h_step_45528 F W₁ W₂ p _ hΔ₁ h_step_12010 hnl hp hcong rfl)
  · exact h_step_37681 F W₁ W₂ hΔ₁ h_step_12010 (h_step_48455 F W₁ W₂ p hΔ₁ h_step_12010 hp h_step_31010 hcong hnl fun aux_sym_7610 ↦
      aux_sym_9862 F κ c hκ₁ hκ hc habc W₁ (Classical.arbitrary _) p hΔ₁ (aux_sym_7610 _) hp hp')

end AuxNs3019
