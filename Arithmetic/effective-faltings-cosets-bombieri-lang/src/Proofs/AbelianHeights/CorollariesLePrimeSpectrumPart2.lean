module
public import Proofs.ArtinGalois.CorollariesFieldCoeffSum4
public import Proofs.WittSubspace.CorollariesFinrankLt70
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart10
public import Proofs.WittSubspace.CorollariesInfPlaceProd
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumAbsPart4
public import Proofs.ArtinGalois.CorollariesFinrankNatDegPart2

@[expose] public section

namespace Corollaries

open NumberField IsDedekindDomain Module Polynomial AbcStatement

variable {F : Type} [Field F] [NumberField F]

private theorem val_le_of_prime_spectrum_lem_26 (v : HeightOneSpectrum (𝓞 F)) {e : F}
    (he : IsIntegral ℤ e) : v.valuation F e ≤ 1 :=
  v.valuation_le_one (K := F) (⟨e, he⟩ : 𝓞 F)

private theorem val_le_of_prime_spectrum_lem_28 {S : Finset (HeightOneSpectrum (𝓞 F))} {m : ℕ}
    {z : F} (h : AbelianHeightsNs528 S m z) {v : HeightOneSpectrum (𝓞 F)} (core_arithmetic_eq_lem_15176 : v ∉ S)
    (hz : v.valuation F z < 1) : v.valuation F z ≤ WithZero.exp (-(m : ℤ)) := by
  obtain ⟨w, hw0, hw⟩ := h v core_arithmetic_eq_lem_15176
  have hvw : v.valuation F w ≠ 0 := (Valuation.ne_zero_iff _).mpr hw0
  have hz' : v.valuation F z = v.valuation F w ^ m := by
    rw [map_div₀, map_pow] at hw
    exact (div_eq_one_iff_eq (pow_ne_zero _ hvw)).mp hw
  rw [hz'] at hz ⊢
  have hlt : v.valuation F w < 1 := by
    by_contra IsSumExistsPred28
    rw [not_lt] at IsSumExistsPred28
    exact absurd hz (not_lt.mpr (one_le_pow_of_one_le' IsSumExistsPred28 m))
  have hle : v.valuation F w ≤ WithZero.exp (-1) := by
    rw [← WithZero.exp_log hvw] at hlt ⊢
    rw [WithZero.exp_lt_one_iff] at hlt
    rw [WithZero.exp_le_exp]
    omega
  calc v.valuation F w ^ m ≤ WithZero.exp (-1) ^ m := pow_le_pow_left' hle m
    _ = WithZero.exp (-(m : ℤ)) := by
      rw [← WithZero.exp_nsmul]
      congr 1
      simp

theorem abelian_heights_eq_lem_2366 : IsAbsEqPred36 := by
  classical
  intro d A hA F _ _ hd S m e₁ e₂ x hm he₁ he₂ he hx hx₁ hx₂ hp₁ hp₂
  set δ := e₂ - e₁ with hδ
  have prop_fld_1244 : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  set ξ := (x - e₁) / δ with hξ
  have h_ne_zero_hyp_416 : ξ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hx₁) prop_fld_1244
  have h_step_hyp_29760 : ξ - 1 = (x - e₂) / δ := by
    rw [hξ, div_sub_one prop_fld_1244, hδ]
    ring
  have h_eq_hyp_4992 : ξ ≠ 1 := by
    intro h
    have : (x - e₂) / δ = 0 := by rw [← h_step_hyp_29760, h, sub_self]
    exact div_ne_zero (sub_ne_zero.mpr hx₂) prop_fld_1244 this
  have h_step_hyp_49748 : x = e₁ + ξ * δ := by
    rw [hξ, div_mul_cancel₀ _ prop_fld_1244]
    ring
  set T := S ∪ primeSpectrumFinPlaceValDef δ with hT
  have h_le_hyp_8316 : ∀ v ∉ T, v.valuation F δ = 1 := by
    intro v core_arithmetic_eq_lem_15176
    simp only [hT, Finset.mem_union, not_or] at core_arithmetic_eq_lem_15176
    by_contra h
    exact core_arithmetic_eq_lem_15176.2 ((val_iff_of_prime_spectrum_lem_14 prop_fld_1244).mpr h)
  have hST : ∀ v ∉ T, v ∉ S := fun v core_arithmetic_eq_lem_15176 h_mem_hyp_2832 => core_arithmetic_eq_lem_15176 (Finset.mem_union_left _ h_mem_hyp_2832)
  have hsub : ∀ v ∉ T, ∀ e : F, IsIntegral ℤ e → v.valuation F (x - e) ≤ 1 := by
    intro v core_arithmetic_eq_lem_15176 e matrix_linear_eq_zero_lem_1192
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (hx v (hST v core_arithmetic_eq_lem_15176)) (val_le_of_prime_spectrum_lem_26 v matrix_linear_eq_zero_lem_1192))
  have h_step_hyp_36898 : ∀ v ∉ T, v.valuation F ξ = v.valuation F (x - e₁) := by
    intro v core_arithmetic_eq_lem_15176
    rw [hξ, map_div₀, h_le_hyp_8316 v core_arithmetic_eq_lem_15176, div_one]
  have h_val_hyp_320 : ∀ v ∉ T, v.valuation F (ξ - 1) = v.valuation F (x - e₂) := by
    intro v core_arithmetic_eq_lem_15176
    rw [h_step_hyp_29760, map_div₀, h_le_hyp_8316 v core_arithmetic_eq_lem_15176, div_one]
  have hm0 : 0 < m := by omega
  set r : ℕ := ⌈ht ξ⌉₊ + 1 with hr
  have hr0 : 0 < r := Nat.succ_pos _
  have h_step_hyp_15220 := abelian_heights_le_of_prime_spectrum_val_lem_26 h_ne_zero_hyp_416 h_eq_hyp_4992 T m m r hm0 hm0 hr0
    (fun v core_arithmetic_eq_lem_15176 h => by
      rw [h_step_hyp_36898 v core_arithmetic_eq_lem_15176] at h ⊢
      exact val_le_of_prime_spectrum_lem_28 hp₁ (hST v core_arithmetic_eq_lem_15176) h)
    (fun v core_arithmetic_eq_lem_15176 h => by
      rw [h_step_hyp_36898 v core_arithmetic_eq_lem_15176] at h
      exact absurd (hsub v core_arithmetic_eq_lem_15176 e₁ he₁) (not_le.mpr h))
    (fun v core_arithmetic_eq_lem_15176 h => by
      rw [h_val_hyp_320 v core_arithmetic_eq_lem_15176] at h ⊢
      exact val_le_of_prime_spectrum_lem_28 hp₂ (hST v core_arithmetic_eq_lem_15176) h)
  have h_eq_hyp_5964 := log_height_le_lem_88 ξ
  have h_eq_hyp_8698 := log_height_le_lem_88 e₁
  have h_eq_hyp_7152 := log_height_le_lem_88 e₂
  have h_step_hyp_48054 := prime_spectrum_log_le_lem_4 S
  have h_ne_zero_hyp_608 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have val_fld_1682 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have prop_fld_212 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hr1 : ht ξ / r ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hr0), hr]
    push_cast
    linarith [Nat.le_ceil (ht ξ)]
  have h_le_hyp_9818 : ht ξ / m ≤ ht ξ / 3 := div_le_div_of_nonneg_left h_eq_hyp_5964 (by norm_num) prop_fld_212
  have h_step_hyp_55840 : ht (ξ - 1) ≤ ht ξ + Real.log 2 := by
    simpa using abelian_heights_le_lem_870 ξ 1
  have h_step_hyp_25294 : ht (ξ - 1) / m ≤ (ht ξ + Real.log 2) / 3 := by
    calc ht (ξ - 1) / m ≤ (ht ξ + Real.log 2) / m := by gcongr
      _ ≤ (ht ξ + Real.log 2) / 3 := div_le_div_of_nonneg_left (by linarith) (by norm_num) prop_fld_212
  have h_le_hyp_12518 : ht δ ≤ ht e₂ + ht e₁ + Real.log 2 := abelian_heights_le_lem_870 e₂ e₁
  have h_le_hyp_6890 : primeSpectrumIdealNormIdealDef_10 T ≤ primeSpectrumIdealNormIdealDef_10 S + 2 * ht δ :=
    le_trans (witt_subspace_le_of_prime_spectrum_lem _ _) (by linarith [abs_le_lem_1994 δ])
  have habc := hA F hd ξ h_ne_zero_hyp_416 h_eq_hyp_4992
  have hxh : ht x ≤ ht e₁ + ht ξ + ht δ + Real.log 2 := by
    rw [h_step_hyp_49748]
    linarith [log_le_lem_156 e₁ (ξ * δ), log_height_le_lem_132 ξ δ]
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hA' : A * (1 + Real.log |(discr F : ℝ)|) ≤ |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have h_abs_lt_hyp := abs_nonneg A
  nlinarith [mul_nonneg h_abs_lt_hyp h_eq_hyp_8698, mul_nonneg h_abs_lt_hyp h_eq_hyp_7152, mul_nonneg h_abs_lt_hyp h_step_hyp_48054,
    mul_nonneg h_abs_lt_hyp hD]

end Corollaries
