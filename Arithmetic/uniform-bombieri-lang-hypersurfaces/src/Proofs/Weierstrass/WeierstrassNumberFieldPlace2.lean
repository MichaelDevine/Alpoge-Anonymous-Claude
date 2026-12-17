module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.Weierstrass.WeierstrassNumberFieldPlace3
public import Proofs.NumberField.NumberFieldPlaceFinrankLt5
public import Proofs.General.Log11

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 AuxNs3019 NumberField Real Module

theorem of_weierstrass_number_field_lem_9 (h_step_36433 : weierstrassNumberFieldFinrankDef_25) (h_step_47409 : numberFieldFinrankLogDef_16)
    (h_step_11312 : weierstrassNumberFieldRingHomDef_2) (h_step_44460 : numberFieldPrimeLogDef_2) (h_step_39660 : weierstrassNumberFieldFinrankDef_5 (10 ^ 700) 120)
    (h_step_44574 : ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
      5 ≤ p → weierstrassDef_14 W p →
        ¬ weierstrassMatrixZmodDef_4 W p ∧ finrankIdealLogDef_4 (aux_sym_4971 W) ≤ 2 / (p + 1) * ht (aux_sym_4971 W) + 80)
    {A B : ℕ → ℕ} (h_step_9851 : Monotone A) (hA : ∀ d, 10 ^ 30 * d ^ 7 ≤ A d ∧ aux_sym_6738 d (1 / 6) (A d))
    (hB : weierstrassNumberFieldFinrankDef_71 B) {K : Type} [Field K] [NumberField K] (V : WeierstrassCurve K) (p d : ℕ)
    (hV : weierstrassIntermediateFieldNumberFieldDef V p) (hp : p.Prime) (h_step_2288 : finrank ℚ K ≤ d)
    (hpd : 1000 * B (60 * d ^ 2) + A d ^ 600 < p) : False := by
  obtain ⟨hΔ, h_step_35176, -, h_step_37587⟩ := id hV
  have h_step_5996 : 1 ≤ finrank ℚ K := Module.finrank_pos
  have aux_sym_1538 : 1 ≤ d := le_trans h_step_5996 h_step_2288
  have hA1 := (hA d).1
  have h_step_33361 : 1 ≤ d ^ 7 := Nat.one_le_pow _ _ aux_sym_1538
  have h_step_4652 : 10 ^ 30 ≤ A d := le_trans (Nat.le_mul_of_pos_right _ h_step_33361) hA1
  have h_step_51935 : 0 < A d := lt_of_lt_of_le (by norm_num) h_step_4652
  have h_step_47505 : A d ≤ A d ^ 2 := Nat.le_self_pow (by norm_num) _
  have hA2 : A d ^ 2 ≤ A d ^ 600 := pow_le_pow_right₀ h_step_51935 (by norm_num)
  have h_step_2647 : 10 ^ 30 < p := by omega
  have aux_sym_8215 : 5 ≤ p := by omega
  have h_step_54108 : 1000 ≤ p := by omega
  have h_step_49436 : 288 ^ 2 ≤ p := by omega
  have h_step_15891 : 10 ^ 40 ≤ p := by
    have h_step_14821 : (10 ^ 30) ^ 2 ≤ A d ^ 2 := Nat.pow_le_pow_left h_step_4652 2
    have : 10 ^ 40 ≤ (10 ^ 30) ^ 2 := by norm_num
    omega
  have h_step_15161 : 6 * d < p := by
    have : d ≤ d ^ 7 := Nat.le_self_pow (by norm_num) _
    omega
  have h_step_21788 : 1000 * B (60 * d ^ 2) < p := by omega
  have h_step_912 : (1 : ℝ) ≤ d := by exact_mod_cast aux_sym_1538
  have h_step_25218 : (10 : ℝ) ^ 30 * (d : ℝ) ^ 7 ≤ (A d : ℝ) := by exact_mod_cast hA1
  have h_step_33318 : (10 : ℝ) ^ 30 ≤ (A d : ℝ) := by exact_mod_cast h_step_4652
  have h_step_22828 : (A d : ℝ) ^ 600 < (p : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.le_add_left _ _) hpd)
  obtain ⟨-, h_step_28299, -, h_step_34892⟩ := log_le_lem_27 h_step_912 h_step_25218 h_step_22828
  have h_step_46413 : 0 ≤ log (p : ℝ) := le_trans zero_le_one h_step_28299
  obtain ⟨h_step_31221, h_step_52772⟩ := h_step_44574 K V p hΔ hp aux_sym_8215 h_step_37587
  have h_step_5122 := h_step_36433 B hB K V p d hV hp h_step_2288 h_step_15891 h_step_15161 h_step_21788
  have hh : 0 ≤ ht (aux_sym_4971 V) := aux_sym_6339 _
  have hD1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
    exact_mod_cast this
  have hD0 : 0 ≤ log |(discr K : ℝ)| := log_nonneg hD1
  have h_step_12408 : 0 ≤ log (aux_sym_9553 (discr K).natAbs : ℝ) := by
    apply log_nonneg
    have : 0 < aux_sym_9553 (discr K).natAbs :=
      Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
    exact_mod_cast this
  have h_step_7782 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast h_step_5996
  have h_step_52651 : (finrank ℚ K : ℝ) ≤ d := by exact_mod_cast h_step_2288
  have hdisc : log |(discr K : ℝ)| ≤
      d * log (aux_sym_9553 (discr K).natAbs) + (d : ℝ) ^ 2 * log d := by
    refine le_trans (h_step_47409 K) (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right h_step_52651 h_step_12408
    · exact mul_le_mul (pow_le_pow_left₀ (by linarith) h_step_52651 2)
        (log_le_log (by linarith) h_step_52651) (log_nonneg h_step_7782) (by positivity)
  set c : ℝ := (A (finrank ℚ K) : ℝ) * (1 + log |(discr K : ℝ)|) with hc
  have hc0 : 0 ≤ c := by positivity
  have habc : numberFieldDef_207 K (7 / 6) c := by
    have h := log_of_number_field_finrank_lem (hA (finrank ℚ K)).2
    rw [show (1 + 1 / 6 : ℝ) = 7 / 6 by norm_num] at h
    exact h
  let σ : K →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace K)).embedding
  have h_step_41736 := h_step_11312 K V σ p 288 hΔ (h_step_35176 σ) hp h_step_54108 (by norm_num) h_step_49436 h_step_31221
  have hη : (1 - 5 * (7 / 6 : ℝ) / 6) = 1 / 36 := by norm_num
  have hceil : ⌈(8 : ℝ) / (1 - 5 * (7 / 6 : ℝ) / 6)⌉₊ = 288 := by
    rw [hη]
    norm_num
  have h_step_51285 : (10 : ℝ) ^ 40 * (log (p : ℝ) ^ 3 + 1) ≤
      (1 - 5 * (7 / 6 : ℝ) / 6) * (p : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hη]
    have h_step_31156 : (72 : ℝ) ≤ (A d : ℝ) ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_33318 2)
    have aux_sym_7299 : log (p : ℝ) ^ 3 ≤ log (p : ℝ) ^ 4 := pow_le_pow_right₀ h_step_28299 (by norm_num)
    have aux_sym_9303 : 1 ≤ log (p : ℝ) ^ 4 := one_le_pow₀ h_step_28299
    have hX : 0 ≤ (10 : ℝ) ^ 40 * log (p : ℝ) ^ 4 := by positivity
    have h_step_9661 := mul_le_mul_of_nonneg_right h_step_31156 hX
    nlinarith
  have h_step_33647 := h_step_44460 K (7 / 6) c (by norm_num) (by norm_num) hc0 habc (aux_sym_4971 V) p hp h_step_51285
    (by rw [hceil]; exact h_step_41736)
  have h_step_13691 : ht (aux_sym_4971 V) + 1 ≤
      3600 * (1 + (A d : ℝ) * (1 + log |(discr K : ℝ)|)) * log (p : ℝ) := by
    rw [hη] at h_step_33647
    have hmono : (A (finrank ℚ K) : ℝ) ≤ A d := by exact_mod_cast h_step_9851 h_step_2288
    have : c ≤ (A d : ℝ) * (1 + log |(discr K : ℝ)|) :=
      mul_le_mul_of_nonneg_right hmono (by linarith)
    calc ht (aux_sym_4971 V) + 1 ≤ 100 * (1 + c) * log (p : ℝ) / (1 / 36) := h_step_33647
      _ = 3600 * (1 + c) * log (p : ℝ) := by ring
      _ ≤ _ := by gcongr
  have himage : (p : ℝ) ≤ 10 ^ 700 * ((d : ℝ) + ht (aux_sym_4971 V)) ^ 120 := by
    have h := h_step_39660 K V p hΔ h_step_35176 hp h_step_37587
    rw [Nat.cast_pow, Nat.cast_ofNat] at h
    refine le_trans h ?_
    gcongr
  exact aux_lem_13984 (p := (p : ℝ)) (A := (A d : ℝ)) (d := (d : ℝ)) h_step_912 h_step_25218 h_step_22828 hh h_step_13691
    hdisc h_step_5122 h_step_52772 himage

end AuxNs3019.AuxNs273
