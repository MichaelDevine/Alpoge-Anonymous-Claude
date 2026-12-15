module
public import Proofs.ArtinGalois.CorollariesFinrankPrimeStruct18
public import Proofs.AbelianHeights.AbelianHeightsNs426AbelianHeightsLe

@[expose] public section

namespace Corollaries

open AbcStatement NumberField Real Module Height

private theorem log_height_finrank_le_lem_52 (F : Type) [Field F] [NumberField F] :
    logHeight₁ (2 : F) ≤ finrank ℚ F * log 2 := by
  have h := logHeight₁_add_le (1 : F) 1
  rw [totalWeight_eq_finrank, one_add_one_eq_two] at h
  simpa using h

private theorem log_height_finrank_le_lem_20 (F : Type) [Field F] [NumberField F] :
    logHeight₁ (3 : F) ≤ 2 * (finrank ℚ F * log 2) := by
  have h := logHeight₁_add_le (2 : F) 1
  rw [totalWeight_eq_finrank, show (2 : F) + 1 = 3 by norm_num] at h
  have h2 := log_height_finrank_le_lem_52 F
  simp only [logHeight₁_one, add_zero] at h
  linarith

private theorem log_height_finrank_le_lem_40 (F : Type) [Field F] [NumberField F] :
    logHeight₁ (1728 : F) ≤ 12 * (finrank ℚ F * log 2) := by
  have h := logHeight₁_mul_le ((2 : F) ^ 6) ((3 : F) ^ 3)
  rw [show (2 : F) ^ 6 * 3 ^ 3 = 1728 by norm_num, logHeight₁_pow, logHeight₁_pow] at h
  have h2 := log_height_finrank_le_lem_52 F
  have h3 := log_height_finrank_le_lem_20 F
  push_cast at h
  linarith

private theorem abelian_heights_le_lem_384 {F : Type} [Field F] [NumberField F] (x : F) :
    ht x ≤ ht (x / 1728) + 9 := by
  have coeff_ne_zero_of_val_lem : (1728 : F) ≠ 0 := by norm_num
  have h := logHeight₁_mul_le (x / 1728) 1728
  rw [div_mul_cancel₀ x coeff_ne_zero_of_val_lem] at h
  have h1 := log_height_finrank_le_lem_40 F
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hl := Real.log_two_lt_d9
  unfold ht
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  nlinarith

private theorem abelian_heights_le_lem_1020 {F : Type} [Field F] [NumberField F] (x : F)
    (hx : x / 1728 = 0 ∨ x / 1728 = 1) : ht x ≤ 9 := by
  have h := abelian_heights_le_lem_384 x
  rcases hx with hx | hx <;> rw [hx] at h <;> simpa [ht] using h

private theorem abelian_heights_le_of_log_lem_10 (c γ : ℕ) (x : ℝ) (hx : 1 ≤ x)
    (h : x ≤ c * 2 ^ γ * log x ^ (21 * γ)) :
    x ≤ ((c : ℝ) * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 := by
  rcases Nat.eq_zero_or_pos γ with hγ | hγ
  · subst hγ
    simp only [pow_zero, mul_one, Nat.mul_zero] at h ⊢
    nlinarith
  have hn : (0 : ℝ) < 42 * γ := by positivity
  have h_log_le_hyp_998 : 0 ≤ log x := Real.log_nonneg hx
  have diff_on_diff_exists_lem_8 : log x ≤ 42 * γ * x ^ (1 / (42 * γ : ℝ)) := by
    have := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x)
      (by positivity : (0 : ℝ) < 1 / (42 * γ))
    rwa [div_div_eq_mul_div, div_one, mul_comm] at this
  have log_height_finrank_eq_zero_of_mvpoly_poly_lem : (x ^ (1 / (42 * γ : ℝ))) ^ (21 * γ) = √x := by
    rw [← Real.rpow_mul_natCast (by linarith), Real.sqrt_eq_rpow]
    congr 1
    push_cast
    field_simp
    ring
  have deriv_coeff_nat_deg_le_lem_6 : log x ^ (21 * γ) ≤ (42 * γ : ℝ) ^ (21 * γ) * √x := by
    calc log x ^ (21 * γ) ≤ (42 * γ * x ^ (1 / (42 * γ : ℝ))) ^ (21 * γ) := by gcongr
      _ = (42 * γ : ℝ) ^ (21 * γ) * √x := by rw [mul_pow, log_height_finrank_eq_zero_of_mvpoly_poly_lem]
  set K : ℝ := c * 2 ^ γ * (42 * γ) ^ (21 * γ) with hK
  have hxK : x ≤ K * √x := by
    calc x ≤ c * 2 ^ γ * log x ^ (21 * γ) := h
      _ ≤ c * 2 ^ γ * ((42 * γ : ℝ) ^ (21 * γ) * √x) := by gcongr
      _ = K * √x := by rw [hK]; ring
  have hs : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hsq : √x * √x = x := Real.mul_self_sqrt (by linarith)
  have hsK : √x ≤ K := by nlinarith
  calc x = √x ^ 2 := by rw [sq, hsq]
    _ ≤ K ^ 2 := by gcongr


private theorem discr_abs_le_of_finrank_prime_lem (hS : FinrankPrimeStruct4) (c γ d : ℕ) (A : ℝ)
    (hE : FinrankPrimeStruct2 c γ) (hA : ArtinGaloisNs1958 d (1 / 100) A) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0) (h_step_hyp_39844 : IsAbelianHeightsExistsPred52 W)
    (hp : p.Prime) (hT : abelianHeightsDef_344 ≤ p) (core_arithmetic_prop_of_abs_lem_6 : 720 * finrank ℚ F < p)
    (h_eq_hyp_6070 : ¬ IsMatrixZmodExistsPred4 W p) :
    (p : ℝ) ≤ ((c : ℝ) * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
      c * (2 * (d + 100 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ := by
  obtain ⟨B, h_step_hyp_21066⟩ : ∃ B : ℝ, |A| * (1 + log |(discr F : ℝ)|) = B := ⟨_, rfl⟩
  have hD : 0 ≤ log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hB0 : 0 ≤ B := by rw [← h_step_hyp_21066]; positivity
  have hAB : A * (1 + log |(discr F : ℝ)|) ≤ B := by
    rw [← h_step_hyp_21066]; exact mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  rw [mul_assoc 100 |A|, h_step_hyp_21066]
  have hK0 : 0 ≤ ((c : ℝ) * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 := sq_nonneg _
  have h_le_hyp_4022 : 0 ≤ (c : ℝ) * (2 * (d + 100 * B)) ^ γ := by positivity
  have h_step_hyp_57186 := hS F W p hΔ hp hT core_arithmetic_prop_of_abs_lem_6 h_eq_hyp_6070
  clear hT hS
  have hF : 0 < finrank ℚ F := Module.finrank_pos
  have h_le_hyp_6836 : (8 : ℝ) ≤ p := by exact_mod_cast (by omega : 8 ≤ p)
  have hL : 2 ≤ log p := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    calc exp 2 = exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 2 := by gcongr
      _ ≤ 8 := by norm_num
      _ ≤ p := h_le_hyp_6836
  have val_fld_1586 : 16 ≤ log p ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hL 4]
  have h_eq_hyp_3480 : 2 ^ 17 * log p ^ 4 ≤ log p ^ 21 := by
    rw [show log p ^ 21 = log p ^ 17 * log p ^ 4 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL 17) (by positivity)
  have hh : ht (jInv W) ≤ log p ^ 21 + 100 * B := by
    rcases h_step_hyp_57186 with h | h
    · linarith
    · by_cases hx : jInv W / 1728 = 0 ∨ jInv W / 1728 = 1
      · have := abelian_heights_le_lem_1020 (jInv W) hx
        linarith
      · push Not at hx
        have h_le_hyp_8720 := hA F hd (jInv W / 1728) hx.1 hx.2
        have log_height_le_lem_26 := abelian_heights_le_lem_384 (jInv W)
        linarith
  have infPlaceFinPlaceDiscrDef : 0 ≤ ht (jInv W) := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_eq_hyp_8520 := hE F W p hΔ h_step_hyp_39844 hp h_eq_hyp_6070
  rw [hd] at h_eq_hyp_8520
  have hsum : (d : ℝ) + ht (jInv W) ≤ 2 * max ((d : ℝ) + 100 * B) (log p ^ 21) := by
    linarith [le_max_left ((d : ℝ) + 100 * B) (log p ^ 21),
      le_max_right ((d : ℝ) + 100 * B) (log p ^ 21)]
  have deriv_coeff_nat_deg_le_lem_6 : (p : ℝ) ≤ c * (2 * max ((d : ℝ) + 100 * B) (log p ^ 21)) ^ γ :=
    h_eq_hyp_8520.trans (by gcongr)
  rcases le_total (log p ^ 21) ((d : ℝ) + 100 * B) with hMN | hMN
  · rw [max_eq_left hMN] at deriv_coeff_nat_deg_le_lem_6
    linarith
  · rw [max_eq_right hMN, mul_pow, ← pow_mul, mul_comm 21 γ] at deriv_coeff_nat_deg_le_lem_6
    have h2 : (p : ℝ) ≤ c * 2 ^ γ * log p ^ (21 * γ) := by rw [mul_comm 21 γ]; linarith
    have := abelian_heights_le_of_log_lem_10 c γ p (by linarith) h2
    linarith

private theorem abelian_heights_le_lem_582 : 20 ≤ abelianHeightsDef_732 := by
  have h : AbelianHeightsNs426.abelianHeightsDef_180 3 ≤ abelianHeightsDef_732 := by
    rw [AbelianHeightsNs426.abelian_heights_le_lem_694]
    exact AbelianHeightsNs426.prime_le_lem_72 (by norm_num)
  have h3 : AbelianHeightsNs426.abelianHeightsDef_180 3 = 256 := by norm_num [AbelianHeightsNs426.abelianHeightsDef_180]
  rw [h3] at h
  exact le_trans (by norm_num) h

private theorem log_abs_le_lem_130 (n : ℕ) (hn : 1 ≤ n) : log n ≤ Nat.log 2 n + 1 := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : log n < (Nat.log 2 n + 1 : ℕ) * log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log core_arithmetic_le_lem_1142 (by exact_mod_cast hlt)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_lt_d9
  have h_ne_zero_hyp_608 : 0 < log 2 := Real.log_pos (by norm_num)
  push_cast at h1
  have : ((Nat.log 2 n : ℝ) + 1) * log 2 ≤ (Nat.log 2 n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ Nat.log 2 n + 1 := by positivity
    nlinarith
  linarith

private theorem abelian_heights_le_lem_502 (c γ d A D : ℕ) (hc : 360 ≤ c) (hγ : 1 ≤ γ) :
    720 * d ≤ c * (2 * (d + 100 * A * (2 + Nat.log 2 D))) ^ γ := by
  set x := 2 * (d + 100 * A * (2 + Nat.log 2 D))
  have hx : 2 * d ≤ x := by omega
  rcases Nat.eq_zero_or_pos x with h0 | hpos
  · have : d = 0 := by omega
    simp [this]
  have h_mem_hyp_1456 : x ≤ x ^ γ := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ γ := Nat.pow_le_pow_right hpos hγ
  calc 720 * d = 360 * (2 * d) := by ring
    _ ≤ c * x ^ γ := Nat.mul_le_mul hc (hx.trans h_mem_hyp_1456)

private theorem discr_finrank_le_of_prime_lem_2 (hS : FinrankPrimeStruct4) (c γ : ℕ)
    (A : ℕ → ℕ) (hc : 360 ≤ c) (hγ : 1 ≤ γ) (hE : FinrankPrimeStruct2 c γ)
    (hA : ∀ d, ArtinGaloisNs1958 d (1 / 100) (A d)) (F : Type) [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0) (h_step_hyp_39844 : IsAbelianHeightsExistsPred52 W) (hp : p.Prime)
    (h_eq_hyp_6070 : ¬ IsMatrixZmodExistsPred4 W p) :
    p ≤ linearRecurrenceDef_70 c γ (finrank ℚ F) (A (finrank ℚ F)) (discr F).natAbs := by
  set d := finrank ℚ F with hd
  set D := (discr F).natAbs with h_step_hyp_8568
  have hlast := abelian_heights_le_lem_502 c γ d (A d) D hc hγ
  have h_card_hyp_30 : abelianHeightsDef_344 ≤ abelianHeightsDef_732 := AbelianHeightsNs426.abelian_heights_le_lem_272
  unfold linearRecurrenceDef_70
  generalize abelianHeightsDef_732 = T at h_card_hyp_30 ⊢
  by_cases h_eq_hyp_6426 : abelianHeightsDef_344 ≤ p ∧ 720 * d < p
  swap
  · rw [not_and_or] at h_eq_hyp_6426
    rcases h_eq_hyp_6426 with h | h
    · omega
    · push Not at h
      omega
  obtain ⟨hT, core_arithmetic_prop_of_abs_lem_6⟩ := h_eq_hyp_6426
  have h_eq_hyp_6764 := discr_abs_le_of_finrank_prime_lem hS c γ d (A d) hE (hA d) F hd.symm W p hΔ h_step_hyp_39844 hp hT core_arithmetic_prop_of_abs_lem_6 h_eq_hyp_6070
  clear hT h_card_hyp_30
  have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (by simpa [h_step_hyp_8568] using discr_ne_zero F)
  have h_discr_abs_le_hyp_4 : |(discr F : ℝ)| = (D : ℝ) := by
    rw [h_step_hyp_8568, Nat.cast_natAbs, Int.cast_abs]
  have diff_on_diff_exists_lem_8 := log_abs_le_lem_130 D hD1
  rw [h_discr_abs_le_hyp_4, abs_of_nonneg (Nat.cast_nonneg _)] at h_eq_hyp_6764
  have hmono : (c : ℝ) * (2 * (d + 100 * (A d : ℝ) * (1 + log D))) ^ γ ≤
      c * (2 * (d + 100 * (A d : ℝ) * (2 + Nat.log 2 D))) ^ γ := by
    have h1 : 0 ≤ 1 + log (D : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hD1))
    gcongr _ * (2 * (_ + _ * ?_)) ^ _
    linarith
  have hcast : (p : ℝ) ≤ ((T + 120 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
      c * (2 * (d + 100 * A d * (2 + Nat.log 2 D))) ^ γ : ℕ) : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ T + 120 * d + 1 := by positivity
    linarith
  exact_mod_cast hcast

public theorem abelian_heights_eq_lem_80 : IsArtinGaloisLePred48 := by
  intro hS h_le_hyp_8558 c γ A hc hγ hE hA
  have h_eq_hyp_1326 : DiscrFinrankPrimeStruct8 (fun d D => linearRecurrenceDef_70 c γ d (A d) D) := by
    intro F _ _ W p hΔ h_step_hyp_39844 hp hlt hdisc
    have h_le_hyp_11598 : 20 ≤ p := by
      have : 20 ≤ linearRecurrenceDef_70 c γ (finrank ℚ F) (A (finrank ℚ F)) (discr F).natAbs := by
        have h3 := abelian_heights_le_lem_582
        unfold linearRecurrenceDef_70
        generalize abelianHeightsDef_732 = T at h3 ⊢
        omega
      exact le_of_lt (lt_of_le_of_lt this hlt)
    refine h_le_hyp_8558 F W p hΔ hp h_le_hyp_11598 hdisc ?_
    by_contra h_eq_hyp_6070
    have := discr_finrank_le_of_prime_lem_2 hS c γ A hc hγ hE hA F W p hΔ h_step_hyp_39844 hp h_eq_hyp_6070
    exact absurd hlt (not_lt.mpr this)
  refine ⟨h_eq_hyp_1326, ?_⟩
  intro W p hΔ h_step_hyp_39844 hp hlt
  have hd : finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hD : (discr ℚ).natAbs = 1 := by rw [discr_rat]; rfl
  refine h_eq_hyp_1326 ℚ W p hΔ h_step_hyp_39844 hp (by simpa [hd, hD] using hlt) ?_
  rw [discr_rat]
  intro h
  have := Int.eq_one_of_dvd_one (by positivity) h
  exact hp.one_lt.ne' (by exact_mod_cast this)

end Corollaries
