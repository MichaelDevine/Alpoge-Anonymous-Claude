module
public import Proofs.AbelianHeights.CorollariesAbelianHeights732
import Proofs.WittSubspace.WittSubspaceNs564Eq60

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module Corollaries.WittSubspaceNs564

section CoreArithmeticNs2430

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem artin_galois_eq_lem_9728 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) :
    jInv W - 1728 = W.c₆ ^ 2 / W.Δ := by
  rw [jInv, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
  linear_combination -W.c_relation

private theorem abelian_heights_le_lem_444 {p : ℕ} (h5 : 5 ≤ p) :
    log 6 ≤ 2 * log p ∧ log 1728 ≤ 5 * log p ∧ log 2 ≤ log p ∧ 0 ≤ log p := by
  have hp : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have hp0 : (0 : ℝ) < p := by linarith
  refine ⟨?_, ?_, ?_, Real.log_nonneg (by linarith)⟩
  · have h := Real.log_le_log (by norm_num) (show (6 : ℝ) ≤ (p : ℝ) ^ 2 by nlinarith)
    rw [Real.log_pow] at h; push_cast at h; exact h
  · have h_step_hyp_6076 : (5 : ℝ) ^ 5 ≤ (p : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hp 5
    have h := Real.log_le_log (by norm_num) (show (1728 : ℝ) ≤ (p : ℝ) ^ 5 by linarith)
    rw [Real.log_pow] at h; push_cast at h; exact h
  · exact Real.log_le_log (by norm_num) (by linarith)

private theorem abelian_heights_le_of_prime_lem (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0) (h_eq_hyp_1426 : W.c₄ ≠ 0)
    (h_step_hyp_53056 : W.c₆ ≠ 0) (hp : p.Prime) (h5 : 5 ≤ p) :
    logarithmicRadical (jInv W / 1728) ≤ 5 / 6 * ht (jInv W) + IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) + abelianHeightsDef_304 W p 2 +
      abelianHeightsDef_304 W p 3 + 20 * log p := by
  classical
  have hj : jInv W ≠ 0 := div_ne_zero (pow_ne_zero 3 h_eq_hyp_1426) hΔ
  have hj1 : jInv W - 1728 ≠ 0 := by
    rw [artin_galois_eq_lem_9728 W hΔ]; exact div_ne_zero (pow_ne_zero 2 h_step_hyp_53056) hΔ
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_step_hyp_16442 : (6 * p : F) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hx : jInv W / 1728 ≠ 0 := div_ne_zero hj h1728
  have h_step_hyp_34512 : jInv W / 1728 - 1 = (jInv W - 1728) / 1728 := by field_simp
  have hx1 : jInv W / 1728 - 1 ≠ 0 := by rw [h_step_hyp_34512]; exact div_ne_zero hj1 h1728
  set T := primeSpectrumFinPlaceValDef (jInv W) ∪ primeSpectrumFinPlaceValDef (jInv W - 1728) ∪ primeSpectrumFinPlaceValDef (6 * p : F) ∪
    primeSpectrumFinPlaceValDef W.Δ ∪ primeSpectrumFinPlaceValDef (1728 : F) with hT
  have matrix_linear_mem_lem_1450 : ∀ v, (valPrimeSpectrumDef_6 v (jInv W) ≠ 0 ∨ valPrimeSpectrumDef_6 v (jInv W - 1728) ≠ 0 ∨
      valPrimeSpectrumDef_6 v (6 * p : F) ≠ 0 ∨ valPrimeSpectrumDef_6 v W.Δ ≠ 0 ∨ valPrimeSpectrumDef_6 v (1728 : F) ≠ 0) → v ∈ T := by
    intro v h
    simp only [hT, Finset.mem_union, val_iff_of_prime_spectrum_lem_14 hj, val_iff_of_prime_spectrum_lem_14 hj1,
      val_iff_of_prime_spectrum_lem_14 h_step_hyp_16442, val_iff_of_prime_spectrum_lem_14 hΔ, val_iff_of_prime_spectrum_lem_14 h1728, ne_eq,
      val_iff_lem_6 v hj, val_iff_lem_6 v hj1, val_iff_lem_6 v h_step_hyp_16442,
      val_iff_lem_6 v hΔ, val_iff_lem_6 v h1728]
    tauto
  have matrixLinearDef_776 : ∀ v, valPrimeSpectrumDef_6 v (jInv W) = 3 * valPrimeSpectrumDef_6 v W.c₄ - valPrimeSpectrumDef_6 v W.Δ := fun v => by
    rw [jInv, witt_subspace_eq_of_prime_spectrum_lem_2 v (pow_ne_zero 3 h_eq_hyp_1426) hΔ, val_iff_lem_470 v h_eq_hyp_1426]; push_cast; ring
  have h_step_hyp_8402 : ∀ v, valPrimeSpectrumDef_6 v (jInv W - 1728) = 2 * valPrimeSpectrumDef_6 v W.c₆ - valPrimeSpectrumDef_6 v W.Δ := fun v => by
    rw [artin_galois_eq_lem_9728 W hΔ, witt_subspace_eq_of_prime_spectrum_lem_2 v (pow_ne_zero 2 h_step_hyp_53056) hΔ, val_iff_lem_470 v h_step_hyp_53056]; push_cast; ring
  set l : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal : ℝ) with hl
  have h_ne_zero_hyp_608 : ∀ v, 0 ≤ l v := fun v => (ideal_norm_ideal_lt_of_fin_place_lem_2 v).le
  have key : ∀ v ∈ T,
      (if v.valuation F (jInv W / 1728) ≠ 1 ∨ v.valuation F (jInv W / 1728 - 1) ≠ 1
        then l v else 0) ≤
      (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) +
      (if 1 < v.valuation F (jInv W) then l v else 0) +
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ valPrimeSpectrumDef_6 v (jInv W) ∧ ¬ ((2 : ℕ) : ℤ) ∣ valPrimeSpectrumDef_6 v W.Δ
        then l v else 0) +
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ valPrimeSpectrumDef_6 v (jInv W) ∧ ¬ ((3 : ℕ) : ℤ) ∣ valPrimeSpectrumDef_6 v W.Δ
        then l v else 0) +
      (1 / 3 * (max 0 (valPrimeSpectrumDef_6 v (jInv W) : ℝ) * l v) +
        1 / 2 * (max 0 (valPrimeSpectrumDef_6 v (jInv W - 1728) : ℝ) * l v)) := by
    intro v _
    have hl := h_ne_zero_hyp_608 v
    have core_arithmetic_le_lem_5312 : 0 ≤ 1 / 3 * (max 0 (valPrimeSpectrumDef_6 v (jInv W) : ℝ) * l v) +
        1 / 2 * (max 0 (valPrimeSpectrumDef_6 v (jInv W - 1728) : ℝ) * l v) := by positivity
    have fin : v.valuation F (jInv W / 1728) ≠ 1 ∨ v.valuation F (jInv W / 1728 - 1) ≠ 1 →
        ¬ v.valuation F (6 * p : F) ≠ 1 → ¬ 1 < v.valuation F (jInv W) →
        ¬ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ valPrimeSpectrumDef_6 v (jInv W) ∧ ¬ ((2 : ℕ) : ℤ) ∣ valPrimeSpectrumDef_6 v W.Δ) →
        ¬ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ valPrimeSpectrumDef_6 v (jInv W) ∧ ¬ ((3 : ℕ) : ℤ) ∣ valPrimeSpectrumDef_6 v W.Δ) →
        l v ≤ 1 / 3 * (max 0 (valPrimeSpectrumDef_6 v (jInv W) : ℝ) * l v) +
          1 / 2 * (max 0 (valPrimeSpectrumDef_6 v (jInv W - 1728) : ℝ) * l v) := by
      intro hN hA hB val_fld_1540 val_fld_1626
      have hA' : v.valuation F (6 * p : F) = 1 := not_not.mp hA
      have h_le_hyp_12752 : 0 ≤ valPrimeSpectrumDef_6 v (jInv W) := by
        rw [← val_iff_lem_10 v hj]; exact not_lt.mp hB
      have h_le_hyp_9992 : ((2 : ℕ) : ℤ) ∣ valPrimeSpectrumDef_6 v W.Δ := by by_contra h; exact val_fld_1540 ⟨hA', h_le_hyp_12752, h⟩
      have h_step_hyp_59368 : ((3 : ℕ) : ℤ) ∣ valPrimeSpectrumDef_6 v W.Δ := by by_contra h; exact val_fld_1626 ⟨hA', h_le_hyp_12752, h⟩
      have core_arithmetic_le_lem_6436 := (val_iff_lem_6 v h_step_hyp_16442).mp hA'
      obtain ⟨h_eq_hyp_3158, -⟩ := witt_subspace_eq_zero_of_prime_spectrum_lem v hp.ne_zero core_arithmetic_le_lem_6436
      have hs := witt_subspace_le_of_prime_spectrum_lem_12 v hj h1728 hj1
      rw [h_eq_hyp_3158] at hs
      have hN' : valPrimeSpectrumDef_6 v (jInv W) ≠ 0 ∨ valPrimeSpectrumDef_6 v (jInv W - 1728) ≠ 0 := by
        rw [ne_eq, val_iff_lem_6 v hx, witt_subspace_eq_of_prime_spectrum_lem_2 v hj h1728, h_eq_hyp_3158, ne_eq,
          val_iff_lem_6 v hx1, h_step_hyp_34512, witt_subspace_eq_of_prime_spectrum_lem_2 v hj1 h1728, h_eq_hyp_3158] at hN
        omega
      have core_arithmetic_eq_lem_23628 : (6 : ℤ) ≤ 2 * valPrimeSpectrumDef_6 v (jInv W) + 3 * valPrimeSpectrumDef_6 v (jInv W - 1728) := by
        have := matrixLinearDef_776 v; have := h_step_hyp_8402 v
        push_cast at h_le_hyp_9992 h_step_hyp_59368
        omega
      have h_le_hyp_6724 : (6 : ℝ) ≤ 2 * max 0 (valPrimeSpectrumDef_6 v (jInv W) : ℝ) +
          3 * max 0 (valPrimeSpectrumDef_6 v (jInv W - 1728) : ℝ) := by
        have m1 : (valPrimeSpectrumDef_6 v (jInv W) : ℝ) ≤ max 0 (valPrimeSpectrumDef_6 v (jInv W) : ℝ) := le_max_right _ _
        have log_sum_prod_exists_lem : (valPrimeSpectrumDef_6 v (jInv W - 1728) : ℝ) ≤ max 0 (valPrimeSpectrumDef_6 v (jInv W - 1728) : ℝ) :=
          le_max_right _ _
        have : (6 : ℝ) ≤ 2 * (valPrimeSpectrumDef_6 v (jInv W) : ℝ) + 3 * (valPrimeSpectrumDef_6 v (jInv W - 1728) : ℝ) := by
          exact_mod_cast core_arithmetic_eq_lem_23628
        linarith
      nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_6724 hl]
    split_ifs <;> first
      | linarith
      | linarith [fin (by assumption) (by assumption) (by assumption) (by assumption)
          (by assumption)]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have convexMeasureDef_132 : logarithmicRadical (jInv W / 1728) * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (jInv W / 1728) ≠ 1 ∨ v.valuation F (jInv W / 1728 - 1) ≠ 1
        then l v else 0) := by
    rw [logarithmicRadical, div_mul_cancel₀ _ hd.ne']
    refine prime_spectrum_ideal_norm_ideal_mem_lem_10 _ T fun v h => matrix_linear_mem_lem_1450 v ?_
    rw [ne_eq, val_iff_lem_6 v hx, witt_subspace_eq_of_prime_spectrum_lem_2 v hj h1728, ne_eq,
      val_iff_lem_6 v hx1, h_step_hyp_34512, witt_subspace_eq_of_prime_spectrum_lem_2 v hj1 h1728] at h
    omega
  have artinGaloisDef_1286 : IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) * finrank ℚ F =
      ∑ v ∈ T, (if 1 < v.valuation F (jInv W) then l v else 0) := by
    rw [IsPrimeSpectrumIdealNormIdealLtPred2, div_mul_cancel₀ _ hd.ne']
    refine prime_spectrum_ideal_norm_ideal_mem_lem_10 _ T fun v h => matrix_linear_mem_lem_1450 v (Or.inl ?_)
    rw [ideal_val_iff_of_prime_spectrum_coprime_lem v hj] at h; omega
  have artinGaloisDef_678 : ∀ e : ℕ, 0 < e → abelianHeightsDef_304 W p e * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (6 * p : F) = 1 ∧ 0 ≤ valPrimeSpectrumDef_6 v (jInv W) ∧ ¬ (e : ℤ) ∣ valPrimeSpectrumDef_6 v W.Δ
        then l v else 0) := by
    intro e _
    rw [abelianHeightsDef_304, div_mul_cancel₀ _ hd.ne']
    refine prime_spectrum_ideal_norm_ideal_mem_lem_10 _ T fun v h => matrix_linear_mem_lem_1450 v (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    rintro h0; exact h.2.2 (h0 ▸ dvd_zero _)
  have coreArithmeticDef_2880 : ∑ v ∈ T, (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) ≤
      finrank ℚ F * log (6 * p) := by
    have hz := ideal_norm_ideal_le_of_prime_spectrum_val_lem h_step_hyp_16442 T fun v h => matrix_linear_mem_lem_1450 v (Or.inr (Or.inr (Or.inl
      (by rwa [ne_eq, val_iff_lem_6 v h_step_hyp_16442] at h))))
    have h_step_hyp_17344 : ht (6 * p : F) = log (6 * p) := by
      have := log_abs_le_lem_140 (K := F) (6 * p) (by positivity)
      push_cast at this; exact this
    rw [h_step_hyp_17344] at hz
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) hz
    split_ifs with h
    · rw [ne_eq, val_iff_lem_6 v h_step_hyp_16442] at h
      have := abelian_heights_le_lem_142 v (K := F) (n := 6 * p) (by positivity)
      push_cast at this
      have h1 : (1 : ℝ) ≤ max 0 (valPrimeSpectrumDef_6 v (6 * p : F) : ℝ) :=
        le_max_of_le_right (by exact_mod_cast (by omega : (1 : ℤ) ≤ valPrimeSpectrumDef_6 v (6 * p : F)))
      have := h_ne_zero_hyp_608 v; nlinarith
    · have := h_ne_zero_hyp_608 v; positivity
  have h_sum_hyp_170 := ideal_norm_ideal_le_of_prime_spectrum_val_lem hj T fun v h => matrix_linear_mem_lem_1450 v (Or.inl
    (by rwa [ne_eq, val_iff_lem_6 v hj] at h))
  have h_eq_hyp_9100 := ideal_norm_ideal_le_of_prime_spectrum_val_lem hj1 T fun v h => matrix_linear_mem_lem_1450 v (Or.inr (Or.inl
    (by rwa [ne_eq, val_iff_lem_6 v hj1] at h)))
  have hsub := abelian_heights_le_lem_870 (jInv W) (1728 : F)
  have h_step_hyp_35512 : ht (1728 : F) = log 1728 := by
    have := log_abs_le_lem_140 (K := F) 1728 (by norm_num); push_cast at this; exact this
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← convexMeasureDef_132, ← artinGaloisDef_1286, ← artinGaloisDef_678 2 (by norm_num), ← artinGaloisDef_678 3 (by norm_num)] at hsum
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := abelian_heights_le_lem_444 h5
  have h_step_hyp_42000 : log (6 * p) = log 6 + log p := Real.log_mul (by norm_num) (by
    exact_mod_cast hp.ne_zero)
  have hh := log_height_le_lem_88 (jInv W)
  rw [← mul_le_mul_iff_of_pos_right hd]
  nlinarith [hsum, coreArithmeticDef_2880, h_sum_hyp_170, h_eq_hyp_9100, hsub, h_step_hyp_35512]


end CoreArithmeticNs2430

section Theta

variable {F : Type} [Field F] [NumberField F]

private theorem abelian_heights_le_of_prime_lem_18 (W : WeierstrassCurve F) (p k : ℕ) (hk : k = 2 ∨ k = 10)
    (hΔ : W.Δ ≠ 0) (h_eq_hyp_1426 : W.c₄ ≠ 0) (h_step_hyp_53056 : W.c₆ ≠ 0) (hp : p.Prime) (h5 : 5 ≤ p)
    (hθ : PrimeSpectrumNormStruct W p k) :
    logarithmicRadical (jInv W / 1728) ≤ 23 / 24 * ht (jInv W) + IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) +
      (if k = 10 then abelianHeightsDef_304 W p 3 else 0) + 40 * log p := by
  classical
  obtain ⟨L, iL, h_step_hyp_23880, iA, y, hcyc, hy, hfin, h_mem_hyp_368⟩ := hθ
  have : Fact p.Prime := ⟨hp⟩
  have hj : jInv W ≠ 0 := div_ne_zero (pow_ne_zero 3 h_eq_hyp_1426) hΔ
  have hj1 : jInv W - 1728 ≠ 0 := by
    rw [artin_galois_eq_lem_9728 W hΔ]; exact div_ne_zero (pow_ne_zero 2 h_step_hyp_53056) hΔ
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h_step_hyp_16442 : (6 * p : F) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have hx : jInv W / 1728 ≠ 0 := div_ne_zero hj h1728
  have h_step_hyp_34512 : jInv W / 1728 - 1 = (jInv W - 1728) / 1728 := by field_simp
  have hx1 : jInv W / 1728 - 1 ≠ 0 := by rw [h_step_hyp_34512]; exact div_ne_zero hj1 h1728
  set T := primeSpectrumFinPlaceValDef (jInv W) ∪ primeSpectrumFinPlaceValDef (jInv W - 1728) ∪ primeSpectrumFinPlaceValDef (6 * p : F) ∪
    primeSpectrumFinPlaceValDef W.Δ ∪ primeSpectrumFinPlaceValDef (1728 : F) with hT
  have matrix_linear_mem_lem_1450 : ∀ v, (valPrimeSpectrumDef_6 v (jInv W) ≠ 0 ∨ valPrimeSpectrumDef_6 v (jInv W - 1728) ≠ 0 ∨
      valPrimeSpectrumDef_6 v (6 * p : F) ≠ 0 ∨ valPrimeSpectrumDef_6 v W.Δ ≠ 0 ∨ valPrimeSpectrumDef_6 v (1728 : F) ≠ 0) → v ∈ T := by
    intro v h
    simp only [hT, Finset.mem_union, val_iff_of_prime_spectrum_lem_14 hj, val_iff_of_prime_spectrum_lem_14 hj1,
      val_iff_of_prime_spectrum_lem_14 h_step_hyp_16442, val_iff_of_prime_spectrum_lem_14 hΔ, val_iff_of_prime_spectrum_lem_14 h1728, ne_eq,
      val_iff_lem_6 v hj, val_iff_lem_6 v hj1, val_iff_lem_6 v h_step_hyp_16442,
      val_iff_lem_6 v hΔ, val_iff_lem_6 v h1728]
    tauto
  set l : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal : ℝ) with hl
  have h_ne_zero_hyp_608 : ∀ v, 0 ≤ l v := fun v => (ideal_norm_ideal_lt_of_fin_place_lem_2 v).le
  set E : HeightOneSpectrum (𝓞 F) → Prop := fun v => v.valuation F (6 * p : F) = 1 ∧
    0 ≤ valPrimeSpectrumDef_6 v (jInv W) ∧ (valPrimeSpectrumDef_6 v (jInv W) ≠ 0 ∨ valPrimeSpectrumDef_6 v (jInv W - 1728) ≠ 0) ∧
    (k = 10 → (3 : ℤ) ∣ valPrimeSpectrumDef_6 v W.Δ) with hE
  have key : ∀ v ∈ T,
      (if v.valuation F (jInv W / 1728) ≠ 1 ∨ v.valuation F (jInv W / 1728 - 1) ≠ 1
        then l v else 0) ≤
      (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) +
      (if 1 < v.valuation F (jInv W) then l v else 0) +
      (if k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ valPrimeSpectrumDef_6 v (jInv W) ∧
        ¬ ((3 : ℕ) : ℤ) ∣ valPrimeSpectrumDef_6 v W.Δ) then l v else 0) +
      (if E v then l v else 0) := by
    intro v _
    have hl' := h_ne_zero_hyp_608 v
    have fin : v.valuation F (jInv W / 1728) ≠ 1 ∨ v.valuation F (jInv W / 1728 - 1) ≠ 1 →
        ¬ v.valuation F (6 * p : F) ≠ 1 → ¬ 1 < v.valuation F (jInv W) →
        ¬ (k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ valPrimeSpectrumDef_6 v (jInv W) ∧
          ¬ ((3 : ℕ) : ℤ) ∣ valPrimeSpectrumDef_6 v W.Δ)) → E v := by
      intro hN hA hB val_fld_1626
      have hA' : v.valuation F (6 * p : F) = 1 := not_not.mp hA
      have h_le_hyp_12752 : 0 ≤ valPrimeSpectrumDef_6 v (jInv W) := by
        rw [← val_iff_lem_10 v hj]; exact not_lt.mp hB
      have core_arithmetic_le_lem_6436 := (val_iff_lem_6 v h_step_hyp_16442).mp hA'
      obtain ⟨h_eq_hyp_3158, -⟩ := witt_subspace_eq_zero_of_prime_spectrum_lem v hp.ne_zero core_arithmetic_le_lem_6436
      refine ⟨hA', h_le_hyp_12752, ?_, fun h_step_hyp_48100 => ?_⟩
      · rw [ne_eq, val_iff_lem_6 v hx, witt_subspace_eq_of_prime_spectrum_lem_2 v hj h1728, h_eq_hyp_3158, ne_eq,
          val_iff_lem_6 v hx1, h_step_hyp_34512, witt_subspace_eq_of_prime_spectrum_lem_2 v hj1 h1728, h_eq_hyp_3158] at hN
        omega
      · by_contra h3
        exact val_fld_1626 ⟨h_step_hyp_48100, hA', h_le_hyp_12752, by exact_mod_cast h3⟩
    split_ifs <;> first
      | linarith
      | (exfalso; (expose_names; exact (by assumption : ¬ E v) (fin (by assumption)
          (by assumption) (by assumption) (by assumption))))
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have convexMeasureDef_132 : logarithmicRadical (jInv W / 1728) * finrank ℚ F = ∑ v ∈ T,
      (if v.valuation F (jInv W / 1728) ≠ 1 ∨ v.valuation F (jInv W / 1728 - 1) ≠ 1
        then l v else 0) := by
    rw [logarithmicRadical, div_mul_cancel₀ _ hd.ne']
    refine prime_spectrum_ideal_norm_ideal_mem_lem_10 _ T fun v h => matrix_linear_mem_lem_1450 v ?_
    rw [ne_eq, val_iff_lem_6 v hx, witt_subspace_eq_of_prime_spectrum_lem_2 v hj h1728, ne_eq,
      val_iff_lem_6 v hx1, h_step_hyp_34512, witt_subspace_eq_of_prime_spectrum_lem_2 v hj1 h1728] at h
    omega
  have artinGaloisDef_1286 : IsPrimeSpectrumIdealNormIdealLtPred2 (jInv W) * finrank ℚ F =
      ∑ v ∈ T, (if 1 < v.valuation F (jInv W) then l v else 0) := by
    rw [IsPrimeSpectrumIdealNormIdealLtPred2, div_mul_cancel₀ _ hd.ne']
    refine prime_spectrum_ideal_norm_ideal_mem_lem_10 _ T fun v h => matrix_linear_mem_lem_1450 v (Or.inl ?_)
    rw [ideal_val_iff_of_prime_spectrum_coprime_lem v hj] at h; omega
  have h_finrank_sum_mem_hyp_2 : (if k = 10 then abelianHeightsDef_304 W p 3 else 0) * finrank ℚ F = ∑ v ∈ T,
      (if k = 10 ∧ (v.valuation F (6 * p : F) = 1 ∧ 0 ≤ valPrimeSpectrumDef_6 v (jInv W) ∧
        ¬ ((3 : ℕ) : ℤ) ∣ valPrimeSpectrumDef_6 v W.Δ) then l v else 0) := by
    by_cases h_step_hyp_48100 : k = 10
    · simp only [h_step_hyp_48100, true_and, ↓reduceIte]
      rw [abelianHeightsDef_304, div_mul_cancel₀ _ hd.ne']
      refine prime_spectrum_ideal_norm_ideal_mem_lem_10 _ T fun v h => matrix_linear_mem_lem_1450 v (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      rintro h0; exact h.2.2 (h0 ▸ dvd_zero _)
    · simp [h_step_hyp_48100]
  have coreArithmeticDef_2880 : ∑ v ∈ T, (if v.valuation F (6 * p : F) ≠ 1 then l v else 0) ≤
      finrank ℚ F * log (6 * p) := by
    have hz := ideal_norm_ideal_le_of_prime_spectrum_val_lem h_step_hyp_16442 T fun v h => matrix_linear_mem_lem_1450 v (Or.inr (Or.inr (Or.inl
      (by rwa [ne_eq, val_iff_lem_6 v h_step_hyp_16442] at h))))
    have h_step_hyp_17344 : ht (6 * p : F) = log (6 * p) := by
      have := log_abs_le_lem_140 (K := F) (6 * p) (by positivity)
      push_cast at this; exact this
    rw [h_step_hyp_17344] at hz
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) hz
    split_ifs with h
    · rw [ne_eq, val_iff_lem_6 v h_step_hyp_16442] at h
      have := abelian_heights_le_lem_142 v (K := F) (n := 6 * p) (by positivity)
      push_cast at this
      have h1 : (1 : ℝ) ≤ max 0 (valPrimeSpectrumDef_6 v (6 * p : F) : ℝ) :=
        le_max_of_le_right (by exact_mod_cast (by omega : (1 : ℤ) ≤ valPrimeSpectrumDef_6 v (6 * p : F)))
      have := h_ne_zero_hyp_608 v; nlinarith
    · have := h_ne_zero_hyp_608 v; positivity
  set S := T.filter E with hS
  have hSp : ∀ v ∈ S, v.valuation F (p : F) = 1 := by
    intro v core_arithmetic_eq_lem_15176
    have core_arithmetic_eq_lem_23628 := (val_iff_lem_6 v h_step_hyp_16442).mp (Finset.mem_filter.mp core_arithmetic_eq_lem_15176).2.1
    exact (val_iff_lem_6 v hp0).mpr (witt_subspace_eq_zero_of_prime_spectrum_lem v hp.ne_zero core_arithmetic_eq_lem_23628).2
  have h_step_hyp_26934 : ∑ w ∈ primeSpectrumPrimeSpectrumDef_6 L S, log (Ideal.absNorm w.asIdeal : ℝ) =
      (finrank F L : ℝ) * ∑ v ∈ S, l v := by
    rw [sum_mem_of_prime_spectrum_lem_6, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ideal_norm_ideal_mem_of_prime_spectrum_prime_lem (p := p) v (hSp v core_arithmetic_eq_lem_15176)
  have matrix_eq_zero_lem_168 : algebraMap F L (jInv W) = algebraMap F L W.c₄ ^ 3 / algebraMap F L W.Δ := by
    rw [jInv, map_div₀, map_pow]
  have hJ1 : algebraMap F L (jInv W) - 1728 = algebraMap F L W.c₆ ^ 2 / algebraMap F L W.Δ := by
    rw [← map_ofNat (algebraMap F L) 1728, ← map_sub, artin_galois_eq_lem_9728 W hΔ, map_div₀, map_pow]
  have h_eq_hyp_1620 := sum_le_of_coprime_lem (algebraMap F L W.c₄) (algebraMap F L W.c₆) (algebraMap F L W.Δ) y
    (algebraMap F L (jInv W)) k p hp hk ((map_ne_zero _).mpr hΔ) ((map_ne_zero _).mpr h_eq_hyp_1426)
    ((map_ne_zero _).mpr h_step_hyp_53056) hy matrix_eq_zero_lem_168 hJ1 (fun w => hfin w) (fun σ => h_mem_hyp_368 σ)
    (primeSpectrumPrimeSpectrumDef_6 L S) (by
      intro w hw
      obtain ⟨v, core_arithmetic_eq_lem_15176, hwv⟩ := ideal_iff_of_prime_spectrum_lem_8.mp hw
      obtain ⟨-, h_step_hyp_61088⟩ := Finset.mem_filter.mp core_arithmetic_eq_lem_15176
      obtain ⟨h_val_hyp_182, h_ne_hyp_74, h_not_hyp_178, h_step_hyp_48634⟩ := h_step_hyp_61088
      have he := ideal_ne_zero_of_prime_spectrum_lem v w hwv
      have matrix_linear_eq_zero_lem_1192 : (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) ≠ 0 := by exact_mod_cast he
      have core_arithmetic_eq_lem_18972 : (6 * p : L) = algebraMap F L (6 * p : F) := by
        rw [map_mul, map_natCast, map_ofNat]
      have e1 : algebraMap F L (jInv W) - 1728 = algebraMap F L (jInv W - 1728) := by
        rw [map_sub, map_ofNat]
      rw [core_arithmetic_eq_lem_18972, abelian_heights_eq_of_prime_spectrum_lem_6 v w hwv h_step_hyp_16442, (val_iff_lem_6 v h_step_hyp_16442).mp h_val_hyp_182, mul_zero,
        abelian_heights_eq_of_prime_spectrum_lem_6 v w hwv hj, e1, abelian_heights_eq_of_prime_spectrum_lem_6 v w hwv hj1,
        abelian_heights_eq_of_prime_spectrum_lem_6 v w hwv hΔ]
      refine ⟨rfl, mul_nonneg (by positivity) h_ne_hyp_74, ?_, fun h_step_hyp_48100 => dvd_mul_of_dvd_right (h_step_hyp_48634 h_step_hyp_48100) _⟩
      rcases h_not_hyp_178 with h | h
      · exact Or.inl (mul_ne_zero matrix_linear_eq_zero_lem_1192 h)
      · exact Or.inr (mul_ne_zero matrix_linear_eq_zero_lem_1192 h))
  rw [h_step_hyp_26934, witt_subspace_eq_lem_1570, ← Module.finrank_mul_finrank ℚ F L] at h_eq_hyp_1620
  have hn : (0 : ℝ) < finrank F L := by exact_mod_cast finrank_pos
  have h_log_sum_mem_hyp_26 : ∑ v ∈ S, l v = ∑ v ∈ T, (if E v then l v else 0) := by
    rw [hS, Finset.sum_filter]
  have h_sum_mem_hyp_102 : 24 * ∑ v ∈ T, (if E v then l v else 0) ≤
      finrank ℚ F * (23 * ht (jInv W) + 12 * (log 1728 + log 2) + 444 * log p) := by
    rw [← h_log_sum_mem_hyp_26]
    push_cast at h_eq_hyp_1620
    have := h_eq_hyp_1620
    nlinarith [hn]
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib] at hsum
  rw [← convexMeasureDef_132, ← artinGaloisDef_1286, ← h_finrank_sum_mem_hyp_2] at hsum
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := abelian_heights_le_lem_444 h5
  have h_step_hyp_42000 : log (6 * p) = log 6 + log p := Real.log_mul (by norm_num) (by
    exact_mod_cast hp.ne_zero)
  have hh := log_height_le_lem_88 (jInv W)
  rw [← mul_le_mul_iff_of_pos_right hd]
  nlinarith [hsum, coreArithmeticDef_2880, h_sum_mem_hyp_102]

end Theta

theorem abelian_heights_eq_lem_528 : WittSubspaceNs102 := by
  intro F _ _ W p hΔ h_eq_hyp_1426 h_step_hyp_53056 hp h5
  refine ⟨abelian_heights_le_of_prime_lem W p hΔ h_eq_hyp_1426 h_step_hyp_53056 hp h5, fun hθ => ?_, fun hθ => ?_⟩
  · have := abelian_heights_le_of_prime_lem_18 W p 2 (Or.inl rfl) hΔ h_eq_hyp_1426 h_step_hyp_53056 hp h5 hθ
    simpa using this
  · have := abelian_heights_le_of_prime_lem_18 W p 10 (Or.inr rfl) hΔ h_eq_hyp_1426 h_step_hyp_53056 hp h5 hθ
    simpa using this

end Corollaries
