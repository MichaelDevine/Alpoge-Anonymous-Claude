module
public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.BaseCoreArithmetic776
public import Proofs.CoreArithmetic.CoreArithmeticNs2752CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2752LogLe122
public import Proofs.CombinatoricsGraph.CoreArithmeticNs130Split
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs130

open Classical

theorem coprimeDef_2 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) (hT : MatrixLinearNs28.IsLogExistsPred12) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce →
    ∀ C₀ β : ℝ, 0 < C₀ → 0 < β → β ≤ 1 / 20 → ∃ h_lt_hyp_726 : ℝ, 0 < h_lt_hyp_726 ∧ ∀ ArtinGaloisNs2926 : ℝ,
    ∃ C' : ℝ, 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C₁ K c : ℕ, ∀ B : ℝ, ∃ x₁ : ℝ,
    ∀ (x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η ε Θ U : ℝ) (n κ kl val_fld_1420 ArtinGaloisNs2082 R W N q q₁ : ℕ) [NeZero q] [NeZero q₁],
      x₁ ≤ x → CoreArithmeticNs1966 ce C₁ c B x sc h η ε Θ n κ kl val_fld_1420 ArtinGaloisNs2082 R → ε = (n : ℝ) ^ (-h_lt_hyp_726) →
      x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → n ≤ sc.n → sc.n ≤ 2000 * n → η ≤ x ^ (-h₀) → x ≤ Θ →
      (R : ℝ) ≤ coreArithmeticDef_2856 h * Θ ^ (C₁ + 1) → Real.log ArtinGaloisNs2082 ≤ ArtinGaloisNs2926 * n * Real.log n →
      ((C₁ : ℝ) / ε) ^ n * sc.T ^ c ≤ q₁ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q : ℝ) * sc.T ^ 10 ≤ W →
      (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c ≤ ArtinGaloisNs2082 →
      (ArtinGaloisNs2082 : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
      1 ≤ N → Θ ^ (2 * K) ≤ N → (N : ℝ) ≤ Θ ^ (2 * K + 1) →
    Nonempty (CoreArithmeticNs3078 w sc h η β n (Fin κ × Fin N) q q₁
        (coreArithmeticDef_384 η n) ⌊Real.log ε / η⌋
        (C' * h * Fintype.card (CoreArithmeticStruct66 κ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (CoreArithmeticStruct66 κ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (CoreArithmeticStruct66 κ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  obtain ⟨h_step_hyp_17068, hO⟩ := CoreArithmeticNs2752.core_arithmetic_le_lem_1138 hH hT
  refine ⟨h_step_hyp_17068, fun ce hce C₀ β hC₀ hβ hβ' => ?_⟩
  obtain ⟨C, hC, hO⟩ := hO ce hce
  refine ⟨2 * C₀ + 8, by positivity, fun ArtinGaloisNs2926 => ?_⟩
  obtain ⟨C', hC', hM⟩ := CoreArithmeticNs2752.log_le_lem_122 C₀ C ArtinGaloisNs2926 hC₀ hC
  refine ⟨C', hC', fun ϑ A val_fld_2606 => ?_⟩
  obtain ⟨C₁, K, c₁, hO⟩ := hO (max A 0)
  obtain ⟨c₀, hM⟩ := hM ϑ A val_fld_2606 K
  refine ⟨1, one_pos, C₁, K, max c₁ c₀, fun B => ?_⟩
  obtain ⟨x₁, hM⟩ := hM ce B
  refine ⟨max x₁ 10000, fun x w sc h η ε Θ U n κ kl val_fld_1420 ArtinGaloisNs2082 R W N q q₁ _ _ hx hS hε hn₁ hn₂ hn₃ hn₄ hη prop_fld_1712 hR
    log_le_fld_16 hq₁ hq h_step_hyp_55964 h_le_hyp_8788 hY hU₁ hU₂ hN₁ hK₁ hK₂ => ?_⟩
  have hx₁ : x₁ ≤ x := le_trans (le_max_left _ _) hx
  have h_le_hyp_7894 : (10000 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have hε0 : 0 < ε := hS.ε_pos
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ val_fld_5822) hS.prime_val_lt_lem_2.prop_fld_1688
  have h_le_hyp_4734 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have hS₁ : CoreArithmeticNs1966 ce C₁ c₁ B x sc h η ε Θ n κ kl val_fld_1420 ArtinGaloisNs2082 R := hS.mono hx0 le_rfl (le_max_left _ _)
  have h_eq_hyp_2056 : CoreArithmeticNs1966 ce C₁ c₀ B x sc h η ε Θ n κ kl val_fld_1420 ArtinGaloisNs2082 R := hS.mono hx0 le_rfl (le_max_right _ _)
  have val_fld_128 : η ≤ 1 / 10000 := by
    rw [Real.rpow_neg_one] at hη
    calc η ≤ x⁻¹ := hη
      _ ≤ 1 / 10000 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_le_hyp_7894
  have h_step_hyp_27734 : ((C₁ : ℝ) / ε) ^ n * sc.T ^ c₁ ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (le_max_left _ _)) (by positivity)) hq₁
  have h_le_hyp_6600 : (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c₁ ≤ ArtinGaloisNs2082 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (le_max_left _ _)) (by positivity)) h_le_hyp_8788
  have hY' : (ArtinGaloisNs2082 : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c₁ ≤
      Real.exp (3 * sc.n * Real.log sc.Y) :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_4734 (le_max_left _ _)) (by positivity)) hY
  obtain ⟨I⟩ := hO B x w sc h η ε Θ U β n κ kl val_fld_1420 ArtinGaloisNs2082 R W q q₁ hS₁ hx0 hβ hβ' val_fld_128 hR h_step_hyp_27734 hq h_step_hyp_55964 h_le_hyp_6600 hY' hU₁ hU₂
  exact hM x w sc h η ε Θ U β n κ ArtinGaloisNs2082 N q q₁ hx₁ h_eq_hyp_2056.prime_val_lt_lem_2 hε hS.prop_fld_498 hn₁ hn₂ hn₃ hn₄ prop_fld_1712 h_eq_hyp_2056.prop_fld_1952 log_le_fld_16 hU₁ hU₂
    hN₁ hK₁ hK₂ I

end ArtinDedekindLSeries.Base
