module
public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.ConvexMeasure.ConvexMeasureNs1482LogExists26
public import Proofs.ConvexMeasure.ConvexMeasureNs1482CardZmodEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482LogCardZmod
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1096CombinatoricsGraphEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs994Zmod302
public import Proofs.CoreArithmetic.CoreArithmeticNs2266CoreArithmeticLog
public import Proofs.CoreArithmetic.CoreArithmeticNs644ConvexMeasureLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs1262

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28

theorem log_exp_le_lem_194 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∀ LinearRecurrenceNs138 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364)
    (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ) [NeZero N], ∀ hS : CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R,
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), IsInjAbsZmodLePred LinearRecurrenceNs138 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (MatrixLinearNs1586 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc Q ((coreArithmeticDef_2620 η m α.2).convex_measure_eq_lem_2594 h η),
          Le (zmodZmodDef_238 𝓔 N Q) (ConvexMeasureNs1988.smul (m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R)
            (δ * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * sc.T ^ cs ≤ N →
          ((LinearRecurrenceNs138 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc N₁ (IsSumLePred86 hS.measurableDef_6 kl kl val_fld_1420 α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
          Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := N₁)) (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)) e₁) →
      TensorLiouvilleNs16 (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) S Λ e → WittSubspaceNs42 (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) R' D o →
      ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun α : MatrixLinearNs1586 κ m => (coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η) (zmodDef_112 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (C * δ + ConvexMeasureNs1482.tendstoDef sc 9) := by
  classical
  refine ⟨0, fun ce _ LinearRecurrenceNs138 cs => ?_⟩
  obtain ⟨IsSumEqPred54, hE⟩ := CoreArithmeticNs2266.core_arithmetic_nonempty_of_log_lem hH ce
  refine ⟨1, max IsSumEqPred54 20000, ?_⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ hS 𝓔 h_eq_hyp_9522 U δ e₁ S Λ e R' D o h_ideal_eq_hyp_24 val_fld_4958 polynomial_rings_le_lem_644 hS1 hS2 h_le_hyp_6862 h_le_hyp_7142 hD0 hD1
    hR1 h_le_hyp_668 hδ he₁ he ho h_le_hyp_4390 h_step_hyp_62588 h_step_hyp_47960 h_step_hyp_34880
  set c : ℕ := max IsSumEqPred54 20000 with h_step_hyp_53444
  have h_step_hyp_39136 : IsSumEqPred54 ≤ c := le_max_left _ _
  have hc : 20000 ≤ c := le_max_right _ _
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : Θ ^ c ≤ sc.T := hS.prop_fld_1952
  have hTi : ConvexMeasureNs1482.IsTendstoEqPred20 sc := hS.polynomial_rings_exists_lem_300
  have val_fld_5644 : (3 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hTi.1)
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) val_fld_5644
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_log_height_hyp_12 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le val_fld_2864]
    have := Real.exp_one_lt_d9
    linarith
  have h_step_hyp_8952 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => le_trans (pow_le_pow_right₀ h_le_hyp_10286 hk) deriv_coeff_nat_deg_le_lem_6
  have h_eq_hyp_7082 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := CoreArithmeticNs644.convex_measure_le_lem_1492 (a := Θ ^ 3) (T := sc.T) 1000 (by norm_num) (by positivity)
      (by rw [← pow_mul]; exact h_step_hyp_8952 _ (by omega))
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) by norm_num] at this
  have h_le_hyp_8876 : Θ ^ 10 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have := CoreArithmeticNs644.convex_measure_le_lem_1492 (a := Θ ^ 10) (T := sc.T) 2000 (by norm_num) (by positivity)
      (by rw [← pow_mul]; exact h_step_hyp_8952 _ (by omega))
    rwa [show ((2000 : ℕ) : ℝ)⁻¹ = (1 / 2000 : ℝ) by norm_num] at this
  have h_le_hyp_11242 : (80000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_hyp_4388 10)) h_le_hyp_8876
  have hyz : sc.T ^ (1 / 1000 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_step_hyp_13012 : Real.log sc.T ≤ 2000 * sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Real.log (sc.T ^ (1 / 2000 : ℝ)) = (1 / 2000) * Real.log sc.T := Real.log_rpow val_fld_2864 _
    have h2 := Real.log_le_sub_one_of_pos (show 0 < sc.T ^ (1 / 2000 : ℝ) by linarith)
    linarith
  have h_log_height_hyp_32 : 40 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hyz, sq]
    have h1 := mul_le_mul_of_nonneg_right h_le_hyp_11242 (by linarith : (0 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ))
    linarith
  have hy0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
  have he1 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 1 := Real.rpow_nonneg val_fld_2864.le _
  have h_le_hyp_9838 : ConvexMeasureNs1482.tendstoDef sc 1 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
    simp only [ConvexMeasureNs1482.tendstoDef]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_980 : 2 * ConvexMeasureNs1482.tendstoDef sc 6 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
    simp only [ConvexMeasureNs1482.tendstoDef]
    have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 9)) =
        sc.T ^ ((1 / 3 : ℝ) ^ 6 - (1 / 3 : ℝ) ^ 9) * sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := by
      rw [← Real.rpow_add val_fld_2864]
      congr 1
      ring
    have IsSumExistsPred28 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6 - (1 / 3 : ℝ) ^ 9) :=
      Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have hp0 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_nonneg val_fld_2864.le _
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_right (le_trans (by linarith : (2 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)) IsSumExistsPred28) hp0
    linarith
  have hε0 : 0 < ε := hS.ε_pos
  have h_le_hyp_2576 : 0 < κ := by
    rw [hS.prop_fld_498]
    exact Nat.ceil_pos.2 (pow_pos (inv_pos.2 hε0) 2)
  haveI : Nonempty (MatrixLinearNs1586 κ m) := ⟨(⟨0, h_le_hyp_2576⟩, 0)⟩
  have hσ : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = κ * (m + 1) := by
      simp only [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    rw [hcard]
    have hk := hS.prop_fld_1410
    have hm := hS.prop_fld_2256
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hk (by linarith) (by positivity) h_le_hyp_6660
    have core_arithmetic_eq_lem_23628 : Θ + 1 ≤ Θ * Θ := by linarith [mul_le_mul_of_nonneg_right h_le_hyp_4388 h_le_hyp_6660]
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 3 :=
      le_trans (mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 h_le_hyp_6660) (le_of_eq (by ring))
    linarith
  have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)) := by
    rw [Real.one_le_sqrt]
    have : 0 < Fintype.card (MatrixLinearNs1586 κ m) := Fintype.card_pos
    exact_mod_cast this
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 := hS.convex_measure_le_lem_1188
    have ha : (1 : ℝ) ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) := by
      apply one_le_pow₀
      rw [Nat.cast_one, one_div]
      exact (one_le_inv₀ hε0).2 (by linarith [hS.card_le_lem_534])
    have hb : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ (1 : ℕ) := by
      rw [pow_one]
      have h3 : (1 : ℝ) ≤ κ := by exact_mod_cast h_le_hyp_2576
      have h4 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
      exact one_le_mul_of_one_le_of_one_le h3 h4
    have norm_le_lem_26 : (2 : ℝ) ≤ sc.T ^ c := le_trans (by linarith) (le_self_pow₀ val_fld_5822 (by omega))
    have hab : (1 : ℝ) ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ (1 : ℕ) :=
      one_le_mul_of_one_le_of_one_le ha hb
    calc (2 : ℝ) ≤ sc.T ^ c := norm_le_lem_26
      _ ≤ (((1 : ℕ) : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ (1 : ℕ) * sc.T ^ c :=
          le_mul_of_one_le_left (pow_nonneg val_fld_2864.le c) hab
      _ ≤ N := h1
  have hA1 : (1 : ℝ) ≤ (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 := by
    obtain ⟨e0, he0⟩ := h_eq_hyp_9522.1
    have hb := h_eq_hyp_9522.2.2 (⟨e0, he0⟩, fun _ => 1) (⟨0, h_le_hyp_2576⟩, 0)
    have h_eq_hyp_1908 : 2 ≤ N := by exact_mod_cast hN2
    haveI : Fact (1 < N) := ⟨by omega⟩
    have coeff_ne_zero_of_val_lem : convexMeasureDef_790 𝓔 N (⟨e0, he0⟩, fun _ => 1) (⟨0, h_le_hyp_2576⟩, 0) ≠ 0 := by
      show (N : ℤ) * e0 (⟨0, h_le_hyp_2576⟩, 0) + (((1 : ZMod N).val : ℕ) : ℤ) ≠ 0
      rw [ZMod.val_one]
      intro h0
      have hd : (N : ℤ) ∣ 1 := ⟨-(e0 (⟨0, h_le_hyp_2576⟩, 0)), by push_cast at h0; linear_combination h0⟩
      have := Int.eq_one_of_dvd_one (by positivity) hd
      omega
    have h1 : (1 : ℝ) ≤ |((convexMeasureDef_790 𝓔 N (⟨e0, he0⟩, fun _ => 1) (⟨0, h_le_hyp_2576⟩, 0) : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs coeff_ne_zero_of_val_lem
    linarith
  have h_step_hyp_26740 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) hS.prime_val_lt_lem_2.prop_fld_1688
  have h_mem_hyp_2814 : sc.T ≤ h * sc.T := le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740
  have h_le_hyp_13132 : sc.T ^ 4 ≤ (h * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ val_fld_2864.le h_mem_hyp_2814 4) (pow_le_pow_right₀ (by linarith) (by omega))
  have h_le_hyp_11488 : 0 ≤ (h * sc.T) ^ c := le_trans (by positivity) h_le_hyp_13132
  have hlo : (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) :=
    le_trans (le_mul_of_one_le_left h_le_hyp_11488 hA1) h_ideal_eq_hyp_24
  have hΓ : Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hc1 : (Fintype.card (MatrixLinearNs2330 𝓔 N) : ℝ) = (𝓔.card : ℝ) * (N : ℝ) ^ Fintype.card (MatrixLinearNs1586 κ m) := by
      simp [MatrixLinearNs2330, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    have h_step_hyp_4904 : (0 : ℝ) < 𝓔.card := by exact_mod_cast h_eq_hyp_9522.1.card_pos
    have val_fld_4070 : (0 : ℝ) < N := by linarith
    rw [hc1, Real.log_mul h_step_hyp_4904.ne' (by positivity), Real.log_pow]
    linarith
  have hU' : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_hyp_23306 : ∀ (Q : ℕ) [NeZero Q], (h * sc.T) ^ c ≤ Q → 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ i : ℕ, Nonempty (w.ConvexMeasureNs1206 sc Q ((coreArithmeticDef_2620 η m i).convex_measure_eq_lem_2594 h η)) :=
    fun Q _ => hE c h_step_hyp_39136 1 B x w sc h η ε Θ m κ kl val_fld_1420 N R hS Q
  haveI : Nonempty ↥𝓔 := h_eq_hyp_9522.1.to_subtype
  obtain ⟨y₀, hy₀⟩ : ∃ y : ConvexMeasureNs1988 w (MatrixLinearNs1586 κ m → ZMod N), y = push (tensorLiouvilleDef_10 (Equiv.prodComm (MatrixLinearNs1586 κ m → ZMod N) ↥𝓔)
      (PolynomialRingsNs52.convex_measure_eq_lem_4216 _) (convex_measure_prop_lem_130 (5 * m : ℝ≥0) Prod.fst (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R))) := ⟨_, rfl⟩
  have h_step_hyp_52972 : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun α : MatrixLinearNs1586 κ m => (coreArithmeticDef_2620 η m α.2).convex_measure_eq_lem_2594 h η) (ConvexMeasureNs1988.smul ((m : ℝ≥0)⁻¹) y₀)
      (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (δ + ConvexMeasureNs1482.tendstoDef sc 6 + 2 * ConvexMeasureNs1482.tendstoDef sc 1) := by
    intro Q _ hQq h_eq_hyp_6570 J
    obtain ⟨e₀, he₀⟩ : ∃ k : ℕ, k = ⌊U / Real.log 2⌋₊ := ⟨_, rfl⟩
    obtain ⟨Q₀, h_step_hyp_43780⟩ : ∃ Q' : ℕ, Q' = 2 ^ e₀ := ⟨_, rfl⟩
    haveI : NeZero Q₀ := ⟨by rw [h_step_hyp_43780]; exact pow_ne_zero _ two_ne_zero⟩
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_log_eq_hyp_10 : Real.log 2 < 1 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    have h_le_hyp_6554 : 0 ≤ U := le_trans (by positivity) val_fld_4958
    have h_log_le_hyp_1158 : Real.log (Q₀ : ℝ) = e₀ * Real.log 2 := by
      rw [h_step_hyp_43780, Nat.cast_pow, Real.log_pow]
      norm_num
    have h_log_hyp_568 : Real.log (Q₀ : ℝ) ≤ U := by
      rw [h_log_le_hyp_1158]
      have h1 : (e₀ : ℝ) ≤ U / Real.log 2 := by
        rw [he₀]
        exact Nat.floor_le (div_nonneg h_le_hyp_6554 polynomial_rings_mem_of_mvpoly_poly_lem_170.le)
      calc (e₀ : ℝ) * Real.log 2 ≤ U / Real.log 2 * Real.log 2 := mul_le_mul_of_nonneg_right h1 polynomial_rings_mem_of_mvpoly_poly_lem_170.le
        _ = U := div_mul_cancel₀ U polynomial_rings_mem_of_mvpoly_poly_lem_170.ne'
    have h_log_le_hyp_1028 : U - 1 ≤ Real.log (Q₀ : ℝ) := by
      rw [h_log_le_hyp_1158]
      have h1 : U / Real.log 2 < e₀ + 1 := by
        rw [he₀]
        exact Nat.lt_floor_add_one _
      rw [div_lt_iff₀ polynomial_rings_mem_of_mvpoly_poly_lem_170] at h1
      linarith
    have h_le_hyp_2994 := h_eq_hyp_6570 (⟨0, h_le_hyp_2576⟩, 0)
    have h_log_le_hyp_946 : 3 * sc.n * Real.log sc.Y ≤ Real.log (Q₀ : ℝ) := by linarith [h_le_hyp_2994.1, h_le_hyp_2994.2]
    have h_lt_hyp_814 : (0 : ℝ) < Q₀ := by
      rw [h_step_hyp_43780]
      positivity
    have h_exp_hyp_96 : Real.exp (3 * sc.n * Real.log sc.Y) ≤ Q₀ := CoreArithmeticNs644.exp_le_of_log_lem_22 h_lt_hyp_814 h_log_le_hyp_946
    have h_le_hyp_3598 : (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * (h * sc.T) ^ c ≤ Q₀ := le_trans h_ideal_eq_hyp_24 h_exp_hyp_96
    have h_le_hyp_9070 : (h * sc.T) ^ c ≤ Q₀ := le_trans hlo h_exp_hyp_96
    have h_log_hyp_182 : Real.log (Q₀ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    have J₀ : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc Q₀ ((coreArithmeticDef_2620 η m α.2).convex_measure_eq_lem_2594 h η) :=
      fun α => Classical.choice (h_step_hyp_23306 Q₀ h_le_hyp_9070 h_log_le_hyp_946 h_log_hyp_182 α.2)
    have H1 := h_le_hyp_4390 Q₀ ⟨e₀, h_step_hyp_43780⟩ h_le_hyp_3598 h_log_le_hyp_946 h_log_hyp_568 J₀
    have hex₀ : ∀ (Q' : ℕ) [NeZero Q'], Q₀ ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        ∀ α : MatrixLinearNs1586 κ m, Nonempty (w.ConvexMeasureNs1206 sc Q' ((coreArithmeticDef_2620 η m α.2).convex_measure_eq_lem_2594 h η)) := by
      intro Q' _ hQQ' h_step_hyp_50126 α
      have h1 : (Q₀ : ℝ) ≤ Q' := by exact_mod_cast hQQ'
      exact h_step_hyp_23306 Q' (le_trans h_le_hyp_9070 h1) (le_trans h_log_le_hyp_946 (Real.log_le_log h_lt_hyp_814 h1)) h_step_hyp_50126 α.2
    have ht : ∀ (γ : MatrixLinearNs2330 𝓔 N) (α : MatrixLinearNs1586 κ m), (|((-((N : ℤ) * γ.1.1 α) : ℤ) : ℝ)|) * sc.T ^ 4 ≤ Q₀ := by
      intro γ α
      have hb := h_eq_hyp_9522.2.2 (γ.1, 0) α
      have hr : convexMeasureDef_790 𝓔 N (γ.1, 0) α = (N : ℤ) * γ.1.1 α := by simp [convexMeasureDef_790]
      rw [hr] at hb
      have h1 : |((-((N : ℤ) * γ.1.1 α) : ℤ) : ℝ)| = |(((N : ℤ) * γ.1.1 α : ℤ) : ℝ)| := by
        push_cast
        exact abs_neg _
      rw [h1]
      calc |(((N : ℤ) * γ.1.1 α : ℤ) : ℝ)| * sc.T ^ 4
          ≤ (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * sc.T ^ 4 :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ ≤ (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * (h * sc.T) ^ c :=
            mul_le_mul_of_nonneg_left h_le_hyp_13132 (by linarith)
        _ ≤ Q₀ := h_le_hyp_3598
    have H2 := CombinatoricsGraphNs994.combinatorics_graph_prop_of_log_card_lem_10 (p := fun α : MatrixLinearNs1586 κ m => (coreArithmeticDef_2620 η m α.2).convex_measure_eq_lem_2594 h η) hTi hσ hΓ Q₀
      (by linarith) (by linarith) hex₀ J₀ (fun (γ : MatrixLinearNs2330 𝓔 N) (α : MatrixLinearNs1586 κ m) => -((N : ℤ) * γ.1.1 α)) ht 5
      (by norm_num)
    have h_eq_hyp_2600 := convex_measure_eq_lem_1682 H2 (m : ℝ≥0)
    have hiff : ∀ a a' : MatrixLinearNs2330 𝓔 N, (fun (γ : MatrixLinearNs2330 𝓔 N) (α : MatrixLinearNs1586 κ m) => -((N : ℤ) * γ.1.1 α)) a =
        (fun (γ : MatrixLinearNs2330 𝓔 N) (α : MatrixLinearNs1586 κ m) => -((N : ℤ) * γ.1.1 α)) a' ↔ a.1 = a'.1 := by
      intro a a'
      have val_fld_4070 : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
      constructor
      · intro hh
        apply Subtype.ext
        funext α
        have h1 := congrFun hh α
        simp only [neg_inj] at h1
        exact mul_left_cancel₀ val_fld_4070 h1
      · intro hh
        funext α
        simp only [hh]
    have h_step_hyp_23392 : convex_measure_prop_lem_130 (5 * m : ℝ≥0) Prod.fst (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) =
        add (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) (CoreArithmeticNs32.convexMeasureDef_880 (5 * m : ℝ≥0) (Prod.fst : MatrixLinearNs2330 𝓔 N → ↥𝓔)) :=
      ConvexMeasureNs1096.combinatorics_graph_eq_lem_3424 rfl
    have h_step_hyp_35690 : convex_measure_prop_lem_130 (5 * m : ℝ≥0) Prod.fst (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) =
        add (ConvexMeasureNs1988.smul (m : ℝ≥0) (CoreArithmeticNs32.convexMeasureDef_880 (w := w) 5
          (fun (γ : MatrixLinearNs2330 𝓔 N) (α : MatrixLinearNs1586 κ m) => -((N : ℤ) * γ.1.1 α)))) (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) := by
      apply ConvexMeasureNs1096.combinatorics_graph_eq_lem_3424
      funext X
      show (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R).Y X ⊞₂ (5 * m : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (X o).1) =
        (m : ℝ≥0) • ((5 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
          (fun o => (fun (γ : MatrixLinearNs2330 𝓔 N) (α : MatrixLinearNs1586 κ m) => -((N : ℤ) * γ.1.1 α)) (X o))) ⊞₂
          (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R).Y X
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090, smul_smul, mul_comm (m : ℝ≥0) 5]
      congr 2
      exact (CoreArithmeticNs644.core_arithmetic_eq_lem_23858 X _ (Prod.fst : MatrixLinearNs2330 𝓔 N → ↥𝓔) hiff).symm
    have h₁ : Le (zmodZmodDef_238 𝓔 N Q₀) (ConvexMeasureNs1988.smul (m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988))
        (convex_measure_prop_lem_130 (5 * m : ℝ≥0) Prod.fst (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R))
        (δ * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m))) := by
      rw [h_step_hyp_23392]
      exact convex_measure_prop_lem_6 H1 _
    have h₂ : Le (fun (B : MatrixLinearNs1586 κ m → ZMod Q₀) (γ : MatrixLinearNs2330 𝓔 N) α => B α + (((-((N : ℤ) * γ.1.1 α)) : ℤ) : ZMod Q₀))
        (ConvexMeasureNs1988.smul (m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988))
        (convex_measure_prop_lem_130 (5 * m : ℝ≥0) Prod.fst (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R)) ((m : ℝ≥0) * ConvexMeasureNs1482.tendstoDef sc 6) := by
      rw [h_step_hyp_35690]
      exact convex_measure_prop_lem_6 h_eq_hyp_2600 _
    have h₃ := combinatorics_graph_eq_lem_1052 h₁ h₂
    have h₄ := convex_measure_eq_lem_6596 h₃ (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.prodComm (MatrixLinearNs1586 κ m → ZMod N) ↥𝓔))
    have h₅ : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.smul (m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988)) y₀
        (δ * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)) + (m : ℝ≥0) * ConvexMeasureNs1482.tendstoDef sc 6) := by
      rw [hy₀]
      refine convex_measure_prop_lem_1648 (fun a p => ?_) h₄
      funext α
      simp only [zmodZmodDef_238, convexMeasureDef_790, IsZmodZmodEqPred20, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      push_cast
      ring
    have h₆ := convex_measure_eq_lem_1682 h₅ ((m : ℝ≥0)⁻¹)
    have hm0 : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (by have := hS.m_pos; omega)
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ConvexMeasureNs1988.smul ((m : ℝ≥0)⁻¹) (ConvexMeasureNs1988.smul (m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988)) =
        ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988 := by
      apply ConvexMeasureNs1096.combinatorics_graph_eq_lem_3424
      funext X
      show (m : ℝ≥0)⁻¹ • (m : ℝ≥0) • _ = _
      rw [smul_smul, inv_mul_cancel₀ hm0, one_smul]
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560] at h₆
    have h₇ : Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988) (ConvexMeasureNs1988.smul ((m : ℝ≥0)⁻¹) y₀)
        ((δ + ConvexMeasureNs1482.tendstoDef sc 6) * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m))) := by
      refine polynomial_rings_prop_lem_1776 h₆ ?_
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
      have h_ne_zero_hyp_2012 : (m : ℝ) ≠ 0 := by positivity
      have h_exp_le_hyp_48 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := Real.rpow_nonneg val_fld_2864.le _
      have hs0 : 0 ≤ Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)) := Real.sqrt_nonneg _
      have hmi : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
      have h_coeff_ne_zero_hyp_8 : 0 ≤ (m : ℝ)⁻¹ := by positivity
      have hds : 0 ≤ δ * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)) := mul_nonneg hδ hs0
      simp only [NNReal.coe_inv, NNReal.coe_natCast]
      calc (m : ℝ)⁻¹ * (δ * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)) + m * ConvexMeasureNs1482.tendstoDef sc 6)
          = (m : ℝ)⁻¹ * (δ * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m))) + ConvexMeasureNs1482.tendstoDef sc 6 := by
            rw [mul_add, ← mul_assoc (m : ℝ)⁻¹ (m : ℝ), inv_mul_cancel₀ h_ne_zero_hyp_2012, one_mul]
        _ ≤ δ * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)) + ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)) := by
            have h1 := mul_le_of_le_one_left hds hmi
            have h2 := le_mul_of_one_le_right h_exp_le_hyp_48 hM1
            linarith
        _ = (δ + ConvexMeasureNs1482.tendstoDef sc 6) * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)) := by ring
    have hq4 : ∀ α : MatrixLinearNs1586 κ m, ((fun _ : MatrixLinearNs1586 κ m => N) α : ℝ) * sc.T ^ 4 ≤ Q α := by
      intro α
      have h1 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
      exact le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (hQq α)
    have h_mem_hyp_1032 : ∀ α : MatrixLinearNs1586 κ m, (Q α : ℝ) * sc.T ^ 4 ≤ ((fun _ : MatrixLinearNs1586 κ m => Q₀) α : ℝ) := by
      intro α
      have h_step_hyp_19758 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      have hpos : (0 : ℝ) < Q α * sc.T ^ 4 := by positivity
      show (Q α : ℝ) * sc.T ^ 4 ≤ Q₀
      rw [← Real.log_le_log_iff hpos h_lt_hyp_814, Real.log_mul h_step_hyp_19758.ne' (by positivity), Real.log_pow]
      have := (h_eq_hyp_6570 α).2
      push_cast
      linarith
    exact ConvexMeasureNs1482.computable_abs_le_lem (Q₀ := fun _ : MatrixLinearNs1586 κ m => Q₀) (Q := Q) hTi hσ (ConvexMeasureNs1988.smul ((m : ℝ≥0)⁻¹) y₀)
      (fun _ => h_log_hyp_182) J₀ h₇ hq4 h_mem_hyp_1032 J
  have hA2 := ConvexMeasureNs1482.convex_measure_eq_of_log_card_lem_20 hTi hσ hU' ((5 : ℝ≥0)⁻¹) (ConvexMeasureNs1988.smul ((m : ℝ≥0)⁻¹) y₀)
    (fun Q _ _ h_eq_hyp_6570 α => by
      have h_ne_zero_hyp_604 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
      exact h_step_hyp_23306 (Q α) (le_trans hlo (CoreArithmeticNs644.exp_le_of_log_lem_22 h_ne_zero_hyp_604 (h_eq_hyp_6570 α).1)) (h_eq_hyp_6570 α).1
        (le_trans (h_eq_hyp_6570 α).2 hU') α.2) h_step_hyp_52972
  have hp : (fun α : MatrixLinearNs1586 κ m => (5 : ℝ≥0)⁻¹ • (coreArithmeticDef_2620 η m α.2).convex_measure_eq_lem_2594 h η) =
      fun α => (coreArithmeticDef_780 η m α.2).convex_measure_eq_lem_2594 h η := by
    funext α j μ
    simp only [Pi.smul_apply, smul_eq_mul, AbelianHeightsNs136.convex_measure_eq_lem_2594, coreArithmeticDef_780]
    split_ifs <;> simp [div_eq_inv_mul]
  have hy : ConvexMeasureNs1988.smul ((5 : ℝ≥0)⁻¹) (ConvexMeasureNs1988.smul ((m : ℝ≥0)⁻¹) y₀) = zmodDef_112 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R := by
    apply ConvexMeasureNs1096.combinatorics_graph_eq_lem_3424
    funext X
    rw [hy₀]
    show (5 : ℝ≥0)⁻¹ • (m : ℝ≥0)⁻¹ • _ = ((5 * m : ℝ≥0))⁻¹ • _
    rw [smul_smul, mul_inv]
  rw [hp, hy] at hA2
  unfold ConvexMeasureNs1482.ArtinGaloisMemNs2 at hA2 ⊢
  intro Q _ hQq h_eq_hyp_6570 J
  refine polynomial_rings_prop_lem_1776 (hA2 Q hQq h_eq_hyp_6570 J) ?_
  have hs0 : 0 ≤ Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)) := Real.sqrt_nonneg _
  apply mul_le_mul_of_nonneg_right _ hs0
  simp only [NNReal.coe_inv, NNReal.coe_ofNat, Nat.cast_one, one_mul]
  linarith

end ArtinDedekindLSeries.Base.CoreArithmeticNs1262
