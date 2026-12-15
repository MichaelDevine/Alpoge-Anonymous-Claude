module
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ConvexMeasureNs212ConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs212CardAbsZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs212CardLeInj
public import Proofs.ConvexMeasure.ConvexMeasureNs212ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs212ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

def IsLogExistsPred18 : Prop :=
  ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C c : ℕ, 8 ≤ C ∧ 2 ≤ c ∧ ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c₀ sc g →
    ArtinGaloisNs1314 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ), kl ≤ i₀ → i₀ + val_fld_1420 ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → val_fld_1420 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∃ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (convexMeasureDef_790 𝓔 N) ∧
      (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        PolynomialRingsNs52.MatrixLinearExpansionNs (MatrixLinearNs2814 (w := w) 𝓔 N ϖ R) (PolynomialRingsNs52.convex_measure_prop_lem_130 (5 * m : ℝ≥0) id (matrix_linear_le_lem_562 𝓔 N ϖ R)) (ConvexMeasureNs1482.tendstoDef sc 6) ∧
        PolynomialRingsNs52.TensorLiouvilleNs16 (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (ConvexMeasureNs1482.tendstoDef sc 7) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc N₁ (IsSumLePred86 g i₀ kl val_fld_1420 α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
            Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := N₁)) (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R)
              (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988))
              (C * m ^ 3 * √(ε * κ) + ConvexMeasureNs1482.tendstoDef sc 7))

set_option maxHeartbeats 800000 in
theorem convex_measure_eq_lem_1814 (hF : IsLogExistsPred34) (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : IsLogExistsPred18 := by
  obtain ⟨polynomialRingsDef_1176, cF, hFs⟩ := hF
  obtain ⟨CombinatoricsGraphNs366, matrixDef_390, absDef_164⟩ := ConvexMeasureNs212.exp_inj_le_lem
  obtain ⟨CoreArithmeticNs3844, matrixDef_284, hrank⟩ := ConvexMeasureNs212.exp_le_lem_304
  obtain ⟨IsDiffExistsPred4, matrixLinearDef_836, h_step_hyp_35958⟩ := ConvexMeasureNs212.exp_le_lem_408
  obtain ⟨cN, hmono⟩ := ConvexMeasureNs212.log_le_lem_1240
  obtain ⟨h_step_hyp_9946, h_step_hyp_36770⟩ := ConvexMeasureNs212.log_le_lem_764 hH
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = polynomialRingsDef_1176 + (CoreArithmeticNs3844 + IsDiffExistsPred4) * (polynomialRingsDef_1176 + 2) + 211 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 2 * A + 210 + CombinatoricsGraphNs366 + CoreArithmeticNs3844 + IsDiffExistsPred4 + polynomialRingsDef_1176 + 10 := ⟨_, rfl⟩
  obtain ⟨cr, h_step_hyp_41694⟩ : ∃ cr : ℕ, cr = matrixDef_284 + 10 := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, K₀ = 1000 * C + cr + cF + matrixDef_390 + matrixLinearDef_836 + cN + 20100 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 2 * K₀ + 2 * cN + 40 + h_step_hyp_9946 := ⟨_, rfl⟩
  refine ⟨K, fun ce hce => ?_⟩
  obtain ⟨c₂, hsup⟩ := h_step_hyp_36770 ce (by omega)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = K + c₂ := ⟨_, rfl⟩
  refine ⟨C, c, by omega, by omega, ?_⟩
  intro w sc g h_step_hyp_14068 h_nat_deg_eq_hyp hG h_le_hyp_8320 he hT ε Θ m κ hε prop_fld_734 hη hκ hm hmn h_le_hyp_6188 h_le_hyp_4042 h_le_hyp_13772 hY hΘ h_step_hyp_40896 prop_fld_1586 ϖ i₀ kl val_fld_1420 artin_galois_exists_lem_838 h_ne_hyp_194 hϖ
    h_step_hyp_35196 h_le_hyp_2592 N _ hN h_log_le_hyp_632
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_hyp_6722 : ∀ j, j ≤ K → ConvexMeasureNs326 j sc g := fun j hj => AnalyticZeroFree.ConvexMeasureNs326.mono hj h_step_hyp_14068
  have h_le_hyp_3498 : ∀ j, j ≤ c → Θ ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ h_le_hyp_10286 hj).trans prop_fld_1586
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β * sc.T := by
    have h1 : sc.T ^ c ≤ g.β := h_nat_deg_eq_hyp.2.2.1
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ val_fld_5822
    exact one_le_mul_of_one_le_of_one_le (h2.trans h1) val_fld_5822
  have h_sum_le_hyp_66 : ∀ j, j ≤ c → (g.β * sc.T) ^ j ≤ sc.G := fun j hj => (pow_le_pow_right₀ h_le_hyp_2972 hj).trans hG
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := le_trans val_fld_5822 sc.polynomial_rings_le_lem_1844
  have h_le_hyp_4924 : ∀ j, j ≤ c → sc.G ^ j ≤ sc.ω.Λ := fun j hj => (pow_le_pow_right₀ val_fld_2938 hj).trans h_le_hyp_8320
  have h_step_hyp_31332 : ∀ D : ℕ, D ≤ C → (D : ℝ) ≤ Θ := fun D hD => le_trans (by exact_mod_cast hD) h_step_hyp_40896
  have h_le_hyp_4006 : Θ ^ (1000 * C) ≤ sc.T := h_le_hyp_3498 _ (by omega)
  have h_le_hyp_7448 : 4 * Θ ≤ sc.T := by
    have h2 := h_le_hyp_3498 2 (by omega)
    nlinarith only [h2, hΘ]
  have h_step_hyp_10440 : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h := ConvexMeasureNs212.convex_measure_le_lem_3072 (j := 1) (r := 2000) h_le_hyp_10286 prop_fld_1586 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have h_card_lt_hyp := ConvexMeasureNs212.log_le_lem_648 hΘ prop_fld_1586 (by omega)
  have h_le_hyp_11368 : Real.log sc.Y ≤ Θ := by
    rcases le_or_gt (Real.log sc.Y) 0 with h | h
    · linarith
    · have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
      nlinarith only [hn, h, hY]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_hyp_32868 : (10 : ℝ) ≤ ε⁻¹ := by
    have h := one_div_le_one_div_of_le hε prop_fld_734
    norm_num at h
    linarith
  have h_le_hyp_14692 : ε⁻¹ ^ 2 ≤ (κ : ℝ) := hκ ▸ Nat.le_ceil _
  have h_le_hyp_2576 : (1 : ℝ) ≤ κ := le_trans (one_le_pow₀ (by linarith)) h_le_hyp_14692
  have h_le_hyp_5504 : 1 ≤ ε * (κ : ℝ) := by
    have h1 : ε * ε⁻¹ ^ 2 = ε⁻¹ := by field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h_le_hyp_14692 hε.le, h1, h_step_hyp_32868]
  have hs1 : (1 : ℝ) ≤ √(ε * κ) := Real.one_le_sqrt.mpr h_le_hyp_5504
  have val_fld_5610 : (1 : ℝ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have h_card_le_hyp_188 : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le h_le_hyp_2576 hm1
  have h_le_hyp_9056 : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ h_card_le_hyp_188
  have h_step_hyp_1450 : (1 : ℝ) ≤ (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ val_fld_5610) h_le_hyp_9056
  have h_lt_hyp_398 : (1 : ℝ) ≤ (C : ℝ) / ε := by rw [le_div_iff₀ hε]; linarith only [val_fld_5610, prop_fld_734]
  have h_le_hyp_2842 : ((κ * (m + 1) : ℕ) : ℝ) ≤ Θ ^ 3 := by
    have h1 : (m : ℝ) + 1 ≤ Θ * Θ := by nlinarith only [h_le_hyp_6188, hΘ]
    have h2 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (Θ * Θ) := mul_le_mul h_le_hyp_4042 h1 (by positivity) (by positivity)
    calc ((κ * (m + 1) : ℕ) : ℝ) = (κ : ℝ) * ((m : ℝ) + 1) := by push_cast; ring
      _ ≤ Θ * (Θ * Θ) := h2
      _ = Θ ^ 3 := by ring
  have hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine h_le_hyp_2842.trans ?_
    have h := ConvexMeasureNs212.convex_measure_le_lem_3072 (j := 3) (r := 1000) h_le_hyp_10286 prop_fld_1586 (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have h_le_hyp_10528 : sc.T ^ c ≤ N := by
    refine le_trans ?_ hN
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) := one_le_pow₀ h_lt_hyp_398
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h1 h_le_hyp_9056)
  have hNF : ∀ D : ℕ, D ≤ C → ∀ j r, j ≤ c → r ≤ m → ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ N := by
    intro D hD j r hj hr
    calc ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
          refine mul_le_mul ?_ (pow_le_pow_right₀ val_fld_5822 hj) (by positivity) (by positivity)
          calc ((D : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r := by gcongr <;> exact_mod_cast hD
            _ ≤ ((C : ℝ) / ε) ^ (2 * m) := pow_le_pow_right₀ h_lt_hyp_398 (by omega)
            _ ≤ _ := le_mul_of_one_le_right (by positivity) h_le_hyp_9056
      _ ≤ N := hN
  obtain ⟨𝓔, h_step_hyp_38796, hinj, log_height_finrank_log_le_lem_8, core_arithmetic_eq_lem_7230⟩ := hFs w sc g (h_step_hyp_6722 cF (by omega)) (h_sum_le_hyp_66 cF (by omega)) (h_le_hyp_4924 cF (by omega)) hT
    ε Θ m κ hε prop_fld_734 hη hκ hmn h_le_hyp_6188 h_le_hyp_4042 h_le_hyp_13772 h_le_hyp_11368 hΘ (h_step_hyp_31332 polynomialRingsDef_1176 (by omega)) (h_le_hyp_3498 cF (by omega)) ϖ i₀ kl val_fld_1420 artin_galois_exists_lem_838 h_ne_hyp_194 hϖ h_step_hyp_35196 h_le_hyp_2592
    N (hNF polynomialRingsDef_1176 (by omega) cF m (by omega) le_rfl) h_log_le_hyp_632 m hm le_rfl
  have hsz' : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := by
    intro x α
    refine (log_height_finrank_log_le_lem_8 x α).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ m) (by positivity))
      (pow_le_pow_right₀ h_card_le_hyp_188 (by omega)) (by positivity) (by positivity)
    exact_mod_cast (show polynomialRingsDef_1176 ≤ C by omega)
  refine ⟨𝓔, h_step_hyp_38796, hinj, hsz', fun R hR1 h_le_hyp_668 => ?_⟩
  have h_le_hyp_394 : (ϖ : ℝ) * Θ ^ polynomialRingsDef_1176 ≤ R :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_10286 (by omega)) ϖ.2) hR1
  obtain ⟨h_step_hyp_49996, hsupp⟩ := core_arithmetic_eq_lem_7230 R h_le_hyp_394 h_le_hyp_668
  have h_step_hyp_1460 : ∀ j, j ≤ c → sc.T ^ j ≤ N := fun j hj => (pow_le_pow_right₀ val_fld_5822 hj).trans h_le_hyp_10528
  have h_eq_hyp_7456 := absDef_164 C K₀ (by omega) (by omega) (w := w) (𝓔 := 𝓔) (h_step_hyp_6722 K₀ (by omega)) hT hε hκ h_le_hyp_6188 h_le_hyp_4042 hΘ h_step_hyp_40896
    (h_le_hyp_3498 K₀ (by omega)) hϖ hR1 h_le_hyp_668 hinj hsz' h_log_le_hyp_632 (h_step_hyp_1460 K₀ (by omega))
  refine ⟨h_step_hyp_49996, h_eq_hyp_7456, ?_⟩
  intro N₁ _ hN₁ hN₁' ζ hζ
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have core_arithmetic_eq_lem_1284 : sc.T ≤ t := ht ▸ Nat.le_ceil _
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by rw [ht]; exact (Nat.ceil_pos.mpr val_fld_2864).ne'
  have polynomial_rings_eq_lem_2624 : (t : ℝ) ≤ sc.T ^ 2 := by
    have h := Nat.ceil_lt_add_one val_fld_2864.le
    rw [← ht] at h
    nlinarith only [h, sc.artin_galois_le_lem_1846]
  have htp : ∀ a : ℕ, sc.T ^ a ≤ (t : ℝ) ^ a ∧ (t : ℝ) ^ a ≤ sc.T ^ (2 * a) := fun a =>
    ⟨pow_le_pow_left₀ val_fld_2864.le core_arithmetic_eq_lem_1284 a, by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) polynomial_rings_eq_lem_2624 a⟩
  have h_le_hyp_8122 : ∀ j, j ≤ c → (N₁ : ℝ) * sc.T ^ j ≤ N := by
    intro j hj
    calc (N₁ : ℝ) * sc.T ^ j ≤ (N₁ : ℝ) * ((C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) * sc.T ^ c :=
          mul_le_mul (le_mul_of_one_le_right (Nat.cast_nonneg _) h_step_hyp_1450) (pow_le_pow_right₀ val_fld_5822 hj) (by positivity)
            (by positivity)
      _ = (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by ring
      _ ≤ N := hN₁
  have h_step_hyp_40392 : ∀ D : ℕ, D ≤ C → ∀ j r, j ≤ c → r ≤ m → ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ N₁ := by
    intro D hD j r hj hr
    calc ((D : ℝ) / ε) ^ r * sc.T ^ j ≤ ((C : ℝ) / ε) ^ m * sc.T ^ c := by
          refine mul_le_mul ?_ (pow_le_pow_right₀ val_fld_5822 hj) (by positivity) (by positivity)
          calc ((D : ℝ) / ε) ^ r ≤ ((C : ℝ) / ε) ^ r := by gcongr <;> exact_mod_cast hD
            _ ≤ ((C : ℝ) / ε) ^ m := pow_le_pow_right₀ h_lt_hyp_398 hr
      _ ≤ N₁ := hN₁'
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = N₁ * t ^ (cN + 11) := ⟨_, rfl⟩
  haveI : NeZero Q := ⟨by rw [hQ]; exact Nat.mul_ne_zero (NeZero.ne N₁) (pow_ne_zero _ matrix_linear_exists_lem_1318)⟩
  have h_step_hyp_20778 : ∀ j, j ≤ cN + 11 → (N₁ : ℝ) * sc.T ^ j ≤ Q := by
    intro j hj
    rw [hQ]
    push_cast
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ val_fld_5822 hj).trans (htp _).1) (by positivity)
  have h_log_le_hyp_132 : (Q : ℝ) ≤ N₁ * sc.T ^ (2 * (cN + 11)) := by
    rw [hQ]
    push_cast
    exact mul_le_mul_of_nonneg_left (htp _).2 (by positivity)
  have h_le_hyp_4876 : (Q : ℝ) * sc.T ^ 10 ≤ N := by
    calc (Q : ℝ) * sc.T ^ 10 ≤ N₁ * sc.T ^ (2 * (cN + 11)) * sc.T ^ 10 := by gcongr
      _ = N₁ * sc.T ^ (2 * (cN + 11) + 10) := by ring
      _ ≤ N := h_le_hyp_8122 _ (by omega)
  have h_le_hyp_12324 : (Q : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ val_fld_5822)) h_le_hyp_4876
  have h_le_hyp_1838 : (N₁ : ℝ) ≤ Q := by simpa using h_step_hyp_20778 0 (by omega)
  have h_log_hyp_64 : Real.log Q ≤ Θ := (Real.log_le_log (ConvexMeasureNs212.log_le_lem_1462 Q) h_le_hyp_12324).trans h_log_le_hyp_632
  have h_log_hyp_282 : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ) := h_log_hyp_64.trans h_step_hyp_10440
  obtain ⟨τ, h_step_hyp_22742⟩ : ∃ τ : ℝ, τ = ((κ * (m + 1) : ℕ) : ℝ) / sc.T ^ 11 := ⟨_, rfl⟩
  have h_le_hyp_14124 : 0 < sc.T ^ 11 := by positivity
  have h_step_hyp_15398 : 0 ≤ τ := by rw [h_step_hyp_22742]; positivity
  have h_le_hyp_11378 : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ 11 :=
    h_le_hyp_2842.trans ((h_le_hyp_3498 3 (by omega)).trans (le_self_pow₀ val_fld_5822 (by norm_num)))
  have hτ₁ : τ ≤ 1 := by rw [h_step_hyp_22742]; exact (div_le_one h_le_hyp_14124).mpr h_le_hyp_11378
  have h_mem_hyp_4282 : ((κ * (m + 1) * N₁ : ℕ) : ℝ) ≤ τ * Q := by
    rw [h_step_hyp_22742, div_mul_eq_mul_div, le_div_iff₀ h_le_hyp_14124]
    calc ((κ * (m + 1) * N₁ : ℕ) : ℝ) * sc.T ^ 11 = ((κ * (m + 1) : ℕ) : ℝ) * ((N₁ : ℝ) * sc.T ^ 11) := by
          push_cast; ring
      _ ≤ ((κ * (m + 1) : ℕ) : ℝ) * Q := mul_le_mul_of_nonneg_left (h_step_hyp_20778 11 (by omega)) (by positivity)
  have h_mem_hyp_1942 : τ * Θ ^ C ≤ 1 := by
    rw [h_step_hyp_22742, div_mul_eq_mul_div, div_le_one h_le_hyp_14124]
    calc ((κ * (m + 1) : ℕ) : ℝ) * Θ ^ C ≤ Θ ^ 3 * Θ ^ C := by gcongr
      _ = Θ ^ (C + 3) := by ring
      _ ≤ sc.T := h_le_hyp_3498 _ (by omega)
      _ ≤ sc.T ^ 11 := le_self_pow₀ val_fld_5822 (by norm_num)
  have hkp := ConvexMeasureNs212.convex_measure_le_lem_1456 h_step_hyp_15398 hτ₁ h_mem_hyp_1942
  have h_le_hyp_10120 : ((10 : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ := by
    have h := h_step_hyp_40392 10 (by omega) c m le_rfl le_rfl
    push_cast at h
    exact h
  have h_log_le_hyp_708 : Real.log N₁ ≤ sc.T / 4 :=
    (Real.log_le_log (ConvexMeasureNs212.log_le_lem_1462 N₁) h_le_hyp_1838).trans (by linarith only [h_log_hyp_64, h_le_hyp_7448])
  have h_le_hyp_532 : ConvexMeasureNs212.ConvexMeasureNs848 w sc g i₀ kl val_fld_1420 m Q :=
    hsup c (by omega) w sc g (h_step_hyp_6722 h_step_hyp_9946 (by omega)) h_nat_deg_eq_hyp hG he hT Θ ε i₀ kl val_fld_1420 m hΘ prop_fld_1586 hY hε prop_fld_734 h_le_hyp_13772 hη artin_galois_exists_lem_838 h_ne_hyp_194 h_step_hyp_35196
      h_le_hyp_2592 hmn Q (h_le_hyp_10120.trans h_le_hyp_1838) (by linarith only [h_log_hyp_64, h_le_hyp_7448])
  have hsq : ConvexMeasureNs212.ConvexMeasureNs848 w sc g i₀ kl val_fld_1420 m N₁ :=
    hsup c (by omega) w sc g (h_step_hyp_6722 h_step_hyp_9946 (by omega)) h_nat_deg_eq_hyp hG he hT Θ ε i₀ kl val_fld_1420 m hΘ prop_fld_1586 hY hε prop_fld_734 h_le_hyp_13772 hη artin_galois_exists_lem_838 h_ne_hyp_194 h_step_hyp_35196
      h_le_hyp_2592 hmn N₁ h_le_hyp_10120 h_log_le_hyp_708
  have h0 : ∀ h_step_hyp_4124 : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc Q (IsSumZmodLePred g i₀ kl val_fld_1420 α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (h_step_hyp_4124 α)) →
      Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := Q)) (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R)
        (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_4124 α).toConvexMeasureNs1988)) ((polynomialRingsDef_1176 : ℝ) * (m : ℝ) ^ 2 * √(ε * κ)) :=
    fun h_step_hyp_4124 prop_fld_972 => hsupp Q h_le_hyp_4876 ((h_step_hyp_40392 polynomialRingsDef_1176 (by omega) cF m (by omega) le_rfl).trans h_le_hyp_1838)
      (fun α Q₀ _ h₁ h₂ => ConvexMeasureNs212.convex_measure_nonempty_of_log_lem h_ne_hyp_194 le_rfl h_le_hyp_532 α Q₀ h₁ h₂) h_step_hyp_4124 prop_fld_972
  have h_eq_hyp_7116 := ConvexMeasureNs212.convex_measure_le_lem_1384 sc 7
  have hbase : 0 ≤ (polynomialRingsDef_1176 : ℝ) * (m : ℝ) ^ 2 * √(ε * κ) := by positivity
  have hk : ∀ k, k < m → ∀ ζ₂ : ∀ β : MatrixLinearNs1586 κ k, ZmodLogZmodStruct w sc N₁ (IsSumZmodLePred g i₀ kl val_fld_1420 β), (∀ β, ConvexMeasureNs1482.AbsZmodStruct2 (ζ₂ β)) →
      Le (matrixZmodMatrixDef_6 (k := k) 𝓔 N (N₁ := N₁)) (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R)
        (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 ((m - k : ℕ) : ℝ≥0)) (ConvexMeasureNs1988.smul ((4 * m + k : ℕ) : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun β => (ζ₂ β).toConvexMeasureNs1988)))
        (((CoreArithmeticNs3844 : ℝ) + IsDiffExistsPred4) * ((polynomialRingsDef_1176 : ℝ) * (m : ℝ) ^ 2 * √(ε * κ) + (m + 1) * ConvexMeasureNs1482.tendstoDef sc 7)) := by
    intro k artin_galois_eq_lem_8704 ζ₂ hζ₂
    have h_le_hyp_5024 : 0 ≤ ((m : ℝ) + 1) * ConvexMeasureNs1482.tendstoDef sc 7 := by have := h_eq_hyp_7116.1; positivity
    rcases Nat.eq_zero_or_pos k with rfl | schemes_curves_mem_lem_272
    · have h := h_step_hyp_35958 C K₀ (by omega) (by omega) (w := w) (𝓔 := 𝓔) (kl := kl) (val_fld_1420 := val_fld_1420) (h_step_hyp_6722 K₀ (by omega)) hT hε hκ
        h_le_hyp_6188 h_le_hyp_4042 hΘ h_step_hyp_40896 (h_le_hyp_3498 K₀ (by omega)) hϖ hR1 h_le_hyp_668 hinj hsz' h_log_le_hyp_632 (h_step_hyp_1460 K₀ (by omega)) h_le_hyp_4006 hm
        (h_le_hyp_8122 K₀ (by omega)) h_eq_hyp_7456 ζ₂ hζ₂
      refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h ?_
      have h_eq_hyp_8466 : (IsDiffExistsPred4 : ℝ) ≤ (CoreArithmeticNs3844 : ℝ) + IsDiffExistsPred4 := le_add_of_nonneg_left (Nat.cast_nonneg CoreArithmeticNs3844)
      exact mul_le_mul h_eq_hyp_8466 (le_add_of_nonneg_left hbase) h_le_hyp_5024 (by positivity)
    · have h_lt_hyp_1962 : (k : ℝ) ≤ m := by exact_mod_cast artin_galois_eq_lem_8704.le
      have h := ConvexMeasureNs212.convex_measure_prop_lem_1432         hFs hrank (c := c) (K₀ := K₀) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) val_fld_5610 (h_step_hyp_6722 K₀ (by omega)) (h_sum_le_hyp_66 cF (by omega)) (h_le_hyp_4924 cF (by omega)) hT hε prop_fld_734 hη hκ h_le_hyp_2576 hmn
        h_le_hyp_6188 h_le_hyp_4042 h_le_hyp_13772 h_le_hyp_11368 hΘ h_step_hyp_40896 (h_le_hyp_3498 K₀ (by omega)) h_le_hyp_4006 artin_galois_exists_lem_838 h_ne_hyp_194 hϖ h_step_hyp_35196 h_le_hyp_2592 hinj hsz' h_log_le_hyp_632 (h_step_hyp_1460 K₀ (by omega)) hR1 h_le_hyp_668
        h_eq_hyp_7456 hN₁ (h_step_hyp_40392 polynomialRingsDef_1176 (by omega) cF k (by omega) artin_galois_eq_lem_8704.le) hsq schemes_curves_mem_lem_272 artin_galois_eq_lem_8704 ζ₂ hζ₂
      refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h ?_
      have zmodDef_324 : (CoreArithmeticNs3844 : ℝ) ≤ (CoreArithmeticNs3844 : ℝ) + IsDiffExistsPred4 := le_add_of_nonneg_right (Nat.cast_nonneg IsDiffExistsPred4)
      exact mul_le_mul zmodDef_324 (by gcongr) (by positivity) (by positivity)
  obtain ⟨ζ₁, hζ₁⟩ : ∃ ζ₁ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc Q (ConvexMeasureNs212.absDef_558 g i₀ kl val_fld_1420 m m α.2), ∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ₁ α) := by
    choose ζ₁ hζ₁ using fun α : MatrixLinearNs1586 κ m => ConvexMeasureNs212.convex_measure_prop_lem_1108 (kl := kl) h_ne_hyp_194 h_le_hyp_532 m α.2
    exact ⟨ζ₁, hζ₁⟩
  have h_step_hyp_57742 := ConvexMeasureNs212.convex_measure_prop_of_log_lem_16 hmn h_ne_hyp_194 hT h_card_lt_hyp hcard h_le_hyp_532 hsq (h_step_hyp_20778 10 (by omega)) h_log_hyp_282 h_eq_hyp_7456 h_step_hyp_15398 hτ₁ h_mem_hyp_4282
    h0 hk m le_rfl ζ₁ hζ₁
  have hfin := hmono hT hmn h_ne_hyp_194 h_card_lt_hyp h_le_hyp_532 (h_step_hyp_20778 cN (by omega)) h_log_hyp_282 ζ₁ ζ hζ₁ hζ h_step_hyp_57742 h_eq_hyp_7456 h_step_hyp_15398 hτ₁ h_mem_hyp_4282
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 hfin ?_
  have h_exp_le_hyp_48 := ConvexMeasureNs212.convex_measure_le_lem_592 (sc := sc) (k := 6) (by norm_num)
  have matrix_linear_eq_lem_6442 := ConvexMeasureNs212.convex_measure_le_lem_592 (sc := sc) (k := 2) (by norm_num)
  have h_eq_hyp_1290 := (ConvexMeasureNs212.convex_measure_le_lem_1384 sc 6).1
  have h_eq_hyp_6126 := (ConvexMeasureNs212.convex_measure_le_lem_1384 sc 2).1
  have h_sqrt_hyp_48 : √((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have hx1 : (1 : ℝ) ≤ ((κ * (m + 1) : ℕ) : ℝ) := by
      push_cast
      nlinarith only [h_le_hyp_2576, hm1]
    have h3 : Θ ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
      have h := ConvexMeasureNs212.convex_measure_le_lem_3072 (j := 3) (r := 2000) h_le_hyp_10286 prop_fld_1586 (by norm_num) (by omega)
      norm_num at h ⊢
      exact h
    calc √((κ * (m + 1) : ℕ) : ℝ) ≤ √(((κ * (m + 1) : ℕ) : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hx1])
      _ = ((κ * (m + 1) : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
      _ ≤ Θ ^ 3 := h_le_hyp_2842
      _ ≤ sc.T ^ (1 / 2000 : ℝ) := h3
  have core_arithmetic_eq_lem_23628 : ConvexMeasureNs1482.tendstoDef sc 6 * √((κ * (m + 1) : ℕ) : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left h_sqrt_hyp_48 h_eq_hyp_1290.le).trans h_exp_le_hyp_48
  have h2 : ConvexMeasureNs1482.tendstoDef sc 2 * √((κ * (m + 1) : ℕ) : ℝ) ≤ 1 := (mul_le_mul_of_nonneg_left h_sqrt_hyp_48 h_eq_hyp_6126.le).trans matrix_linear_eq_lem_6442
  have h_step_hyp_50626 : 2 * (polynomialRingsDef_1176 : ℝ) + 2 * ((CoreArithmeticNs3844 : ℝ) + IsDiffExistsPred4) * ((polynomialRingsDef_1176 : ℝ) + 2) + 632 ≤ C := by
    have h : 2 * polynomialRingsDef_1176 + 2 * (CoreArithmeticNs3844 + IsDiffExistsPred4) * (polynomialRingsDef_1176 + 2) + 632 ≤ C := by
      rw [hC, hA]
      linarith only []
    exact_mod_cast h
  exact ConvexMeasureNs212.convex_measure_prop_lem_730 h_step_hyp_50626 hm1 hs1 h_eq_hyp_7116.1.le h_eq_hyp_7116.2 (by positivity) core_arithmetic_eq_lem_23628 (by positivity) h2 (Real.sqrt_nonneg _) hkp

end ArtinDedekindLSeries.MatrixLinearNs28
