module
public import Proofs.ConvexMeasure.ConvexMeasureNs1532LogLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs1532.ConvexMeasureNs2028
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.ConvexMeasureNs1532

theorem convex_measure_eq_lem_3188 (f : ℤ → ℕ) (k' m : ℕ) (k₀ k₁ : ℤ) (hm : ∀ k, f k ≤ m)
    (hs : ∀ k, f k ≠ 0 → k₀ ≤ k ∧ k < k₁) : (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f k - k').ConvexMeasureSitesNs2 m k₀ k₁ := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hj => ?_⟩
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    split_ifs <;> (simp; try omega)
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    split_ifs <;> simp
  · have := hm k
    simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    split_ifs with h1
    · omega
    · rfl
  · apply hs k
    intro h0
    apply hj
    simp [AbelianHeightsNs136.IsCoreArithmeticLtPred22, h0]

theorem convex_measure_le_lem_1792 {η : ℝ} (hη : 0 < η) {Λ : Type} {f : Λ → ℤ → ℕ} (hW : ConvexMeasureNs1968 η f) (t : Λ)
    (k : ℤ) (hk : f t k ≠ 0) : 0 ≤ k ∧ k < logDef_38 η := by
  obtain ⟨h0, h1⟩ := hW t k hk
  refine ⟨h0, ?_⟩
  have h2 : ((k : ℝ) + 1) * η ≤ Real.log 1.8 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    exact h1
  have h3 : (k : ℝ) + 1 ≤ Real.log 1.8 / η := by
    rw [le_div_iff₀ hη]
    exact h2
  have h4 : ((k + 1 : ℤ) : ℝ) ≤ ((⌈Real.log 1.8 / η⌉ : ℤ) : ℝ) := by
    push_cast
    exact h3.trans (Int.le_ceil _)
  have h5 := Int.cast_le.mp h4
  show k < ⌈Real.log 1.8 / η⌉
  omega

theorem convex_measure_le_lem_1576 (sc : CoreArithmeticNs3364) : sc.lo ≤ sc.Y := by
  have coeff_ne_zero_of_val_lem : sc.ω.S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [hS, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := coeff_ne_zero_of_val_lem
  exact (sc.computable_exists_lem_38 P hP).1.trans (sc.computable_exists_lem_38 P hP).2

theorem log_sqrt_le_lem_38 {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]
    ring
  linarith

theorem log_le_lem_154 {x b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hx1 : 1 ≤ x) (hx2 : 2 + c ≤ x)
    (hx3 : 16 * (b + 2) ^ 2 ≤ x) : (x + 2 + c) * (b + 2) * Real.log x ≤ x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hl := log_sqrt_le_lem_38 hx0
  have h_ne_zero_hyp_608 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hs : 4 * (b + 2) ≤ Real.sqrt x := by
    have h1 : (4 * (b + 2)) ^ 2 ≤ x := by nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  calc (x + 2 + c) * (b + 2) * Real.log x ≤ (2 * x) * (b + 2) * (2 * Real.sqrt x) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hl h_ne_zero_hyp_608 (by positivity)
    _ = x * (4 * (b + 2)) * Real.sqrt x := by ring
    _ ≤ x * Real.sqrt x * Real.sqrt x := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left hs hx0.le
    _ = x ^ 2 := by rw [mul_assoc, hsq]; ring

theorem log_le_lem_1252 {x T : ℝ} (hx : 100 ≤ x) (hT : x ^ 6000 ≤ T) :
    x ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 2 ∧ Real.log 2 + 10 * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 2 ∧
      T ^ (1 / 1000 : ℝ) ≤ T / 4 := by
  have hx0 : 0 < x := by linarith
  have h_prime_mem_hyp_6 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hu0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_prime_mem_hyp_6.le _
  have h_step_hyp_98 : T = (T ^ (1 / 1000 : ℝ)) ^ 1000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_prime_mem_hyp_6.le]
    norm_num
  set u := T ^ (1 / 1000 : ℝ) with hu
  have h_le_hyp_4202 : x ^ 6 ≤ u := by
    have h1 : (x ^ 6) ^ 1000 ≤ u ^ 1000 := by
      rw [← pow_mul, ← h_step_hyp_98]
      exact hT
    exact (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num)).mp h1
  have hx3 : (10 : ℝ) ^ 6 ≤ x ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hx 3
    norm_num at this ⊢
    linarith
  have h_step_hyp_48368 : x ^ 6 = x ^ 3 * x ^ 3 := by ring
  have linear_recurrence_eq_lem_486 : x ^ 3 ≤ u / 2 := by nlinarith
  have h_lt_hyp_562 : 4 ≤ u := by nlinarith
  refine ⟨linear_recurrence_eq_lem_486, ?_, ?_⟩
  · have core_arithmetic_eq_lem_15176 : x ^ 3 ≤ Real.sqrt u := by
      have h0 : (x ^ 3) ^ 2 ≤ u := by nlinarith
      have h1 := Real.sqrt_le_sqrt h0
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hlu := log_sqrt_le_lem_38 (by linarith : (0 : ℝ) < u)
    have h_norm_hyp_30 : Real.log T = 1000 * Real.log u := by
      conv_lhs => rw [h_step_hyp_98]
      rw [Real.log_pow]
      norm_num
    have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [h_norm_hyp_30]
    nlinarith
  · have h1 : u ^ 2 ≤ u ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [← h_step_hyp_98] at h1
    nlinarith

theorem log_exp_le_lem_152 : Real.log 5 ≤ 2 := by
  have h_eq_hyp_8202 : (5 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    nlinarith
  calc Real.log 5 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h_eq_hyp_8202
    _ = 2 := Real.log_exp 2

theorem convex_measure_prop_lem_1206 {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) (h η : ℝ) :
    ConvexMeasureNs1910 m (P.convex_measure_eq_lem_2594 h η) := by
  obtain ⟨hA, h1, hz, -⟩ := hP
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    have hc : Measurable fun μ : ℝ => ⌈Real.log (μ / h) / η⌉ :=
      Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)
    exact (Measurable.of_discrete (f := fun k : ℤ => P j (k - 1))).comp hc
  · unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    split_ifs
    · exact h1 _ _
    · exact zero_le_one
  · unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    split_ifs
    · exact hA _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
    split_ifs
    · exact hz _ _ hj
    · rfl

def IsExpAbsExistsPred10 : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS IsZmodLePred10 : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ IsZmodLePred10 → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : CombinatoricsGraphNs232) (sc sc' : CoreArithmeticNs3364) (h : ℝ) (k₀ : ℤ), ConvexMeasureNs30 IsZmodLePred10 B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → ConvexMeasureNs1482.IsTendstoEqPred20 sc' →
      LogStruct46 ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → IsLogLePred54 w sc' (h * Real.exp (-(k₀ * η))) η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ artinGaloisDef_162 cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → ConvexMeasureNs1968 η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ artinGaloisDef_162 → (2 : ℝ) ^ artinGaloisDef_162 ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      logCardSumDef_2 (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (convexMeasureDef_286 e₀ artinGaloisDef_162) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      ConvexMeasureStruct144 w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (convexMeasureDef_286 e₀ artinGaloisDef_162) E ρ o ε →
        (Real.log q ≤ sc'.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α : Fin N × Fin n × Fin M', ConvexMeasureNs1910 n ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => g α.1 (k + k₀) - α.2.1).convex_measure_eq_lem_2594 h η)) ∧
      (∀ α : Fin N × Fin n × Fin M', ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc'.T ^ 10 ≤ Q ∧
        Real.log Q ≤ sc'.T ^ (1 / 1000 : ℝ) ∧
        Nonempty (w.ConvexMeasureNs1206 sc' Q ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => g α.1 k - α.2.1).convex_measure_eq_lem_2594 (h * Real.exp (-(k₀ * η))) η))) ∧
      (∀ α : Fin N × Fin n × Fin M', r ≤ (α.2.1 : ℕ) →
        ∃ ζ : ZmodLogZmodStruct w sc' q ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => g α.1 k - α.2.1).convex_measure_eq_lem_2594 (h * Real.exp (-(k₀ * η))) η),
          ConvexMeasureNs1482.AbsZmodStruct2 ζ)

theorem convex_measure_eq_lem_840 : IsExpAbsExistsPred10 := by
  refine ⟨6000, fun c₄ hc₄ A a₄ ce cS IsZmodLePred10 hce h_eq_hyp_6320 B => ?_⟩
  refine ⟨max (max 100 (2 + (cS : ℝ))) (16 * (max B 0 + 2) ^ 2), ?_⟩
  intro x hx η hη val_fld_128 n hn hnx w sc sc' h k₀ h_step_hyp_62178 hk₀ h_step_hyp_20524 hn' hT' hY' matrix_linear_eq_zero_lem_1192 h_step_hyp_56632 hSE hSup q _ polynomial_rings_eq_lem_774 norm_le_lem_540
    r N M' g e₀ artinGaloisDef_162 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_step_hyp_43736 hg diff_on_diff_exists_lem_8 h_step_hyp_13998 h_step_hyp_38894 h_step_hyp_4904 val_fld_2826 h_lt_hyp_894 h_le_hyp_10326 h_le_hyp_1724 h_le_hyp_1830 hε0 prop_fld_734
    hD hR st
  have h_le_hyp_1736 : (100 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxc : 2 + (cS : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxb : 16 * (max B 0 + 2) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have h_le_hyp_8860 : 6000 ≤ IsZmodLePred10 := by
    have : c₄ ≤ c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have val_fld_1694 : x ^ 6000 ≤ sc.T := (pow_le_pow_right₀ hx1 h_le_hyp_8860).trans h_step_hyp_62178.artin_galois_le_lem_1846
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := log_le_lem_1252 h_le_hyp_1736 val_fld_1694
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have h_log_le_hyp_614 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have hu0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_lt_hyp_1728.le _
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hTY : sc.T ≤ sc.Y := by
    have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans h_step_hyp_62178.prop_fld_1688
    have h_mem_hyp_2814 : sc.T ≤ h * sc.T := le_mul_of_one_le_left h_lt_hyp_1728.le h_step_hyp_26740
    have h_le_hyp_4734 : (1 : ℝ) ≤ h * sc.T := val_fld_5822.trans h_mem_hyp_2814
    calc sc.T ≤ h * sc.T := h_mem_hyp_2814
      _ ≤ (h * sc.T) ^ IsZmodLePred10 := le_self_pow₀ h_le_hyp_4734 (by omega)
      _ ≤ sc.lo := h_step_hyp_62178.convex_measure_le_lem_1784
      _ ≤ sc.Y := convex_measure_le_lem_1576 sc
  have h_log_le_hyp_1172 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log h_lt_hyp_1728 hTY
  have h_log_le_hyp_978 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_log_le_hyp_1074 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have h_eq_hyp_7758 : 0 ≤ max B 0 := le_max_right _ _
  have h_log_le_hyp_788 : Real.log sc.Y ≤ max B 0 * Real.log x :=
    h_step_hyp_62178.log_le_fld_68.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_log_le_hyp_978)
  have h_log_le_hyp_808 : 0 ≤ Real.log sc.Y := h_log_le_hyp_614.trans h_log_le_hyp_1172
  have h_step_hyp_45944 : (n : ℝ) ≤ x := by
    have h1 : x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [Real.rpow_one] at h1
    exact hnx.trans h1
  have hrx : (r : ℝ) ≤ x := (Nat.cast_le.mpr hr).trans h_step_hyp_45944
  have hP := log_le_lem_154 h_eq_hyp_7758 (Nat.cast_nonneg cS) hx1 hxc hxb
  have h_card_hyp_30 : (cS : ℝ) * Real.log sc.T ≤ cS * (max B 0 * Real.log x) :=
    mul_le_mul_of_nonneg_left (h_log_le_hyp_1172.trans h_log_le_hyp_788) (Nat.cast_nonneg _)
  have h_step_hyp_30772 : 0 ≤ max B 0 * Real.log x := mul_nonneg h_eq_hyp_7758 h_log_le_hyp_978
  have h_deriv_dvd_hyp : ((n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ x ^ 2 := by
    have h1 : ((n : ℝ) + 2) * Real.log sc.Y ≤ (x + 2) * (max B 0 * Real.log x) :=
      mul_le_mul (by linarith) h_log_le_hyp_788 h_log_le_hyp_808 (by linarith)
    have e : (x + 2 + cS) * (max B 0 + 2) * Real.log x =
        (x + 2) * (max B 0 * Real.log x) + cS * (max B 0 * Real.log x) + 2 * ((x + 2 + cS) * Real.log x) := by ring
    have h2 : 0 ≤ (x + 2 + cS) * Real.log x := mul_nonneg (by linarith) h_log_le_hyp_978
    linarith
  have h5 := log_exp_le_lem_152
  have abelian_heights_not_of_deriv_coprime_lem : (r : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ x ^ 2 := by
    have h1 : (r : ℝ) * Real.log 5 ≤ x * 2 :=
      mul_le_mul hrx h5 (Real.log_nonneg (by norm_num)) hx0.le
    have h2 : x * 2 * 1 ≤ x * 2 * Real.log x := mul_le_mul_of_nonneg_left h_log_le_hyp_1074 (by linarith)
    have e : (x + 2 + cS) * (max B 0 + 2) * Real.log x =
        (x + 2) * (max B 0 * Real.log x) + cS * (max B 0 * Real.log x) + x * 2 * Real.log x +
          2 * ((2 + cS) * Real.log x) := by ring
    have h3 : 0 ≤ (x + 2) * (max B 0 * Real.log x) := mul_nonneg (by linarith) h_step_hyp_30772
    have h4 : 0 ≤ (2 + cS) * Real.log x := mul_nonneg (by linarith) h_log_le_hyp_978
    linarith
  have hrn : r ≤ sc'.n := hn' ▸ hr
  have h_log_eq_hyp_30 := hSup r hrn (((n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4)
    (by rw [hn', hY', hT']) (by rw [hT'])
  have h_step_hyp_2238 : ∀ α : Fin N × Fin n × Fin M',
      (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => g α.1 k - α.2.1).ConvexMeasureSitesNs2 r 0 (logDef_38 η) := fun α =>
    convex_measure_eq_lem_3188 (g α.1) α.2.1 r 0 (logDef_38 η) (hg α.1) (convex_measure_le_lem_1792 hη h_step_hyp_43736 α.1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hT']
    linarith
  · intro α
    have h_eq_hyp_1344 : (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => g α.1 (k + k₀) - α.2.1).ConvexMeasureSitesNs2 n (-k₀) (logDef_38 η - k₀) :=
      convex_measure_eq_lem_3188 (fun k => g α.1 (k + k₀)) α.2.1 n (-k₀) (logDef_38 η - k₀)
        (fun k => (hg α.1 _).trans hr) (fun k hk => by
          have := convex_measure_le_lem_1792 hη h_step_hyp_43736 α.1 (k + k₀) hk
          omega)
    exact convex_measure_prop_lem_1206 h_eq_hyp_1344 h η
  · intro α
    have hQ : NeZero (2 ^ artinGaloisDef_162) := ⟨pow_ne_zero _ two_ne_zero⟩
    have matrix_linear_eq_lem_12664 : ((2 ^ artinGaloisDef_162 : ℕ) : ℝ) = (2 : ℝ) ^ artinGaloisDef_162 := by push_cast; ring
    have h_ne_zero_hyp_604 : (0 : ℝ) < (2 : ℝ) ^ artinGaloisDef_162 := by positivity
    have h_ne_zero_hyp_2010 : (0 : ℝ) < sc.T ^ 10 := by positivity
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : Real.log q + 10 * Real.log sc.T ≤ Real.log ((2 ^ artinGaloisDef_162 : ℕ) : ℝ) := by
      rw [matrix_linear_eq_lem_12664]
      have h1 := Real.log_le_log (mul_pos polynomial_rings_eq_lem_1442 h_ne_zero_hyp_2010) h_step_hyp_13998
      rw [Real.log_mul polynomial_rings_eq_lem_1442.ne' h_ne_zero_hyp_2010.ne', Real.log_pow sc.T 10] at h1
      push_cast at h1
      linarith
    have mvpoly_poly_ideal_exists_lem_42 : Real.log ((2 ^ artinGaloisDef_162 : ℕ) : ℝ) ≤ Real.log 2 + Real.log q + 10 * Real.log sc.T := by
      rw [matrix_linear_eq_lem_12664]
      have h1 := Real.log_le_log h_ne_zero_hyp_604 h_step_hyp_38894
      rw [Real.log_mul (by positivity) h_ne_zero_hyp_2010.ne', Real.log_mul (by norm_num) polynomial_rings_eq_lem_1442.ne', Real.log_pow sc.T 10] at h1
      push_cast at h1
      linarith
    have h_log_hyp_300 : Real.log ((2 ^ artinGaloisDef_162 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    refine ⟨2 ^ artinGaloisDef_162, hQ, ?_, ?_, ?_⟩
    · rw [hT', matrix_linear_eq_lem_12664]
      exact h_step_hyp_13998
    · rw [hT']
      exact h_log_hyp_300
    · refine (h_log_eq_hyp_30 _ (h_step_hyp_2238 α)).1 (2 ^ artinGaloisDef_162) ?_ ?_
      · linarith
      · exact h_log_hyp_300.trans linear_recurrence_eq_lem_320
  · intro α _
    refine (h_log_eq_hyp_30 _ (h_step_hyp_2238 α)).2 q ?_ ?_
    · rw [hT']
      exact abelian_heights_not_of_deriv_coprime_lem.trans polynomial_rings_eq_lem_774
    · linarith

end ArtinDedekindLSeries.ConvexMeasureNs1532.ConvexMeasureNs2028
