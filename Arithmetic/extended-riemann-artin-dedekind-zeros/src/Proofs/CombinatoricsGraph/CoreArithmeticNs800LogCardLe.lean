module
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.CombinatoricsGraph.CoreArithmeticNs130LogCardLe
public import Proofs.CoreArithmetic.CoreArithmeticNs130CardLe202
public import Proofs.CombinatoricsGraph.CoreArithmeticNs130CombinatoricsGraphEq
public import Proofs.CoreArithmetic.CoreArithmeticNs96CoreArithmetic3648
public import Proofs.CombinatoricsGraph.CoreArithmeticNs130SumMem452
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.ConvexMeasure.CoreArithmeticNs800LogExp
public import Proofs.CombinatoricsGraph.CoreArithmeticNs800CombinatoricsGraphEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1924SqrtLe204

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.CoreArithmeticNs1924

open Classical

set_option maxHeartbeats 800000 in
theorem log_card_le_lem_110 (hH : IsExpGaloisExistsPred) (hT : ArtinDedekindLSeries.MatrixLinearNs28.IsLogExistsPred12) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
    ∀ A : ℝ, 0 ≤ A → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m r : ℕ) (G : Type) [Fintype G] [DecidableEq G]
      (κ : ℕ) (g : G × Fin κ → ℤ → ℕ) (ε₁ : ℝ) (side eq e₁ : ℕ) (D R o ε U δ X : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → 1 ≤ x → LogStruct c Θ sc h η (Fintype.card (G × Fin κ)) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 → C ≤ Θ →
    1 ≤ r → r ≤ m → (m : ℝ) ≤ sc.n → IsExpNeZeroPred η m g → Nonempty G →
    0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ → κ = ⌈ε₁⁻¹ ^ 2⌉₊ →
    side ≤ eq + 4 * sc.n → (2 : ℝ) ^ eq * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ 2 ^ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ eq →
    (2 : ℝ) ^ e₁ * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * sc.T ^ (2 * c) ≤ 2 ^ eq →
    (C / ε₁) ^ (2 * r) * sc.T ^ c ≤ 2 ^ e₁ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ 2 ^ e₁ →
    1 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * sc.T → 0 ≤ X →
    D ≤ h * (∑ α, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α)) η m 0 (logDef_38 η)) * (side * Real.log 2) +
      h * Fintype.card (G × Fin κ) * X →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ ε → ε ≤ 1 → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    CoreArithmeticStruct474 w sc h η (G × Fin κ) g (2 ^ side) D R o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (CoreArithmeticStruct356 w sc h η ((G × Fin κ) × Fin (r + 1)) (2 ^ eq) (2 ^ e₁)
      (fun α => IsCoreArithmeticLtPred40 r (g α.1) α.2) (fun α => IsLogLePred52 r η ⌊Real.log ε₁ / η⌋ α.2) (1 / 2) (1 / 2)
      (h * (∑ α : (G × Fin κ) × Fin (r + 1), AbelianHeightsNs136.wt (IsCoreArithmeticLtPred40 r (g α.1) α.2) η m 0 (logDef_38 η)) *
          (eq * Real.log 2) +
        C * h * Fintype.card ((G × Fin κ) × Fin (r + 1)) * (X + sc.n ^ 2))
      (Θ ^ C) (C * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ)))
      (C * Real.sqrt ((m + 1) * Fintype.card ((G × Fin κ) × Fin (r + 1))))
      (C * ε + C * r ^ 2 * o + Θ ^ (-A)) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
      (C * δ + C * r ^ 2 * o + Θ ^ (-A)) (C * r ^ 3 * Real.sqrt ε₁ + C * r ^ 2 * o + ConvexMeasureNs1482.tendstoDef sc 9)
      (sc.T ^ (1 / 1000 : ℝ)) 100 (C / sc.T)) := by
  obtain ⟨h_step_hyp_60790, C₂, h_step_hyp_2446, hK2⟩ := log_card_le_lem_26 hH
  obtain ⟨h_step_hyp_46334, h_mvpoly_poly_eq_hyp_2⟩ := card_le_lem_202 hH hT
  obtain ⟨h_step_hyp_42884, val_fld_1100⟩ := log_le_lem_376 hH hT
  refine ⟨max h_step_hyp_60790 (max h_step_hyp_46334 h_step_hyp_42884), fun ce hce => ?_⟩
  have h_le_hyp_13562 : h_step_hyp_60790 ≤ ce := le_trans (le_max_left _ _) hce
  have h_le_hyp_5136 : h_step_hyp_46334 ≤ ce := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce
  have h_le_hyp_12326 : h_step_hyp_42884 ≤ ce := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce
  obtain ⟨c₂, h_step_hyp_24778⟩ := hK2 ce h_le_hyp_13562
  obtain ⟨C₃, h_step_hyp_46790, h_eq_hyp_7318⟩ := h_mvpoly_poly_eq_hyp_2 ce h_le_hyp_5136
  obtain ⟨C₄, h_le_hyp_4958, c₄, h_step_hyp_22092⟩ := val_fld_1100 ce h_le_hyp_12326
  obtain ⟨C', h_step_hyp_9722, h_step_hyp_15632, h_step_hyp_88⟩ : ∃ C' : ℝ, C₂ ≤ C' ∧ C₃ ≤ C' ∧ C₄ ≤ C' :=
    ⟨max C₂ (max C₃ C₄), le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have h_le_hyp_4982 : 1 ≤ C' := le_trans h_step_hyp_2446 h_step_hyp_9722
  refine ⟨3 * C' + 8, by linarith, fun C hC A hA => ?_⟩
  obtain ⟨c₃, h_step_hyp_5842⟩ := h_eq_hyp_7318 A
  refine ⟨8 * (c₂ + c₃ + c₄), fun c hc => ?_⟩
  intro Θ B x w sc h η m r G _ _ κ g ε₁ side eq e₁ D R o ε U δ X hSE hx hSt core_arithmetic_mem_lem_832 h_step_hyp_40896 hr hrm hmn hg hG hε₁ h_le_hyp_10866
    h_step_hyp_11508 hκ h_step_hyp_57970 deriv_coeff_nat_deg_le_lem_6 h_step_hyp_57774 hq' h_le_hyp_7012 hq₁ h_step_hyp_27734 hR1 h_step_hyp_12692 hD0 h_step_hyp_27566 hX h_prod_le_hyp_10 h_le_hyp_1724 ho hε0 prop_fld_734 hδ val_fld_4958 polynomial_rings_le_lem_644 S
  have hΘ : 100 ≤ Θ := hSt.ge
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith
  have val_fld_5822 : 1 ≤ sc.T := le_trans (one_le_pow₀ h_le_hyp_10286) hSt.pow_le
  have h_step_hyp_26740 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) hSE.prop_fld_1688
  have hη := hSt.coeff_eq_lem_930
  have val_fld_128 := hSt.convex_measure_le_lem_2342
  have h_mem_hyp_2814 : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) h_step_hyp_26740
  have h_log_le_hyp_614 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_log_height_hyp_12 : Real.log sc.T ≤ Θ := le_trans (Real.log_le_log (by linarith) h_mem_hyp_2814) hSt.hT
  have h_le_hyp_5262 : 0 < κ := by rw [hκ]; exact Nat.ceil_pos.mpr (pow_pos (inv_pos.mpr hε₁) 2)
  haveI coeff_ne_zero_of_val_lem : Nonempty (G × Fin κ) := by obtain ⟨matrixLinearDef_936⟩ := hG; exact ⟨(matrixLinearDef_936, ⟨0, h_le_hyp_5262⟩)⟩
  have h_le_hyp_13734 : (1 : ℝ) ≤ Fintype.card (G × Fin κ) := by exact_mod_cast Fintype.card_pos
  have h_card_le_hyp_144 : (Fintype.card (G × Fin κ) : ℝ) ≤ Θ := hSt.names
  have hcard : Fintype.card ((G × Fin κ) × Fin (r + 1)) = Fintype.card (G × Fin κ) * (r + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrn : (r : ℝ) ≤ sc.n := le_trans (by exact_mod_cast hrm) hmn
  have h_log_eq_hyp_6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_log_lt_hyp_34 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h_le_hyp_6824 : (3 : ℝ) ^ r ≤ 2 ^ side := by
    have a1 : (1 : ℝ) ≤ 2 ^ eq := one_le_pow₀ (by norm_num)
    have a3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
    have polynomial_rings_le_lem_1128 : (0 : ℝ) ≤ 3 ^ r := by positivity
    calc (3 : ℝ) ^ r ≤ 2 ^ eq * 3 ^ r := le_mul_of_one_le_left polynomial_rings_le_lem_1128 a1
      _ ≤ 2 ^ eq * 3 ^ r * (r + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
      _ ≤ 2 ^ eq * 3 ^ r * (r + 1) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) a3
      _ ≤ 2 ^ side := deriv_coeff_nat_deg_le_lem_6
  have h_log_le_hyp_354 : 1 ≤ Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by norm_num))
  have h_le_hyp_2382 : (r : ℝ) ≤ Θ := by
    have a := Real.log_le_log (by positivity) h_le_hyp_6824
    rw [Real.log_pow, Real.log_pow] at a
    have b : (r : ℝ) * 1 ≤ r * Real.log 3 := mul_le_mul_of_nonneg_left h_log_le_hyp_354 (Nat.cast_nonneg r)
    linarith
  have h_le_hyp_13754 : C' ≤ Θ := by linarith
  have h_le_hyp_3822 : Θ ≤ C' * Θ ^ 7 := by
    have a : Θ ≤ Θ ^ 7 := by
      calc Θ = Θ ^ 1 := (pow_one _).symm
        _ ≤ Θ ^ 7 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
    have b : Θ ^ 7 ≤ C' * Θ ^ 7 := le_mul_of_one_le_left (by positivity) h_le_hyp_4982
    linarith
  have h_step_hyp_43678 : 0 ≤ C' * Θ ^ 7 := by linarith
  have h_le_hyp_1262 : C' * Θ ^ 7 ≤ Θ ^ 8 := by
    calc C' * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right h_le_hyp_13754 (by positivity)
      _ = Θ ^ 8 := by ring
  have hN2 : ((Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
    rw [hcard]; push_cast
    have a : (Fintype.card (G × Fin κ) : ℝ) * ((r : ℝ) + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h_card_le_hyp_144 (by linarith) (by positivity) h_le_hyp_6660
    have b : Θ ≤ Θ ^ 2 := le_self_pow₀ h_le_hyp_10286 (by norm_num)
    linarith only [a, b]
  have h_step_hyp_55878 : ∀ c' : ℕ, 8 * c' ≤ c →
      LogStruct c' (C' * Θ ^ 7) sc h η (Fintype.card ((G × Fin κ) × Fin (r + 1))) := by
    intro c' hc'
    refine ⟨by linarith, ?_, ?_, by linarith [hSt.eta], by linarith [hSt.coreArithmeticDef_1150], by linarith [hSt.hT], hη, val_fld_128,
      hSt.prop_fld_2204⟩
    · calc (C' * Θ ^ 7) ^ c' ≤ (Θ ^ 8) ^ c' := pow_le_pow_left₀ h_step_hyp_43678 h_le_hyp_1262 c'
        _ = Θ ^ (8 * c') := by rw [← pow_mul]
        _ ≤ Θ ^ c := pow_le_pow_right₀ h_le_hyp_10286 hc'
        _ ≤ sc.T := hSt.pow_le
    · have a : Θ ^ 3 ≤ Θ ^ 7 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
      have b : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
        calc 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Θ)
          _ = Θ ^ 3 := by ring
      have d : Θ ^ 7 ≤ C' * Θ ^ 7 := le_mul_of_one_le_left (by positivity) h_le_hyp_4982
      linarith
  have h_step_hyp_19686 : ∀ c' : ℕ, c' ≤ c → ConvexMeasureNs1532.LogStruct46 ce c' B x sc h := fun c' hc' => CutOutInWeight.CoreArithmeticNs96.core_arithmetic_prop_lem_3648 hx hc' hSE
  have hP0 : 0 ≤ 2 / 5 * h * C' * Θ ^ 6 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (pow_nonneg h_le_hyp_6660 6)
  obtain ⟨CoreArithmeticNs286, h_le_hyp_8984, h_le_hyp_6664⟩ : ∃ CoreArithmeticNs286 : ℕ, 2 / 5 * h * C' * Θ ^ 6 ≤ CoreArithmeticNs286 ∧ (CoreArithmeticNs286 : ℝ) ≤ 2 / 5 * h * C' * Θ ^ 6 + 1 :=
    ⟨⌈2 / 5 * h * C' * Θ ^ 6⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one hP0).le⟩
  have h_log_lt_hyp_62 : 0 ≤ Real.log ((2 ^ side : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)
  have h_log_hyp_16 : Real.log ((2 ^ side : ℕ) : ℝ) ≤ Θ := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]; rw [Real.log_pow]; exact h_step_hyp_57774
  have hlq : Real.log ((2 ^ side : ℕ) : ℝ) ≤ C' * Θ ^ 7 := le_trans h_log_hyp_16 h_le_hyp_3822
  have hrc : ∀ MatrixLinearNs356 : ℝ, 1 ≤ MatrixLinearNs356 → MatrixLinearNs356 ≤ C' →
      MatrixLinearNs356 * r ^ 2 * (R + Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1)) * Real.log ((2 ^ side : ℕ) : ℝ)) *
          Real.log sc.T) * (2 / 5 * h) ≤ CoreArithmeticNs286 ∧ (CoreArithmeticNs286 : ℝ) ≤ 2 / 5 * h * (C' * Θ ^ 7) ^ MatrixLinearNs356 := fun MatrixLinearNs356 h1 h2 =>
    sqrt_le_lem_204 h1 h2 hΘ h_step_hyp_26740 (Nat.cast_nonneg r) h_le_hyp_2382 (by linarith) h_step_hyp_12692 (Nat.cast_nonneg _) hN2 h_log_lt_hyp_62 h_log_hyp_16 h_log_le_hyp_614
      h_log_height_hyp_12 h_le_hyp_8984 h_le_hyp_6664
  have norm_le_lem_540 : ((2 ^ eq : ℕ) : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ ((2 ^ side : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]; exact deriv_coeff_nat_deg_le_lem_6
  have hUT : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have hc₂ : c₂ ≤ c := by omega
  have hc₃ : c₃ ≤ c := by omega
  have hc₄ : c₄ ≤ c := by omega
  have h_step_hyp_20686 : ∀ c' : ℕ, c' ≤ c → (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := fun c' hc' =>
    pow_le_pow_right₀ (le_trans val_fld_5822 h_mem_hyp_2814) hc'
  obtain ⟨h_step_hyp_23132, -, h_step_hyp_55218, h_step_hyp_15124⟩ := h_step_hyp_24778 (C' * Θ ^ 7) B x w sc h η m r (G × Fin κ) g (2 ^ side) (2 ^ eq) CoreArithmeticNs286 D R o ε
    U δ (h_step_hyp_19686 c₂ hc₂) (h_step_hyp_55878 c₂ (by omega)) hr hrm hmn hg norm_le_lem_540 hlq (hrc C₂ h_step_hyp_2446 h_step_hyp_9722).1 (hrc C₂ h_step_hyp_2446 h_step_hyp_9722).2 hD0
    h_step_hyp_27566 hR1 coeff_ne_zero_of_val_lem h_le_hyp_1724 ho hδ hUT S
  have h_step_hyp_5740 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₃ ≤ ((2 ^ eq : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rcases le_or_gt 0 (sc.Y ^ (3 * sc.n)) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left (h_step_hyp_20686 c₃ hc₃) hY) hq'
    · have : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₃ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) eq]
  obtain ⟨h_step_hyp_38712, h_step_hyp_39830⟩ := h_step_hyp_5842 (C' * Θ ^ 7) B x w sc h η m r (G × Fin κ) g (2 ^ side) (2 ^ eq) CoreArithmeticNs286 D R o ε U δ
    (h_step_hyp_19686 c₃ hc₃) (h_step_hyp_55878 c₃ (by omega)) hr hrm hmn hg hη val_fld_128 norm_le_lem_540 hlq h_step_hyp_5740 (hrc C₃ h_step_hyp_46790 h_step_hyp_15632).1
    (hrc C₃ h_step_hyp_46790 h_step_hyp_15632).2 hε0 prop_fld_734 hD0 h_step_hyp_27566 hR1 coeff_ne_zero_of_val_lem h_le_hyp_1724 ho hδ val_fld_4958 polynomial_rings_le_lem_644 S
  have val_fld_4990 : C₄ ≤ C := by linarith
  have h_finrank_le_hyp_86 : (1 : ℝ) ≤ ((κ * r : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_step_hyp_57760 : ((2 ^ e₁ : ℕ) : ℝ) * C₄ ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C₄) * sc.T ^ (2 * c₄) ≤
      ((2 ^ eq : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have a1 : C₄ ^ (2 * r) ≤ C ^ (2 * r) := pow_le_pow_left₀ (by linarith) val_fld_4990 _
    have a2 : ((κ * r : ℕ) : ℝ) ^ (2 * C₄) ≤ ((κ * r : ℕ) : ℝ) ^ (2 * C) :=
      Real.rpow_le_rpow_of_exponent_le h_finrank_le_hyp_86 (by linarith)
    have a3 : sc.T ^ (2 * c₄) ≤ sc.T ^ (2 * c) := pow_le_pow_right₀ val_fld_5822 (by omega)
    refine le_trans ?_ h_le_hyp_7012
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left a1 (by positivity)) a2
      (Real.rpow_nonneg (by linarith) _) (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))) a3
      (by positivity) ?_
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) (Real.rpow_nonneg (by linarith) _)
  have h_le_hyp_562 : (C₄ / ε₁) ^ (2 * r) * sc.T ^ c₄ ≤ ((2 ^ e₁ : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    have a1 : (C₄ / ε₁) ^ (2 * r) ≤ (C / ε₁) ^ (2 * r) :=
      pow_le_pow_left₀ (div_nonneg (by linarith) hε₁.le) (div_le_div_of_nonneg_right val_fld_4990 hε₁.le) _
    refine le_trans (mul_le_mul a1 (pow_le_pow_right₀ val_fld_5822 hc₄) (by positivity) ?_) hq₁
    exact pow_nonneg (div_nonneg (by linarith) hε₁.le) _
  have h_step_hyp_61288 : sc.Y ^ sc.n * (h * sc.T) ^ c₄ ≤ ((2 ^ e₁ : ℕ) : ℝ) := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left (h_step_hyp_20686 c₄ hc₄) hY) h_step_hyp_27734
    · have : sc.Y ^ sc.n * (h * sc.T) ^ c₄ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) _)
      linarith [pow_pos (by norm_num : (0 : ℝ) < 2) e₁]
  have h_le_hyp_13068 := h_step_hyp_22092 (C' * Θ ^ 7) B x w sc h η m r G κ g ε₁ (2 ^ side) (2 ^ eq) (2 ^ e₁) CoreArithmeticNs286 D R o ε U δ
    (h_step_hyp_19686 c₄ hc₄) (h_step_hyp_55878 c₄ (by omega)) hr hrm hmn hg hη val_fld_128 hG hε₁ h_le_hyp_10866 (le_trans h_step_hyp_11508 h_le_hyp_3822) hκ norm_le_lem_540 hlq h_step_hyp_57760
    h_le_hyp_562 h_step_hyp_61288 (hrc C₄ h_le_hyp_4958 h_step_hyp_88).1 (hrc C₄ h_le_hyp_4958 h_step_hyp_88).2 hD0 h_step_hyp_27566 hR1 h_le_hyp_1724 ho hδ hUT S
  have h_step_hyp_31568 : coreArithmeticDef_414 S.st.y ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt (Fintype.card (G × Fin κ)) :=
    sqrt_card_le_lem_2 hη (by linarith) val_fld_5822 hg hε0 S
  have h_lt_hyp_468 : 0 ≤ coreArithmeticDef_414 S.st.y := by
    unfold coreArithmeticDef_414
    split_ifs
    · exact dist_nonneg
    · exact le_refl 0
  have h_le_hyp_7992 : (C' * Θ ^ 7) ^ (-A) ≤ Θ ^ (-A) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) h_le_hyp_3822 (by linarith)
  have h_le_hyp_7788 : 0 ≤ Real.sqrt (Fintype.card ((G × Fin κ) × Fin (r + 1))) := Real.sqrt_nonneg _
  have hro : 0 ≤ (r : ℝ) ^ 2 * o := mul_nonneg (by positivity) h_le_hyp_1724
  have val_fld_1540 : C₂ ≤ C := by linarith
  have val_fld_1626 : C₃ ≤ C := by linarith
  refine ⟨⟨coreArithmeticDef_2248 r S.st.y (2 ^ eq) (Real.toNNReal (2 / 5 * h)) CoreArithmeticNs286, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine witt_subspace_prop_lem_1006 h_step_hyp_23132 ?_ ?_ ?_
    · have a1 : (CoreArithmeticNs286 : ℝ) / (2 / 5 * h) ≤ C' * Θ ^ 6 + 5 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      have a2 : C' * Θ ^ 6 ≤ Θ ^ 7 := by
        calc C' * Θ ^ 6 ≤ Θ * Θ ^ 6 := mul_le_mul_of_nonneg_right h_le_hyp_13754 (by positivity)
          _ = Θ ^ 7 := by ring
      have a3 : Θ ^ 7 + 5 ≤ Θ ^ 8 := by
        have mvpoly_poly_eq_lem_1986 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
        have polynomial_rings_eq_lem_4406 : 1 ≤ Θ ^ 7 := one_le_pow₀ h_le_hyp_10286
        have polynomial_rings_eq_lem_3516 : Θ ^ 8 = Θ * Θ ^ 7 := by ring
        linarith
      have polynomial_rings_le_lem_1128 : Θ ^ 8 ≤ Θ ^ C := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (by push_cast; linarith)
      linarith
    · have h_prod_ne_zero_hyp_6 : 0 ≤ ∑ α : G × Fin κ, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α)) η m 0 (logDef_38 η) :=
        Finset.sum_nonneg fun α _ => prime_spectrum_log_le_lem_2 _ hη.le _ _ _
      have h_eq_hyp_7034 : (∑ α : (G × Fin κ) × Fin (r + 1), AbelianHeightsNs136.wt (IsCoreArithmeticLtPred40 r (g α.1) α.2) η m 0 (logDef_38 η)) =
          ((r : ℝ) + 1) / 2 * ∑ α : G × Fin κ, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α)) η m 0 (logDef_38 η) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => combinatorics_graph_eq_of_sum_lem_24 η m r hr (g α) (hg.1 α) 0 (logDef_38 η)
      have hW : ∑ α : G × Fin κ, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α)) η m 0 (logDef_38 η) ≤
          (Fintype.card (G × Fin κ) : ℝ) * sc.n := by
        have hk : (0 : ℤ) ≤ logDef_38 η := Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
        have e1 := log_exp_le_lem_24 hη val_fld_128
        calc ∑ α : G × Fin κ, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α)) η m 0 (logDef_38 η) ≤ ∑ _α : G × Fin κ, (sc.n : ℝ) := by
              refine Finset.sum_le_sum fun α _ => ?_
              have a := exp_le_lem_526 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g α))
                (fun j k => by unfold AbelianHeightsNs136.IsCoreArithmeticLtPred22; split_ifs <;> simp) hη.le m hk
              have b := mul_le_mul_of_nonneg_left
                (by linarith : Real.exp (((logDef_38 η : ℤ) : ℝ) * η) - 1 ≤ 1) (Nat.cast_nonneg (α := ℝ) m)
              linarith
          _ = (Fintype.card (G × Fin κ) : ℝ) * sc.n := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hs : side * Real.log 2 ≤ eq * Real.log 2 + 4 * sc.n * Real.log 2 := by
        have a : (side : ℝ) ≤ eq + 4 * sc.n := by exact_mod_cast h_step_hyp_57970
        have b := mul_le_mul_of_nonneg_right a h_log_eq_hyp_6
        linarith
      have htc : sc.T ^ c₂ ≤ h := le_trans (pow_le_pow_right₀ val_fld_5822 hc₂) hSE.prop_fld_1688
      have infPlaceFinPlaceDiscrDef : 0 ≤ h := by linarith
      have h_le_hyp_9922 : 0 ≤ C₂ := by linarith
      have h_le_hyp_15458 : C₂ + 3 ≤ C := by linarith
      have H := core_arithmetic_prop_of_sqrt_lem_2 infPlaceFinPlaceDiscrDef h_prod_ne_zero_hyp_6 h_eq_hyp_7034 hW h_prod_le_hyp_10 hs h_log_eq_hyp_6 h_log_lt_hyp_34 hX hr hrn (Nat.cast_nonneg m) hmn h_le_hyp_13734
        hε0 prop_fld_734 h_lt_hyp_468 h_step_hyp_31568 h_le_hyp_9922 h_le_hyp_15458 htc
      refine le_trans H (le_of_eq ?_)
      rw [hcard]; push_cast; ring
    · have := mul_le_mul_of_nonneg_right val_fld_1540 hro
      linarith
  · have a1 := sqrt_le_lem_168 (Nat.cast_nonneg m) h_le_hyp_13734 prop_fld_734 h_step_hyp_31568
    have e2 : Real.sqrt ((m + 1) * (Fintype.card ((G × Fin κ) × Fin (r + 1)) : ℝ)) =
        Real.sqrt (m + 1) * (Real.sqrt (Fintype.card (G × Fin κ)) * Real.sqrt ((r : ℝ) + 1)) := by
      rw [hcard]; push_cast
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    rw [e2]
    have hsr : Real.sqrt (r : ℝ) ≤ Real.sqrt ((r : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have mvpoly_poly_eq_lem_1986 : Real.sqrt (r : ℝ) * (coreArithmeticDef_414 S.st.y + 1) ≤
        Real.sqrt ((r : ℝ) + 1) * (3 * Real.sqrt ((m : ℝ) + 1) * Real.sqrt (Fintype.card (G × Fin κ))) :=
      mul_le_mul hsr a1 (by linarith) (Real.sqrt_nonneg _)
    have polynomial_rings_eq_lem_4406 := mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 (by linarith : (0 : ℝ) ≤ C₂)
    have polynomial_rings_eq_lem_3516 : 0 ≤ Real.sqrt ((m : ℝ) + 1) * (Real.sqrt (Fintype.card (G × Fin κ)) * Real.sqrt ((r : ℝ) + 1)) := by
      positivity
    have polynomial_rings_exists_lem_690 := mul_le_mul_of_nonneg_right (by linarith : 3 * C₂ ≤ C) polynomial_rings_eq_lem_3516
    linarith
  · obtain ⟨ζ, hζ, hn⟩ := h_step_hyp_38712
    refine ⟨ζ, hζ, fun IsPolynomialRingsExistsPred146 h_mem_hyp_2608 => le_trans (hn IsPolynomialRingsExistsPred146 h_mem_hyp_2608) ?_⟩
    have c1 : C₃ * ε ≤ C * ε := mul_le_mul_of_nonneg_right val_fld_1626 hε0
    have c2 := mul_le_mul_of_nonneg_right val_fld_1626 hro
    exact mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_7788
  · refine CoreArithmeticNs2200.convex_measure_prop_lem_32 ?_ ?_ h_step_hyp_39830
    · have a : C₃ * (sc.n : ℝ) ≤ C * sc.n := mul_le_mul_of_nonneg_right val_fld_1626 (Nat.cast_nonneg _)
      have b : (c₃ : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc₃) h_log_le_hyp_614
      linarith
    · have a : C₃ * δ ≤ C * δ := mul_le_mul_of_nonneg_right val_fld_1626 hδ
      have b := mul_le_mul_of_nonneg_right val_fld_1626 hro
      linarith
  · intro ζ₁ hζ₁
    refine polynomial_rings_prop_lem_1776 (h_le_hyp_13068 ζ₁ hζ₁) (mul_le_mul_of_nonneg_right ?_ h_le_hyp_7788)
    have d1 := mul_le_mul_of_nonneg_right val_fld_4990 (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 3 * Real.sqrt ε₁)
    have d2 := mul_le_mul_of_nonneg_right val_fld_4990 hro
    linarith
  · exact convex_measure_prop_lem_278 h_step_hyp_15124 le_rfl (div_le_div_of_nonneg_right val_fld_1540 (by linarith))

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800
