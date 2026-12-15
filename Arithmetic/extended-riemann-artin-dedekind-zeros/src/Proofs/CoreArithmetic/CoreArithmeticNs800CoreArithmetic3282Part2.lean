module
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CoreArithmeticNs130CardLe86
public import Proofs.CoreArithmetic.CoreArithmeticNs130CardLe1124
public import Proofs.CoreArithmetic.CoreArithmeticNs800CoreArithmeticNe
public import Proofs.CombinatoricsGraph.CoreArithmeticNs800CombinatoricsGraphEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs652PolynomialRingsLe
public import Proofs.CoreArithmetic.CoreArithmeticNs96CoreArithmetic3648
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

namespace CoreArithmeticNs1626

theorem core_arithmetic_prop_lem_3282 {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q q₁ : ℕ} [NeZero q]
    [NeZero q₁] {a b : σ → AbelianHeightsNs136} {θ c : ℝ≥0} {D R o ν e lo U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ}
    (S : CoreArithmeticStruct356 w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em) {D' R' o' ν' e' U' δ' h_step_hyp_37284 h_step_hyp_60832 em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (he : e ≤ e') (hU : U' ≤ U) (hδ : δ ≤ δ')
    (hδ₁ : δ₁ ≤ h_step_hyp_37284) (hΛ : h_step_hyp_51048 ≤ h_step_hyp_60832) (hem : em ≤ em') :
    Nonempty (CoreArithmeticStruct356 w sc h η σ q q₁ a b θ c D' R' o' ν' e' lo U' δ' h_step_hyp_37284 CoreArithmeticNs3798 h_step_hyp_60832 em') := by
  obtain ⟨ζ, hG, hN⟩ := S.sum_ne_zero_of_abs_lem
  exact ⟨{ y := S.y
           rat := ArtinDedekindLSeries.PolynomialRingsNs52.witt_subspace_prop_lem_1006 S.rat hR hD ho
           abs_le_lem_2132 := S.abs_le_lem_2132.trans hν
           sum_ne_zero_of_abs_lem := ⟨ζ, hG, fun X hX => (hN X hX).trans (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))⟩
           abv := ArtinDedekindLSeries.CoreArithmeticNs2200.convex_measure_prop_lem_32 hU hδ S.abv
           upper := fun ζ₁ hζ₁ => ArtinDedekindLSeries.PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (S.upper ζ₁ hζ₁)
             (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
           mod := ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_prop_lem_278 S.mod hΛ hem }⟩

theorem artin_galois_le_lem_3090 (sc : CoreArithmeticNs3364) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra coeff_ne_zero_of_val_lem
    rw [Finset.not_nonempty_iff_eq_empty] at coeff_ne_zero_of_val_lem
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [coeff_ne_zero_of_val_lem, Finset.sum_empty] at h1
    norm_num at h1
  have h7 := sc.ω.prop_fld_2172 P hP
  have h1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P : ℕ))
  exact h1.trans (sc.computable_exists_lem_38 P hP).2

theorem core_arithmetic_le_lem_6546 {sc : CoreArithmeticNs3364} {Θ : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (hc : 39366 ≤ c) (hT : Θ ^ c ≤ sc.T) :
    ConvexMeasureNs1482.tendstoDef sc 9 * Θ ^ 2 ≤ 1 := by
  have val_fld_2864 : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h1 : Θ ^ 2 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 9) := by
    have deriv_coeff_nat_deg_le_lem_6 : (Θ ^ 2) ^ (19683 : ℕ) ≤ sc.T := by
      rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hΘ (by omega)) hT
    have h2 := Real.rpow_le_rpow (by positivity) deriv_coeff_nat_deg_le_lem_6 (by positivity : (0 : ℝ) ≤ ((19683 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
    convert h2 using 2; norm_num
  unfold ConvexMeasureNs1482.tendstoDef
  rw [Real.rpow_neg val_fld_2864.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos val_fld_2864 _)]
  linarith

theorem core_arithmetic_le_lem_2534 (sc : CoreArithmeticNs3364) : 2 * sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(6 / 10 : ℝ)) := by
  have val_fld_2864 : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have e : sc.T ^ (-(6 / 10 : ℝ)) = sc.T ^ ((3 : ℝ) / 10) * sc.T ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_add val_fld_2864]; norm_num
  have hy0 : 0 ≤ sc.T ^ ((3 : ℝ) / 10) := Real.rpow_nonneg val_fld_2864.le _
  have h_step_hyp_48100 : (sc.T ^ ((3 : ℝ) / 10)) ^ (10 : ℕ) = sc.T ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast (sc.T ^ ((3 : ℝ) / 10)) 10, ← Real.rpow_mul val_fld_2864.le,
      show (3 : ℝ) / 10 * ((10 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : 2 ≤ sc.T ^ ((3 : ℝ) / 10) := by
    rcases lt_or_ge (sc.T ^ ((3 : ℝ) / 10)) 2 with hlt | IsSumExistsPred28
    · have h := pow_lt_pow_left₀ hlt hy0 (by norm_num : (10 : ℕ) ≠ 0)
      rw [h_step_hyp_48100] at h
      have val_fld_5644 : (100 : ℝ) ^ 3 ≤ sc.T ^ 3 := pow_le_pow_left₀ (by norm_num) sc.artin_galois_le_lem_1846 3
      norm_num at h val_fld_5644
      linarith
    · exact IsSumExistsPred28
  rw [e]
  have h_eq_hyp_32 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
  nlinarith

theorem core_arithmetic_le_lem_4960 {Θ y z : ℝ} {k : ℕ} (hΘ : 1 ≤ Θ) (h : y * k ≤ z) : (Θ ^ y) ^ k ≤ Θ ^ z := by
  rw [← Real.rpow_mul_natCast (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hΘ h

theorem core_arithmetic_le_lem_6360 {Θ a C : ℝ} (hΘ : 100 ≤ Θ) (ha : 0 ≤ a) (hC : a + 1 ≤ C) : Θ ^ a + 20 ≤ Θ ^ C := by
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have h1 : 1 ≤ Θ ^ a := Real.one_le_rpow (by linarith) ha
  have h2 : Θ ^ (a + 1) ≤ Θ ^ C := Real.rpow_le_rpow_of_exponent_le (by linarith) hC
  rw [Real.rpow_add_one h_le_hyp_6660.ne'] at h2
  nlinarith

theorem core_arithmetic_le_lem_2468 {Θ C₅ : ℝ} (hΘ : 100 ≤ Θ) (h_le_hyp_6276 : 1 ≤ C₅) :
    Θ ≤ Θ ^ (C₅ + 1) ∧ ∀ R : ℝ, R ≤ Θ → R + Θ ^ C₅ ≤ Θ ^ (C₅ + 1) := by
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have h_le_hyp_10286 : 1 ≤ Θ := by linarith
  have h1 : Θ ≤ Θ ^ C₅ := by simpa using Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 h_le_hyp_6276
  have e : Θ ^ (C₅ + 1) = Θ ^ C₅ * Θ := Real.rpow_add_one h_le_hyp_6660.ne' C₅
  refine ⟨?_, fun R hR => ?_⟩
  · rw [e]; nlinarith
  · rw [e]; nlinarith

theorem core_arithmetic_le_lem_756 {a : AbelianHeightsNs136} {η : ℝ} {m : ℕ} (ha : a.ConvexMeasureSitesNs2 m 0 (logDef_38 η)) (hη : 0 < η) (h_le_hyp_12562 : η ≤ 1 / 10000) :
    AbelianHeightsNs136.wt (coreArithmeticDef_1882 a (1 / 2)) η m 0 (logDef_38 η) ≤ 2 * m := by
  have h_prod_ne_zero_hyp_6 : 0 ≤ logDef_38 η := by
    unfold logDef_38; exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have h1 := exp_le_lem_526 (coreArithmeticDef_1882 a (1 / 2)) (fun j k => tsub_le_self.trans (ha.2.1 j k)) hη.le m h_prod_ne_zero_hyp_6
  have matrix_linear_eq_lem_5150 : Real.exp ((logDef_38 η : ℝ) * η) ≤ 2 := by
    have hc := Int.ceil_lt_add_one (Real.log 1.8 / η)
    have h_lt_hyp_1136 : (logDef_38 η : ℝ) * η ≤ Real.log 1.8 + η := by
      have h2 := mul_le_mul_of_nonneg_right hc.le hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
      unfold logDef_38; exact h2
    have diff_on_diff_exists_lem_8 : η ≤ Real.log (10 / 9) := by
      have h3 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
      norm_num at h3
      linarith
    calc Real.exp ((logDef_38 η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log (10 / 9)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 2 := by rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]; norm_num
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc AbelianHeightsNs136.wt (coreArithmeticDef_1882 a (1 / 2)) η m 0 (logDef_38 η) ≤ m * (Real.exp ((logDef_38 η : ℝ) * η) - 1) := h1
    _ ≤ m * (2 - 1) := mul_le_mul_of_nonneg_left (by linarith) hm0
    _ ≤ 2 * m := by linarith

end CoreArithmeticNs1626

open CoreArithmeticNs1626

set_option maxHeartbeats 800000 in
theorem log_card_le_lem_54 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (N' eq e₁ e₁' eq₂ e₃ : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ h_step_hyp_51048 em X : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → 1 ≤ x → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 → c * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / 20 →
    1 ≤ r → (m : ℝ) ≤ sc.n → (r : ℝ) ≤ sc.n → IsExpNeZeroPred η m g → Nonempty σ₀ →
    k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ Θ →
    Θ ^ (25 * C) ≤ N' → (N' : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (2 : ℝ) ^ e₁ * sc.T ^ 10 ≤ 2 ^ eq → (2 : ℝ) ^ eq₂ * sc.T ^ 10 ≤ 2 ^ eq →
    (2 : ℝ) ^ e₁' * sc.T ^ 10 ≤ 2 ^ e₁ → (2 : ℝ) ^ e₁' * sc.T ^ 10 ≤ 2 ^ eq₂ →
    (2 : ℝ) ^ e₃ * sc.T ^ 10 ≤ 2 ^ e₁' → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ e₃ →
    eq ≤ eq₂ + sc.n → eq * Real.log 2 ≤ Θ → η ≤ (eq * Real.log 2) ^ (-3 : ℝ) →
    1 ≤ R → R ≤ Θ → 0 ≤ D → N' * (D + sc.T ^ c) ≤ h * sc.T / 2 → 0 ≤ X →
    D ≤ h * (∑ α : σ₀ × Fin (r + 1), AbelianHeightsNs136.wt (IsCoreArithmeticLtPred40 r (g α.1) α.2) η m 0 (logDef_38 η)) * (eq * Real.log 2) +
      h * Fintype.card (σ₀ × Fin (r + 1)) * X →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) / 2 → 0 ≤ e → e ≤ 1 / 4 → e * sc.n * (eq * Real.log 2) ^ 2 ≤ sc.n ^ 2 →
    0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 5 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_step_hyp_51048 → h_step_hyp_51048 + 20 ≤ sc.T ^ (1 / 100 : ℝ) →
    CoreArithmeticStruct356 w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ e₁) (fun α => IsCoreArithmeticLtPred40 r (g α.1) α.2)
      (fun α => IsLogLePred52 r η k₀ α.2) (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) h_step_hyp_51048 em →
    Nonempty (CoreArithmeticStruct356 w sc h η ((σ₀ × Fin N') × Fin (r + 1)) (2 ^ eq₂) (2 ^ e₃)
      (fun α => coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r (g α.1.1) α.2) (1 / 2)) (fun α => IsLogLePred52 r η k₀ α.2) 0 (1 / 2)
      (h * (∑ α : (σ₀ × Fin N') × Fin (r + 1), AbelianHeightsNs136.wt (coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r (g α.1.1) α.2) (1 / 2)) η m 0
          (logDef_38 η)) * (eq₂ * Real.log 2) +
        C * h * Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) * (X + sc.n ^ 2))
      (Θ ^ C * N') (Real.sqrt N' * (o + 2 * sc.T ^ (-(9 / 10 : ℝ))))
      (C * Real.sqrt ((m + 1) * Fintype.card ((σ₀ × Fin N') × Fin (r + 1))))
      (C * (e + ConvexMeasureNs1482.tendstoDef sc 9)) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T)
      (C * (δ + ConvexMeasureNs1482.tendstoDef sc 9)) (C * (δ₁ + em + ConvexMeasureNs1482.tendstoDef sc 9)) (sc.T ^ (1 / 1000 : ℝ))
      (C * N' * (h_step_hyp_51048 + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨h_step_hyp_4566, C₅, h_le_hyp_6276, h₅⟩ := card_le_lem_86 hH
  obtain ⟨h_step_hyp_13800, C₆, h_le_hyp_10510, h₆⟩ := card_le_lem_1124 hH
  refine ⟨max h_step_hyp_4566 h_step_hyp_13800, fun ce hce => ?_⟩
  obtain ⟨h_step_hyp_20200, h_step_hyp_64⟩ := h₅ ce (le_of_max_le_left hce)
  obtain ⟨c₆, h_le_hyp_2792⟩ := h₆ ce (le_of_max_le_right hce)
  refine ⟨(C₅ + 1) * C₆ + 4 * C₆ + C₅ + 6, by nlinarith [mul_nonneg (show (0 : ℝ) ≤ C₅ + 1 by linarith) (show (0 : ℝ) ≤ C₆ by linarith)], fun C hC => ?_⟩
  refine ⟨h_step_hyp_20200 + c₆ + (⌈C₅⌉₊ + 1) * c₆ + 39367, fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g N' eq e₁ e₁' eq₂ e₃ k₀ D R o ν e U δ δ₁ h_step_hyp_51048 em X hS hx hSt h_card_le_hyp_258 h_log_height_hyp_12 hr1
    hmn hrn h_lin_indep_not_hyp coeff_ne_zero_of_val_lem hk₀ matrix_linear_eq_lem_5150 h_le_hyp_7014 h_le_hyp_12070 polynomial_rings_eq_lem_774 norm_le_lem_540 hq3 hq4 h_le_hyp_872 h_lt_hyp_44 heq h_step_hyp_12210 hη hR1 h_step_hyp_12692 hD0 h_eq_hyp_3928 hX h_prod_le_hyp_10 h_le_hyp_1724 ho he0 he
    abs_exists_lem_488 prop_fld_1244 val_fld_4958 polynomial_rings_le_lem_644 h_le_hyp_2888 h_ne_zero_hyp_598 h_le_hyp_6862 hΛ hUp
  haveI := coeff_ne_zero_of_val_lem
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith only [hΘ]
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith only [hΘ]
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith only [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith only [val_fld_5822]
  have prop_fld_1586 : Θ ^ c ≤ sc.T := hSt.pow_le
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans hS.prop_fld_1688
  have h_mem_hyp_2814 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have hY : (1 : ℝ) ≤ sc.Y := artin_galois_le_lem_3090 sc
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
  have h_lt_hyp_260 : 0 < η := hSt.coeff_eq_lem_930
  have h_le_hyp_12562 : η ≤ 1 / 10000 := hSt.convex_measure_le_lem_2342
  have h_eq_hyp_3754 : h_step_hyp_20200 ≤ c := by omega
  have h_step_hyp_53056 : c₆ ≤ c := by omega
  have h_le_hyp_2072 : sc.T ^ h_step_hyp_20200 ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 h_eq_hyp_3754
  have h_log_le_hyp_614 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_log_le_hyp_346 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_mem_hyp_2814
  have h_step_hyp_31332 : (C₅ + 1) * C₆ + 4 * C₆ + C₅ + 6 ≤ C := hC
  have h_le_hyp_10950 : 0 ≤ (C₅ + 1) * C₆ := mul_nonneg (by linarith only [h_le_hyp_6276]) (by linarith only [h_le_hyp_10510])
  have hN1 : (1 : ℝ) ≤ N' := le_trans (Real.one_le_rpow h_le_hyp_10286 (by linarith only [h_step_hyp_31332, h_le_hyp_10950, h_le_hyp_10510, h_le_hyp_6276])) h_le_hyp_7014
  have val_fld_4070 : (0 : ℝ) ≤ N' := by linarith only [hN1]
  have h_le_hyp_12808 : 0 ≤ sc.T ^ c := pow_nonneg val_fld_2864.le c
  have h_le_hyp_86 : D ≤ h * sc.T := by
    have h1 : (N' : ℝ) * D ≤ N' * (D + sc.T ^ c) := mul_le_mul_of_nonneg_left (by linarith only [h_le_hyp_12808]) val_fld_4070
    linarith only [le_mul_of_one_le_left hD0 hN1, h1, h_eq_hyp_3928, h_mem_hyp_2814]
  have h_step_hyp_29038 : ∀ α : σ₀ × Fin (r + 1), (IsCoreArithmeticLtPred40 r (g α.1) α.2).ConvexMeasureSitesNs2 m 0 (logDef_38 η) := fun α =>
    log_prop_lem_26 hr1 (fun k => h_lin_indep_not_hyp.1 α.1 k) (fun k hk => core_arithmetic_ne_zero_lem_262 h_lt_hyp_260 h_lin_indep_not_hyp α.1 k hk) α.2
  have h_step_hyp_16260 : ∀ α : σ₀ × Fin (r + 1), (IsLogLePred52 r η k₀ α.2).ConvexMeasureSitesNs2 r k₀ ⌈Real.log 2 / η⌉ := fun α =>
    log_prop_lem_22 h_lt_hyp_260 hr1 hk₀ α.2
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have h31 : (2 : ℝ) ^ e₃ ≤ 2 ^ e₁' := le_trans (le_mul_of_one_le_right (by positivity) h_ne_zero_hyp_2010) h_le_hyp_872
  have h_le_hyp_5166 : (2 : ℝ) ^ e₁' ≤ 2 ^ eq₂ := le_trans (le_mul_of_one_le_right (by positivity) h_ne_zero_hyp_2010) hq4
  have h_mem_hyp_2608 : (0 : ℝ) ≤ sc.Y := by linarith only [hY]
  have h_exists_hyp_348 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₆ ≤ (2 : ℝ) ^ e₃ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_hyp_2814 h_step_hyp_53056) (pow_nonneg h_mem_hyp_2608 _)) h_lt_hyp_44
  have h_le_hyp_6028 : sc.Y ^ sc.n * (h * sc.T) ^ h_step_hyp_20200 ≤ (2 : ℝ) ^ e₃ :=
    le_trans (mul_le_mul (pow_le_pow_right₀ hY (by omega)) (pow_le_pow_right₀ h_mem_hyp_2814 h_eq_hyp_3754) (pow_nonneg (by linarith only [h_mem_hyp_2814]) _)
      (pow_nonneg h_mem_hyp_2608 _)) h_lt_hyp_44
  have h_exp_hyp_112 : ConvexMeasureNs1482.tendstoDef sc 9 * Θ ^ 2 ≤ 1 := core_arithmetic_le_lem_6546 h_le_hyp_10286 (by omega) prop_fld_1586
  have h_le_hyp_4274 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := Real.rpow_nonneg val_fld_2864.le _
  have h_le_hyp_2356 : (4 : ℝ) ≤ Θ ^ 2 := by nlinarith only [hΘ]
  have h_le_hyp_10542 : ConvexMeasureNs1482.tendstoDef sc 9 ≤ 1 / 4 := by nlinarith only [h_exp_hyp_112, h_le_hyp_2356, h_le_hyp_4274]
  have h_le_hyp_1528 := core_arithmetic_le_lem_2534 sc
  have h_le_hyp_3416 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
  have h_step_hyp_61836 : 0 ≤ sc.T ^ (-(6 / 10 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
  have h_le_hyp_9752 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
  have h_log_le_hyp_286 : (h_step_hyp_20200 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h_eq_hyp_3754) h_log_le_hyp_614
  have h_le_hyp_10622 : 0 ≤ (h_step_hyp_20200 : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_614
  obtain ⟨h_step_hyp_19270, h_step_hyp_51218⟩ := core_arithmetic_le_lem_2468 hΘ h_le_hyp_6276
  have hcR : (C₅ + 1) * (c₆ : ℝ) ≤ (c : ℝ) := by
    have h1 : (⌈C₅⌉₊ + 1) * c₆ ≤ c := by omega
    have h2 : ((⌈C₅⌉₊ : ℝ) + 1) * c₆ ≤ c := by exact_mod_cast h1
    have h3 : C₅ ≤ (⌈C₅⌉₊ : ℝ) := Nat.le_ceil C₅
    nlinarith only [h2, h3, (Nat.cast_nonneg c₆ : (0 : ℝ) ≤ c₆)]
  have h_le_hyp_11364 : (Θ ^ (C₅ + 1)) ^ c₆ ≤ sc.T :=
    ((core_arithmetic_le_lem_4960 h_le_hyp_10286 hcR).trans_eq (Real.rpow_natCast Θ c)).trans prop_fld_1586
  have h_le_hyp_2464 : (Θ ^ (C₅ + 1)) ^ 25 ≤ (N' : ℝ) :=
    (core_arithmetic_le_lem_4960 h_le_hyp_10286 (show (C₅ + 1) * ((25 : ℕ) : ℝ) ≤ 25 * C by push_cast; linarith only [h_step_hyp_31332, h_le_hyp_10950, h_le_hyp_10510, h_le_hyp_6276])).trans h_le_hyp_7014
  have h_le_hyp_8666 : (Θ ^ (C₅ + 1)) ^ C₆ + 20 ≤ Θ ^ C := by
    rw [← Real.rpow_mul h_le_hyp_6660.le]; exact core_arithmetic_le_lem_6360 hΘ h_le_hyp_10950 (by linarith only [h_step_hyp_31332, h_le_hyp_10510, h_le_hyp_6276])
  have h_step_hyp_59406 : LogStruct h_step_hyp_20200 Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    ⟨hSt.ge, (pow_le_pow_right₀ h_le_hyp_10286 h_eq_hyp_3754).trans hSt.pow_le, hSt.names, hSt.eta, hSt.coreArithmeticDef_1150, hSt.hT, hSt.coeff_eq_lem_930,
      hSt.convex_measure_le_lem_2342, hSt.prop_fld_2204⟩
  have h_step_hyp_46798 : LogStruct c₆ (Θ ^ (C₅ + 1)) sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    ⟨by linarith only [hΘ, h_step_hyp_19270], h_le_hyp_11364, hSt.names.trans h_step_hyp_19270, hSt.eta.trans h_step_hyp_19270, hSt.coreArithmeticDef_1150.trans h_step_hyp_19270, hSt.hT.trans h_step_hyp_19270,
      hSt.coeff_eq_lem_930, hSt.convex_measure_le_lem_2342, hSt.prop_fld_2204⟩
  obtain ⟨MatrixLinearNs1934⟩ := h_step_hyp_64 Θ B x w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ e₁) (2 ^ e₁') (2 ^ eq₂) (2 ^ e₃)
    (fun α => IsCoreArithmeticLtPred40 r (g α.1) α.2) (fun α => IsLogLePred52 r η k₀ α.2) m r k₀ D R o ν e U δ δ₁
    (sc.T ^ (1 / 1000 : ℝ)) h_step_hyp_51048 em (ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96.core_arithmetic_prop_lem_3648 hx h_eq_hyp_3754 hS) h_step_hyp_59406 hmn hrn h_step_hyp_29038 h_step_hyp_16260 hk₀ matrix_linear_eq_lem_5150
    (by exact_mod_cast polynomial_rings_eq_lem_774) (by exact_mod_cast norm_le_lem_540) (by exact_mod_cast hq3) (by exact_mod_cast hq4)
    (by exact_mod_cast h_le_hyp_872) (by exact_mod_cast h_le_hyp_6028) (by push_cast; rw [Real.log_pow]; exact h_step_hyp_12210) hR1 h_step_hyp_12692
    inferInstance hD0 h_le_hyp_86 rfl h_le_hyp_1724 (by linarith only [ho, h_step_hyp_61836]) prop_fld_1244 (by linarith only [val_fld_4958, h_le_hyp_9752]) polynomial_rings_le_lem_644 h_le_hyp_2888 h_ne_zero_hyp_598
    h_le_hyp_6862 he0 (by linarith only [he]) (by linarith only [hΛ]) hUp
  have h_le_hyp_14562 : (N' : ℝ) * (D + sc.T ^ h_step_hyp_20200) ≤ h * sc.T / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [h_le_hyp_2072]) val_fld_4070).trans h_eq_hyp_3928
  have h_norm_le_hyp_76 : (c₆ : ℝ) * Real.log (h * sc.T) ≤ sc.n := by
    have h1 : (c₆ : ℝ) * Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_hyp_53056) h_log_le_hyp_346
    linarith only [h1, h_card_le_hyp_258, hn1]
  have h_le_hyp_4512 : 0 ≤ D + sc.T ^ h_step_hyp_20200 := add_nonneg hD0 (pow_nonneg val_fld_2864.le _)
  have h_le_hyp_10632 : D + sc.T ^ h_step_hyp_20200 ≤ h * sc.T := by
    linarith only [le_mul_of_one_le_left h_le_hyp_4512 hN1, h_le_hyp_14562, h_mem_hyp_2814]
  obtain ⟨ArtinGaloisNs2390⟩ := h_le_hyp_2792 (Θ ^ (C₅ + 1)) B x w sc h η sc.n m r σ₀ N' eq eq₂ (2 ^ e₃) k₀
    (fun α => IsCoreArithmeticLtPred40 r (g α.1) α.2) (fun α => IsLogLePred52 r η k₀ α.2) (D + sc.T ^ h_step_hyp_20200) (R + Θ ^ C₅)
    (o + sc.T ^ (-(9 / 10 : ℝ))) (C₅ * Real.sqrt ((m + 1) * Fintype.card (σ₀ × Fin (r + 1))))
    (e + ConvexMeasureNs1482.tendstoDef sc 9) (U - h_step_hyp_20200 * Real.log sc.T) (δ + ConvexMeasureNs1482.tendstoDef sc 9) (C₅ * δ₁ + C₅ * em + ConvexMeasureNs1482.tendstoDef sc 9)
    (sc.T ^ (1 / 1000 : ℝ)) (h_step_hyp_51048 + 20) em (ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96.core_arithmetic_prop_lem_3648 hx h_step_hyp_53056 hS) rfl h_step_hyp_46798 h_le_hyp_2464 h_le_hyp_12070 h_le_hyp_14562 hmn
    h_lt_hyp_260 h_le_hyp_12562 h_step_hyp_29038 h_step_hyp_16260 hk₀ h_norm_le_hyp_76 (h_exists_hyp_348.trans (h31.trans h_le_hyp_5166)) hη (matrix_linear_eq_lem_5150.trans h_step_hyp_19270) norm_le_lem_540
    (by exact_mod_cast h_le_hyp_872.trans h_le_hyp_5166) (by exact_mod_cast h_exists_hyp_348) (h_step_hyp_12210.trans h_step_hyp_19270)
    (by linarith only [hR1, Real.rpow_nonneg h_le_hyp_6660.le C₅]) (h_step_hyp_51218 R h_step_hyp_12692) coeff_ne_zero_of_val_lem hrn rfl h_le_hyp_4512 h_le_hyp_10632
    (by linarith only [he0, h_le_hyp_4274]) (by linarith only [he, h_le_hyp_10542]) (by linarith only [h_le_hyp_1724, h_le_hyp_3416])
    (by linarith only [ho, h_le_hyp_1528]) (by linarith only [prop_fld_1244, h_le_hyp_4274]) (by linarith only [val_fld_4958, h_log_le_hyp_286, h_log_height_hyp_12, h_le_hyp_9752])
    (by linarith only [polynomial_rings_le_lem_644, h_le_hyp_10622])
    (add_nonneg (add_nonneg (mul_nonneg (by linarith only [h_le_hyp_6276]) h_le_hyp_2888) (mul_nonneg (by linarith only [h_le_hyp_6276]) h_ne_zero_hyp_598)) h_le_hyp_4274)
    h_ne_zero_hyp_598 (by linarith only [h_le_hyp_6862]) hΛ MatrixLinearNs1934
  have hsq : (1 : ℝ) ≤ Real.sqrt N' := Real.one_le_sqrt.mpr hN1
  have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have h_log_le_hyp_544 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_le_hyp_4022 : 0 ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_544
  have hL : (eq : ℝ) * Real.log 2 ≤ eq₂ * Real.log 2 + sc.n := by
    have h1 : (eq : ℝ) ≤ eq₂ + sc.n := by exact_mod_cast heq
    have h2 : (sc.n : ℝ) * Real.log 2 ≤ sc.n := mul_le_of_le_one_right (by linarith only [hn1]) h_log_eq_hyp_6
    nlinarith only [h1, h2, h_log_le_hyp_544]
  have h_step_hyp_17672 : ConvexMeasureNs1482.tendstoDef sc 9 * sc.n * ((eq : ℝ) * Real.log 2) ^ 2 ≤ (sc.n : ℝ) ^ 2 := by
    have h_lt_hyp_1494 : ((eq : ℝ) * Real.log 2) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ h_le_hyp_4022 h_step_hyp_12210 2
    calc ConvexMeasureNs1482.tendstoDef sc 9 * sc.n * ((eq : ℝ) * Real.log 2) ^ 2 ≤ ConvexMeasureNs1482.tendstoDef sc 9 * sc.n * Θ ^ 2 :=
          mul_le_mul_of_nonneg_left h_lt_hyp_1494 (mul_nonneg h_le_hyp_4274 (by linarith only [hn1]))
      _ = sc.n * (ConvexMeasureNs1482.tendstoDef sc 9 * Θ ^ 2) := by ring
      _ ≤ sc.n * 1 := mul_le_mul_of_nonneg_left h_exp_hyp_112 (by linarith only [hn1])
      _ ≤ (sc.n : ℝ) ^ 2 := by nlinarith only [hn1]
  have hX2 : 0 ≤ X + (sc.n : ℝ) ^ 2 := add_nonneg hX (sq_nonneg _)
  refine core_arithmetic_prop_lem_3282 ArtinGaloisNs2390 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine le_trans (ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs652.polynomial_rings_le_lem (σ₀ := σ₀) (r := r) (N' := N')
      (fun α => AbelianHeightsNs136.wt (coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r (g α.1) α.2) (1 / 2)) η m 0 (logDef_38 η))
      (fun α => AbelianHeightsNs136.wt (coreArithmeticDef_464 (IsCoreArithmeticLtPred40 r (g α.1) α.2) (1 / 2)) η m 0 (logDef_38 η))
      (fun α => AbelianHeightsNs136.wt (IsCoreArithmeticLtPred40 r (g α.1) α.2) η m 0 (logDef_38 η)) (by linarith only [h_step_hyp_26740]) hN1 hX hL hn1 hmn he0 abs_exists_lem_488
      h_le_hyp_4274 h_step_hyp_17672 (h_le_hyp_2072.trans hS.prop_fld_1688) (by linarith only [h_le_hyp_10510]) h_prod_le_hyp_10 (fun α => combinatorics_graph_eq_lem_1540 _ _ _ _ _ _)
      (fun α => ⟨prime_spectrum_log_le_lem_2 _ h_lt_hyp_260.le _ _ _, core_arithmetic_le_lem_756 (h_step_hyp_29038 α) h_lt_hyp_260 h_le_hyp_12562⟩)) ?_
    have h1 : (4 * C₆ + 4) * h * (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) * (X + (sc.n : ℝ) ^ 2) ≤
        C * h * (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) * (X + (sc.n : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ hX2
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right (by linarith only [h_step_hyp_31332, h_le_hyp_10950, h_le_hyp_6276, h_le_hyp_10510]) (by linarith only [h_step_hyp_26740])
    linarith only [h1]
  · exact mul_le_mul_of_nonneg_right (by linarith only [h_le_hyp_8666]) val_fld_4070
  · nlinarith only [mul_le_mul_of_nonneg_right hsq h_le_hyp_3416]
  · exact mul_le_mul_of_nonneg_right (by linarith only [h_step_hyp_31332, h_le_hyp_10950, h_le_hyp_6276, h_le_hyp_10510]) (Real.sqrt_nonneg _)
  · have h1 := mul_le_mul_of_nonneg_right (show C₆ + 1 ≤ C by linarith only [h_step_hyp_31332, h_le_hyp_10950, h_le_hyp_6276, h_le_hyp_10510]) (add_nonneg he0 h_le_hyp_4274)
    linarith only [h1, he0]
  · have h1 : ((h_step_hyp_20200 : ℝ) + c₆) * Real.log sc.T ≤ c * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : h_step_hyp_20200 + c₆ ≤ c)) h_log_le_hyp_614
    linarith only [h1]
  · have h1 := mul_le_mul_of_nonneg_right (show C₆ + 1 ≤ C by linarith only [h_step_hyp_31332, h_le_hyp_10950, h_le_hyp_6276, h_le_hyp_10510]) (add_nonneg prop_fld_1244 h_le_hyp_4274)
    linarith only [h1, prop_fld_1244]
  · have h1 := mul_le_mul_of_nonneg_right (show C₅ ≤ C by linarith only [h_step_hyp_31332, h_le_hyp_10950, h_le_hyp_10510, h_le_hyp_6276]) (add_nonneg h_le_hyp_2888 h_ne_zero_hyp_598)
    have h2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ C by linarith only [h_step_hyp_31332, h_le_hyp_10950, h_le_hyp_10510, h_le_hyp_6276]) h_le_hyp_4274
    linarith only [h1, h2]
  · have h1 : h_step_hyp_51048 + 20 + (Θ ^ (C₅ + 1)) ^ C₆ ≤ h_step_hyp_51048 + Θ ^ C := by linarith only [h_le_hyp_8666]
    have h2 : C₆ * (N' : ℝ) ≤ C * N' := mul_le_mul_of_nonneg_right        (by linarith only [h_step_hyp_31332, h_le_hyp_10950, h_le_hyp_6276, h_le_hyp_10510]) val_fld_4070
    exact mul_le_mul h2 h1 (by linarith only [h_le_hyp_6862, Real.rpow_nonneg   (Real.rpow_nonneg h_le_hyp_6660.le (C₅ + 1)) C₆])
      (mul_nonneg (by linarith only [h_step_hyp_31332, h_le_hyp_10950, h_le_hyp_10510, h_le_hyp_6276]) val_fld_4070)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [h_step_hyp_31332, h_le_hyp_10950, h_le_hyp_6276, h_le_hyp_10510]) val_fld_4070) h_ne_zero_hyp_598

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800
