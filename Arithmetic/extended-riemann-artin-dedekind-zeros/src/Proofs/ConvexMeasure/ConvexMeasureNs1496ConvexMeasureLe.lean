module

public import Proofs.ConvexMeasure.FilterExpEq
public import Proofs.ConvexMeasure.FilterZmodZmodLe
public import Proofs.ConvexMeasure.FilterConvexMeasure206
public import Proofs.ConvexMeasure.FilterMono
public import Proofs.ConvexMeasure.ConvexMeasureNs336LogCardLe
public import Proofs.ConvexMeasure.ConvexMeasureNs336ArtinGaloisLe
public import Proofs.ConvexMeasure.ConvexMeasureNs336DigitsConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
import Proofs.ConvexMeasure.MatrixLinearNs370FieldCorePart2
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1496

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Filter.ConvexMeasureNs336

theorem convex_measure_le_lem_2742 {sc : CoreArithmeticNs3364} (hT : (100 : ℝ) ^ 100 ≤ sc.T) : 8 * ConvexMeasureNs1482.tendstoDef sc 3 ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h3 : ConvexMeasureNs1482.tendstoDef sc 3 = ConvexMeasureNs1482.tendstoDef sc 4 ^ 3 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [← Real.rpow_mul_natCast val_fld_2864.le]
    norm_num
  have h4 : ConvexMeasureNs1482.tendstoDef sc 4 ≤ 1 / 3 := by
    have h1 : ((100 : ℝ) ^ 100) ^ ((1 : ℝ) / 81) ≤ sc.T ^ ((1 : ℝ) / 81) :=
      Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h2 : (3 : ℝ) ≤ ((100 : ℝ) ^ 100) ^ ((1 : ℝ) / 81) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      calc (3 : ℝ) ≤ 100 := by norm_num
        _ = (100 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have e : -((1 / 3 : ℝ) ^ 4) = -((1 : ℝ) / 81) := by norm_num
    unfold ConvexMeasureNs1482.tendstoDef
    rw [e, Real.rpow_neg val_fld_2864.le]
    calc (sc.T ^ ((1 : ℝ) / 81))⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (h2.trans h1)
      _ = 1 / 3 := by norm_num
  have h0 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 4 := convex_measure_le_lem_1566 sc 4
  rw [h3]
  nlinarith [mul_nonneg h0 h0]

theorem norm_le_of_poly_log_height_lem (s : CoreArithmeticNs3364) (ht : ConvexMeasureNs1482.IsTendstoEqPred20 s) : s.τ ≤ s.T⁻¹ ^ 80 := by
  have h_le_hyp_3612 : 0 < s.T := by linarith [s.artin_galois_le_lem_1846]
  have h_le_hyp_12494 : 1 ≤ s.T := by linarith [s.artin_galois_le_lem_1846]
  have h_le_hyp_11598 : s.T ^ (-20 : ℝ) = (s.T ^ 20)⁻¹ := by rw [Real.rpow_neg h_le_hyp_3612.le]; norm_cast
  have he : s.e ≤ (s.T ^ 20)⁻¹ := h_le_hyp_11598 ▸ ht.2.2
  have hq : s.e / s.T ≤ s.T⁻¹ ^ 21 := by
    calc s.e / s.T = s.e * s.T⁻¹ := div_eq_mul_inv _ _
      _ ≤ (s.T ^ 20)⁻¹ * s.T⁻¹ := mul_le_mul_of_nonneg_right he (inv_nonneg.2 h_le_hyp_3612.le)
      _ = s.T⁻¹ ^ 21 := by rw [← inv_pow]; ring
  have h_eq_hyp_1090 : 0 ≤ s.T⁻¹ := inv_nonneg.2 h_le_hyp_3612.le
  have h_step_hyp_1202 : s.T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_le_hyp_12494
  calc s.τ ≤ (s.e / s.T) ^ 4 := s.prop_fld_2020
    _ ≤ (s.T⁻¹ ^ 21) ^ 4 := pow_le_pow_left₀ (div_nonneg s.polynomial_rings_lt_lem_40.le h_le_hyp_3612.le) hq 4
    _ = s.T⁻¹ ^ 84 := by rw [← pow_mul]
    _ ≤ s.T⁻¹ ^ 80 := pow_le_pow_of_le_one h_eq_hyp_1090 h_step_hyp_1202 (by norm_num)

theorem log_le_lem_52 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : CoreArithmeticNs3364, ConvexMeasureNs1330 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], ConvexMeasureNs1216 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.ConvexMeasureNs1206 sc' (Q' i) (Cone.IsPrimeZmodLtPred4 sc'.n ((IsExpEqPred g i₀ kl val_fld_1420).indicator fun _ => (1 : ℝ≥0))),
    ∀ B : towerBound → MatrixLinearNs796 (κ := κ) Q', MatrixLinearNs1134 B →
      sc.ω.ConvexMeasureNs2124 (1 / 4) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (Z : towerBound → Fin κ → Fin (m + 1) → ZMod ((P : ℕ) ^ sc.n)),
        CombinatoricsGraphNs150 sc.τ (fun α o => Z o α.1 α.2) (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.primeDef_126 P ((convexMeasureDef_418 (κ := κ) ϖ R' K).Y B))
          ((w.core P).convexMeasureDef_4 (ϖ⁻¹ • PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_prop_lem_2 (w.core P).W' (5 * ϖ * m)
            (IsZmodZmodLePred4 (w.sys P h7) (5 * ϖ) (IsExpEqPred g i₀ kl val_fld_1420) Z))) ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by
  obtain ⟨CoreArithmeticNs812, ch, h_coeff_eq_hyp_48⟩ := ArtinDedekindLSeries.Filter.log_le_lem_136
  obtain ⟨ArtinGaloisNs842, cr, hrc⟩ := log_le_lem_68 hH
  obtain ⟨cs, h_step_hyp_14074⟩ := measurable_zmod_le_of_log_prime_lem
  refine ⟨ArtinGaloisNs842, ch + cr + cs + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS R' hR1 h_le_hyp_668 sc' h_exp_le_hyp_114 hω hT hG hn Q' _ h_eq_hyp_7536 diff_on_diff_exists_lem_8 K B hB
  subst hn
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_4846 : ∀ c', c' ≤ ch + cr + cs + 100 → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ h_le_hyp_10286 h).trans hS.prop_fld_538
  have h_mem_hyp_3552 : sc.T ^ (ch + cr + cs + 100) ≤ g.β := hE.exp_eventually_lem_18.2.2.2.1
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := hE.convex_measure_le_lem_1900
  have h_le_hyp_6188 : ((sc'.n : ℕ) : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.prop_fld_800).trans hS.r_le
  have hmn : sc'.n ≤ sc.n := hS.prop_fld_800.trans hS.r_le_n
  have h_lt_hyp_1032 := g.val_fld_6058
  have polynomial_rings_eq_lem_496 := g.val_fld_5168
  have h_exp_le_hyp_80 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have h_exp_le_hyp_136 : Real.exp (i₀ * g.η) ≤ sc.T := by
    have hK : (i₀ : ℝ) * g.η ≤ g.K * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_add_right i₀ val_fld_1420).trans hS.prop_fld_540) h_lt_hyp_1032.le
    exact (Real.exp_le_exp.mpr hK).trans hE.exp_eventually_lem_18.2.2.1
  have h_le_hyp_1090 : sc.T ≤ ϖ := by
    rw [hS.val_fld_4342]
    have h2 : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ val_fld_5822 (by omega)).trans h_mem_hyp_3552
    have h3 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right polynomial_rings_eq_lem_496.le h_exp_le_hyp_80
    nlinarith
  have h_le_hyp_4038 : (ϖ : ℝ) ≤ g.β * sc.T := by
    rw [hS.val_fld_4342]
    have := mul_le_mul_of_nonneg_left h_exp_le_hyp_136 polynomial_rings_eq_lem_496.le
    nlinarith
  have h_ne_zero_hyp_1776 : (0 : ℝ) < ϖ := by linarith
  have h_ne_zero_hyp_380 : ϖ ≠ 0 := fun h => by rw [h] at h_ne_zero_hyp_1776; simp at h_ne_zero_hyp_1776
  have h_eq_hyp_8180 := h_coeff_eq_hyp_48 w sc' g (h_exp_le_hyp_114.mono (by omega)) Θ h_le_hyp_4388 (by rw [hT]; exact h_le_hyp_4846 ch (by omega)) κ sc'.n
    hS.prop_fld_1336 h_le_hyp_6188 hS.val_fld_5624 ϖ R' (by rw [hT]; exact h_le_hyp_1090) (by rw [hT]; exact h_le_hyp_4038) (by rw [hG]; exact hR1)
    (by rw [hG]; exact h_le_hyp_668) Q' (by rw [hT]; exact h_eq_hyp_7536.mono (pow_le_pow_right₀ h_le_hyp_5008 (by omega)))
    (by rw [hT]; exact diff_on_diff_exists_lem_8) _ K B hB
  have h_le_hyp_2100 := hrc w sc g (hE.mono (by omega)) ε Θ r κ sc'.n N ϖ i₀ kl val_fld_1420 (hS.mono le_rfl (by omega))
    R' hR1 h_le_hyp_668 sc' (h_exp_le_hyp_114.mono (by omega)) hω hT hG rfl Q' (h_eq_hyp_7536.mono (pow_le_pow_right₀ h_le_hyp_5008 (by omega))) diff_on_diff_exists_lem_8 K B hB
  rw [hω] at h_eq_hyp_8180
  have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc' 3 = ConvexMeasureNs1482.tendstoDef sc 3 := by unfold ConvexMeasureNs1482.tendstoDef; rw [hT]
  have h_dvd_hyp_98 := convex_measure_le_lem_2742 (le_trans (pow_le_pow_left₀ (by norm_num) h_le_hyp_4388 100) (h_le_hyp_4846 100 (by omega)))
  have hτ : sc.τ ≤ sc.T⁻¹ ^ 80 := norm_le_of_poly_log_height_lem sc hE.polynomial_rings_exists_lem_300
  have hτ' : sc'.τ ≤ sc.T⁻¹ ^ 80 := by rw [← hT]; exact norm_le_of_poly_log_height_lem sc' h_exp_le_hyp_114.polynomial_rings_exists_lem_300
  have hmeas : MeasurableSet (IsExpEqPred g i₀ kl val_fld_1420) := by unfold IsExpEqPred; exact measurableSet_Ioc
  have h_step_hyp_18092 : sc'.τ ≤ 1 := hτ'.trans (pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ val_fld_5822))
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω h_eq_hyp_8180 h_le_hyp_2100) (by norm_num) ?_
  rintro P hP ⟨hPs, h_prod_le_hyp_18⟩ h7 Z IsConvexMeasureExistsPred82
  obtain ⟨-, h_step_hyp_49020⟩ := sc.computable_exists_lem_38 P hP
  have h_step_hyp_32994 : ((P : ℕ) : ℝ) ≤ sc'.Y := by
    have hw := sc'.computable_exists_lem_38
    rw [hω] at hw
    exact (hw P hP).2
  have h_lt_hyp_742 : ∀ α : MatrixLinearNs1586 κ sc'.n, (0 : ℝ) < Q' α.2 := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hQP : ∀ α : MatrixLinearNs1586 κ sc'.n, ((P : ℕ) : ℝ) ^ sc'.n ≤ sc'.τ / 10 * Q' α.2 := by
    intro α
    have hh := (K α.2).hat
    have : ((P : ℕ) : ℝ) ^ sc'.n ≤ sc'.Y ^ sc'.n := pow_le_pow_left₀ (by positivity) h_step_hyp_32994 _
    linarith
  obtain ⟨E, h_step_hyp_57612, h_le_hyp_11748⟩ := zmod_ne_of_prime_lem_2 (q := fun α : MatrixLinearNs1586 κ sc'.n => Q' α.2)
    (X := fun α o => B o α) hB (m := (P : ℕ) ^ sc'.n) (fun α => by
      have h1 := hQP α
      have h2 : ((P : ℕ) : ℝ) ^ sc'.n ≤ Q' α.2 := by nlinarith [h_lt_hyp_742 α, sc'.core_arithmetic_lt_lem_244]
      exact_mod_cast h2)
  have h_ideal_hyp_78 : CombinatoricsGraphNs150 sc'.τ E (fun α o => ((B o α).val : ℤ)) := by
    refine ⟨h_step_hyp_57612, fun α => (h_le_hyp_11748 α).trans ?_⟩
    rw [div_le_iff₀ (h_lt_hyp_742 α)]
    push_cast
    have h1 := hQP α
    have h2 := mul_nonneg sc'.core_arithmetic_lt_lem_244.le (h_lt_hyp_742 α).le
    linarith
  have h_step_hyp_32250 : MatrixLinearNs1134 (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_ideal_hyp_78.1 (Equiv.curry (Fin κ) (Fin (sc'.n + 1)) (ZMod ((P : ℕ) ^ sc'.n)))
  have h_step_hyp_21332 : MatrixLinearNs1134 Z :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 IsConvexMeasureExistsPred82.1 (Equiv.curry (Fin κ) (Fin (sc'.n + 1)) (ZMod ((P : ℕ) ^ sc.n)))
  have h_log_hyp_228 : ((sc'.n : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P : ℕ))
    have h_ne_zero_hyp_608 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
    have h_eq_hyp_1020 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) h_step_hyp_49020
    have hmn' : ((sc'.n : ℕ) : ℝ) ≤ (sc.n : ℝ) := by exact_mod_cast hmn
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := by positivity
    calc ((sc'.n : ℕ) : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log ((P : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hmn' h_ne_zero_hyp_608
      _ ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_eq_hyp_1020 core_arithmetic_le_lem_1142
      _ ≤ _ := hE.polynomial_rings_exists_lem_300.2.1
  set h_sum_eq_hyp_4 := IsZmodZmodLePred4 (w.sys P h7) (5 * ϖ) (IsExpEqPred g i₀ kl val_fld_1420)
    (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) with hXE
  set h_step_hyp_47392 := IsZmodZmodLePred4 (w.sys P h7) (5 * ϖ) (IsExpEqPred g i₀ kl val_fld_1420) Z with hXZ
  have h_step_hyp_27402 : h_step_hyp_47392 = IsZmodZmodLePred4 (w.sys P h7) (5 * ϖ) (IsExpEqPred g i₀ kl val_fld_1420)
      (fun ω k i => zmodZmodDef (P : ℕ) sc'.n (Z ω k i)) :=
    convex_measure_eq_of_measurable_zmod_lem (w.sys P h7) hmn (5 * ϖ) hmeas h_step_hyp_21332
  have h_step_hyp_5646 : CombinatoricsGraphNs150 sc.τ (fun α ω => zmodZmodDef (P : ℕ) sc'.n (Z ω α.1 α.2)) (fun α o => ((B o α).val : ℤ)) :=
    convex_measure_eq_of_prime_zmod_lem_42 hmn IsConvexMeasureExistsPred82
  have h_eq_hyp_5742 := h_step_hyp_14074 w sc Θ h_le_hyp_4388 (h_le_hyp_4846 cs (by omega)) hE.polynomial_rings_exists_lem_300 κ sc'.n hS.prop_fld_1336 h_le_hyp_6188 hS.val_fld_5624 P h7 h_log_hyp_228 ϖ
    (by exact_mod_cast h_ne_zero_hyp_1776) _ hmeas sc.τ sc'.τ hτ hτ' _ _ _ h_step_hyp_5646 h_ideal_hyp_78
  have h_step_hyp_35948 : ConvexMeasureConeNs2 (fun o (k : Fin κ) (i : Fin (sc'.n + 1)) => E (k, i) o) h_sum_eq_hyp_4 :=
    convex_measure_prop_of_measurable_zmod_lem_18 (w.sys P h7) (5 * ϖ) hmeas h_step_hyp_32250 le_rfl
  have h_step_hyp_2950 : ConvexMeasureConeNs2 Z h_step_hyp_47392 := convex_measure_prop_of_measurable_zmod_lem_18 (w.sys P h7) (5 * ϖ) hmeas h_step_hyp_21332 hmn
  have h_step_hyp_21484 : ConvexMeasureNs956 (ϖ⁻¹ • h_sum_eq_hyp_4) := ((closed_abs_eq_lem_2 _).1.smul _ _ h_step_hyp_35948).convex_measure_eq_lem_7594 h_step_hyp_32250.1
  have h_step_hyp_53532 : ConvexMeasureNs956 (ϖ⁻¹ • h_step_hyp_47392) := ((closed_abs_eq_lem_2 _).1.smul _ _ h_step_hyp_2950).convex_measure_eq_lem_7594 h_step_hyp_21332.1
  have nat_deg_eq_of_mvpoly_poly_lem_12 : ϖ⁻¹ • core_arithmetic_prop_lem_2 (w.core P).W' (5 * ϖ * (sc'.n : ℝ≥0)) h_step_hyp_47392 =
      core_arithmetic_prop_lem_2 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • h_step_hyp_47392) := by
    rw [← convex_measure_eq_lem_6658 h_step_hyp_21332 h_step_hyp_2950]
    congr 1
    rw [mul_comm 5 ϖ, mul_assoc, ← mul_assoc ϖ⁻¹, inv_mul_cancel₀ h_ne_zero_hyp_380, one_mul]
  have coreArithmeticDef_2274 := convex_measure_eq_of_measurable_zmod_lem_12 (w.sys P h7) ϖ hmeas h_step_hyp_32250
  have core_arithmetic_eq_lem_3242 : dist (w.A.primeDef_126 P ((convexMeasureDef_876 ϖ R' fun v => convexMeasureDef_134 (κ := κ) K v).Y B)) ((w.core P).convexMeasureDef_4 (ϖ⁻¹ • h_sum_eq_hyp_4)) ≤
      ConvexMeasureNs1482.tendstoDef sc 3 := by
    rw [← h_sum_hyp_8, hXE, ← coreArithmeticDef_2274]
    exact hPs h7 E h_ideal_hyp_78
  have hc1 := h_prod_le_hyp_18 (ϖ⁻¹ • h_sum_eq_hyp_4) h_step_hyp_21484
  have norm_le_lem_26 : dist ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_2 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • h_sum_eq_hyp_4)))
      ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_2 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • h_step_hyp_47392))) ≤ dist (ϖ⁻¹ • h_sum_eq_hyp_4) (ϖ⁻¹ • h_step_hyp_47392) := by
    rw [(w.core P).convex_measure_eq_lem_1636.dist_eq]
    exact convex_measure_le_lem_2350 h_step_hyp_21484 h_step_hyp_53532 _
  have hc3 : dist (ϖ⁻¹ • h_sum_eq_hyp_4) (ϖ⁻¹ • h_step_hyp_47392) ≤ ConvexMeasureNs1482.tendstoDef sc 4 / 2 := by
    rw [dist_comm, h_step_hyp_27402]
    exact h_eq_hyp_5742
  rw [nat_deg_eq_of_mvpoly_poly_lem_12]
  have h_eq_hyp_6180 := dist_triangle (w.A.primeDef_126 P ((convexMeasureDef_418 (κ := κ) ϖ R' K).Y B))
    ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_2 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • h_sum_eq_hyp_4)))
    ((w.core P).convexMeasureDef_4 (core_arithmetic_prop_lem_2 (w.core P).W' (5 * (sc'.n : ℝ≥0)) (ϖ⁻¹ • h_step_hyp_47392)))
  have h0 := convex_measure_le_lem_1566 sc 3
  linarith

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1496
