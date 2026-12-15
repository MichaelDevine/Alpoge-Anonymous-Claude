module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure650
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.CoreArithmetic.CoreArithmeticNs2200ConvexMeasureNs1330
public import Proofs.ConvexMeasure.ConvexMeasureNs242SumMemMvpoly
public import Proofs.ConvexMeasure.ConvexMeasureNs242ConvexMeasureNe
public import Proofs.CoreArithmetic.CoreArithmeticNs1948ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLog
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureLt
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

set_option maxHeartbeats 800000 in
theorem card_le_lem_892 (hS : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R'' : ℕ}
    (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    ConvexMeasureNs1330 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → ArtinGaloisStruct162 a ν Hn wi →
    (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' → (R'' : ℝ) ≤ sc.G ^ 7 →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (q α) ∧ zc + c * Real.log sc.T ≤ Real.log (e.matrix_linear_prop_lem_860 a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.matrix_linear_prop_lem_860 a q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.matrix_linear_prop_lem_860 a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ Fintype.card σ →
    ∀ (ζ : ∀ α, ZmodLogZmodStruct w sc (q α) (convexMeasureDef_770 h η (convexMeasureDef_650 A f) α))
      (ζ' : ∀ α, ZmodLogZmodStruct w sc (e.matrix_linear_prop_lem_860 a q α) (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) α)),
    (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) → (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ' α)) →
      MatrixLinearExpansionNs (e.injDef_16 hH.inj wi t R'' hH.convex_measure_eq_zero_lem_160 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988)
        (Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) + o₁ sc) := by
  obtain ⟨c₁, hA⟩ := ConvexMeasureNs242.card_le_lem_1198 hS
  obtain ⟨c₂, hN⟩ := ConvexMeasureNs242.card_le_lem_762 hS
  refine ⟨c₁ + 8 * c₂ + 1000, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_step_hyp_49496 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE h_tendsto_hyp_58 h_le_hyp_6188
    hSup h_step_hyp_29500 hR1 h_le_hyp_668 hfl h_ne_zero_hyp_434 hlo h_mem_hyp_3974 h_eq_hyp_6238 h_step_hyp_49896 h_le_hyp_11350 hUT hM1 ζ ζ' hζ hζ'
  have hT := hE.polynomial_rings_exists_lem_300
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have down : ∀ c' : ℕ, c' ≤ c₁ + 8 * c₂ + 1000 →
      ConvexMeasureNs1330 c' Θ sc h η (Fintype.card σ) ∧ sc.T ^ c' ≤ (t : ℝ) ∧
      (∀ α, zc + c' * Real.log sc.T ≤ Real.log (q α) ∧ zc + c' * Real.log sc.T ≤ Real.log (e.matrix_linear_prop_lem_860 a q α) ∧
        Real.log (q α) ≤ z ∧ Real.log (e.matrix_linear_prop_lem_860 a q α) ≤ z) ∧
      (∀ α, ((m : ℝ) + 1) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (q α) ∧
        ((m : ℝ) + 1) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (e.matrix_linear_prop_lem_860 a q α)) ∧
      (∀ α, 20 * Θ + c' * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) := by
    intro c' hc'
    have polynomial_rings_eq_lem_148 : (c' : ℝ) * Real.log sc.T ≤ ((c₁ + 8 * c₂ + 1000 : ℕ) : ℝ) * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc') h_log_height_hyp_12
    refine ⟨ConvexMeasureNs1330.mono hc' hE, (pow_le_pow_right₀ val_fld_5822 hc').trans h_tendsto_hyp_58, fun α => ?_, fun α => ?_, fun α => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hfl α
      exact ⟨by linarith, by linarith, h3, h4⟩
    · obtain ⟨h1, h2⟩ := h_eq_hyp_6238 α
      exact ⟨by linarith, by linarith⟩
    · linarith [h_le_hyp_11350 α]
  obtain ⟨val_fld_2826, h_le_hyp_14072, h_eq_hyp_1302, h_step_hyp_11344, h_step_hyp_33230⟩ := down c₁ (by omega)
  have h_log_hyp_526 := hA hH val_fld_2826 h_le_hyp_14072 h_le_hyp_6188 hSup h_step_hyp_29500 hR1 h_le_hyp_668 h_eq_hyp_1302 h_ne_zero_hyp_434 hlo h_mem_hyp_3974 h_step_hyp_11344 h_step_hyp_49896 h_step_hyp_33230 hUT ζ hζ
  obtain ⟨val_fld_1674, h_step_hyp_55402, h_eq_hyp_1898, h_step_hyp_39196, h_step_hyp_11898⟩ := down c₂ (by omega)
  have log_le_fld_16 := hN hH val_fld_1674 h_step_hyp_55402 h_le_hyp_6188 hSup h_step_hyp_29500 hR1 h_le_hyp_668 h_eq_hyp_1898 h_ne_zero_hyp_434 hlo h_mem_hyp_3974 h_step_hyp_39196 h_step_hyp_49896 h_step_hyp_11898 hUT hM1 ζ hζ
  have h_log_le_hyp_964 : (2 : ℝ) ≤ Real.log sc.T := by
    have he1 := Real.exp_one_lt_d9
    have matrix_linear_eq_lem_6442 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h_eq_hyp_1590 : Real.exp 2 ≤ sc.T := by
      have : Real.exp 2 ≤ 9 := by rw [matrix_linear_eq_lem_6442]; nlinarith [Real.exp_pos 1]
      exact this.trans (le_trans (by norm_num : (9 : ℝ) ≤ 10) ((le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0)).trans hT.1))
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 2) h_eq_hyp_1590
  have h_le_hyp_2356 : (2 : ℝ) ≤ Θ := h_log_le_hyp_964.trans hE.log_le_lem_1572
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_eq_hyp_7168 := hE.prop_fld_1010
  have h_le_hyp_10888 : (1 : ℝ) ≤ Hn := by
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, by have := hH.artin_galois_le_lem_1336; omega⟩
    exact le_trans (by exact_mod_cast h1) h2
  have h_log_le_hyp_776 : 0 ≤ Real.log Hn := Real.log_nonneg h_le_hyp_10888
  have h_lt_hyp_1032 : 0 < η := hE.val_fld_6058
  have h_le_hyp_6070 : η ≤ 1 := hE.prop_fld_1322.trans (Real.rpow_le_one_of_one_le_of_nonpos h_le_hyp_10286 (neg_nonpos.2 (Nat.cast_nonneg _)))
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_ne_zero_hyp_1776 : 0 ≤ ϖ := hH.prop_fld_518
  have prop_fld_1538 : (0 : ℝ) ≤ (Fintype.card σ : ℝ) := Nat.cast_nonneg _
  have h_le_hyp_7122 : ∀ α, (e.matrix_linear_prop_lem_860 a q α : ℝ) ≤ 2 * q α := fun α => by
    exact_mod_cast CoreArithmeticNs1948.convex_measure_le_lem_1592 e hH.artin_galois_le_lem_954 q α
  have h_mem_hyp_2086 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_step_hyp_44712 : ∀ α, (1 : ℝ) ≤ e.matrix_linear_prop_lem_860 a q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (e.matrix_linear_prop_lem_860 a q α))
  obtain ⟨Q, h_step_hyp_55996⟩ : ∃ Q : σ → ℕ, Q = fun α => ⌈max (Real.exp lo) ((e.matrix_linear_prop_lem_860 a q α : ℝ) * sc.T ^ 10)⌉₊ := ⟨_, rfl⟩
  have h_le_hyp_6090 : ∀ α, 1 ≤ max (Real.exp lo) ((e.matrix_linear_prop_lem_860 a q α : ℝ) * sc.T ^ 10) := fun α =>
    le_max_of_le_right (one_le_mul_of_one_le_of_one_le (h_step_hyp_44712 α) (one_le_pow₀ val_fld_5822))
  have h_le_hyp_8602 : ∀ α, max (Real.exp lo) ((e.matrix_linear_prop_lem_860 a q α : ℝ) * sc.T ^ 10) ≤ Q α := fun α => by
    rw [h_step_hyp_55996]; exact Nat.le_ceil _
  have h_nat_deg_lt_hyp_26 : ∀ α, (Q α : ℝ) < max (Real.exp lo) ((e.matrix_linear_prop_lem_860 a q α : ℝ) * sc.T ^ 10) + 1 := fun α => by
    rw [h_step_hyp_55996]; exact Nat.ceil_lt_add_one (by linarith [h_le_hyp_6090 α])
  have h_lt_hyp_742 : ∀ α, (0 : ℝ) < Q α := fun α => by linarith [h_le_hyp_6090 α, h_le_hyp_8602 α]
  haveI : ∀ α, NeZero (Q α) := fun α => ⟨fun h0 => by have := h_lt_hyp_742 α; rw [h0, Nat.cast_zero] at this; linarith⟩
  have hQ : ∀ α, (e.matrix_linear_prop_lem_860 a q α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => (le_max_right _ _).trans (h_le_hyp_8602 α)
  have h_step_hyp_20778 : ∀ α, lo ≤ Real.log (Q α) := fun α => by
    calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (Q α) := Real.log_le_log (Real.exp_pos lo) ((le_max_left _ _).trans (h_le_hyp_8602 α))
  have h_le_hyp_1918 : ∀ α, Real.log (Q α) ≤ U - Real.log Hn - 20 * Real.log sc.T := fun α => by
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have h_lt_hyp_74 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have mvpoly_poly_eq_lem_1986 : 2 * Real.exp lo ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      calc 2 * Real.exp lo = Real.exp (Real.log 2 + lo) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    have polynomial_rings_eq_lem_4406 : 2 * ((e.matrix_linear_prop_lem_860 a q α : ℝ) * sc.T ^ 10) ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      calc 2 * ((e.matrix_linear_prop_lem_860 a q α : ℝ) * sc.T ^ 10) ≤ 4 * (q α : ℝ) * sc.T ^ 10 := by
            nlinarith [h_le_hyp_7122 α, pow_pos val_fld_2864 10]
        _ = Real.exp (Real.log 4 + Real.log (q α) + Real.log (sc.T ^ 10)) := by
            rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (h_mem_hyp_2086 α),
              Real.exp_log (pow_pos val_fld_2864 10)]
        _ ≤ _ := by
            apply Real.exp_le_exp.2
            rw [Real.log_pow]
            push_cast
            linarith [h_mem_hyp_3974 α]
    have polynomial_rings_exists_lem_690 : 2 * max (Real.exp lo) ((e.matrix_linear_prop_lem_860 a q α : ℝ) * sc.T ^ 10) ≤
        Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]; exact max_le mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    have polynomial_rings_eq_lem_3516 : (Q α : ℝ) ≤ Real.exp (U - Real.log Hn - 20 * Real.log sc.T) := by
      linarith [h_nat_deg_lt_hyp_26 α, h_le_hyp_6090 α]
    calc Real.log (Q α) ≤ Real.log (Real.exp (U - Real.log Hn - 20 * Real.log sc.T)) :=
          Real.log_le_log (h_lt_hyp_742 α) polynomial_rings_eq_lem_3516
      _ = _ := Real.log_exp _
  have h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    linarith [h_le_hyp_1918 α]
  have MatrixLinearNs904 : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) α) := fun α =>
    Classical.choice ((hSup (convexMeasureDef_336 e h η lam A f α) (convex_measure_prop_lem_1672 hH α)).1 (Q α) (h_step_hyp_20778 α)
      (by linarith [h_le_hyp_1918 α]))
  have h_step_hyp_37754 : ∀ α, sumIntegralDef sc.n (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) α)
      (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) α) ≤ Θ := fun α => by
    have h_le_hyp_11368 : 1 ≤ sc.Y := by linarith [sc.combinatorics_graph_le_lem_1878]
    have hs : ∀ j μ, (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) α) j μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun j μ hj =>
      ⟨((MatrixLinearNs904 α).supp j μ hj).1, lt_of_lt_of_le ((MatrixLinearNs904 α).supp j μ hj).2 sc.combinatorics_graph_le_lem_1604⟩
    exact (log_le_of_measurable_lem_4 (MatrixLinearNs904 α).convex_measure_eq_lem_2594.1 (MatrixLinearNs904 α).le_one h_le_hyp_11368 hs).trans hE.log_le_fld_74
  have hgp : ∀ α, sumIntegralDef sc.n (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) α)
      (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) α) ≤ Θ ^ 2 := fun α => (h_step_hyp_37754 α).trans (by nlinarith)
  have h_le_hyp_14222 : (∑ α, sumIntegralDef sc.n (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) α)
      (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) α)) ≤ Θ ^ 2 * (Fintype.card σ : ℝ) := by
    calc _ ≤ ∑ _α : σ, Θ ^ 2 := Finset.sum_le_sum fun α _ => hgp α
      _ = Θ ^ 2 * (Fintype.card σ : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hsG : Real.sqrt (∑ α, sumIntegralDef sc.n (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) α)
      (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) α)) ≤ Θ * Real.sqrt (Fintype.card σ : ℝ) := by
    calc _ ≤ Real.sqrt (Θ ^ 2 * (Fintype.card σ : ℝ)) := Real.sqrt_le_sqrt h_le_hyp_14222
      _ = Θ * Real.sqrt (Fintype.card σ : ℝ) := by
        rw [Real.sqrt_mul (sq_nonneg Θ), Real.sqrt_sq (by linarith)]
  have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, n ≠ 0 → n ≤ c₁ + 8 * c₂ + 1000 → Θ ≤ sc.T ^ ((n : ℝ)⁻¹) := fun n hn hnc =>
    CoreArithmeticNs1948.core_arithmetic_le_lem_6124 h_le_hyp_10286 hn hnc h_eq_hyp_7168
  have prop_fld_1586 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := deriv_coeff_nat_deg_le_lem_6 1000 (by norm_num) (by omega); rw [one_div]; exact_mod_cast this
  have h_le_hyp_6736 : Θ ≤ sc.T ^ (1 / 8 : ℝ) := by
    have := deriv_coeff_nat_deg_le_lem_6 8 (by norm_num) (by omega); rw [one_div]; exact_mod_cast this
  have hP1 : (1 : ℝ) ≤ Θ ^ c₂ := one_le_pow₀ h_le_hyp_10286
  have h_le_hyp_5168 : Θ ^ c₂ ≤ sc.T ^ (1 / 8 : ℝ) := by
    have h_dvd_hyp_98 : (Θ ^ c₂) ^ 8 ≤ sc.T := by
      rw [← pow_mul]; exact (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans h_eq_hyp_7168
    have := CoreArithmeticNs1948.core_arithmetic_le_lem_6124 (c := 8) (n := 8) hP1 (by norm_num) le_rfl h_dvd_hyp_98
    rw [one_div]; exact_mod_cast this
  have h_norm_lt_hyp_22 : (6 : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by
    have core_arithmetic_eq_lem_23628 : (6 : ℝ) ^ 16 ≤ sc.T :=
      ((pow_le_pow_left₀ (by norm_num) (by norm_num : (6 : ℝ) ≤ 10) 16).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 16 ≤ 5000))).trans hT.1
    have := CoreArithmeticNs1948.core_arithmetic_le_lem_6124 (c := 16) (n := 16) (by norm_num : (1 : ℝ) ≤ 6) (by norm_num) le_rfl core_arithmetic_eq_lem_23628
    rw [one_div]; exact_mod_cast this
  have h_step_hyp_40234 : Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by
    have h_le_hyp_6180 : (Fintype.card σ : ℝ) ≤ (sc.T ^ (1 / 16 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
      exact hE.prop_fld_500.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
    calc Real.sqrt (Fintype.card σ : ℝ) ≤ Real.sqrt ((sc.T ^ (1 / 16 : ℝ)) ^ 2) := Real.sqrt_le_sqrt h_le_hyp_6180
      _ = sc.T ^ (1 / 16 : ℝ) := Real.sqrt_sq (by positivity)
  have val_fld_1524 : sc.T ^ (1 / 8 : ℝ) * sc.T ^ (1 / 16 : ℝ) * sc.T ^ (1 / 16 : ℝ) = sc.T ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add val_fld_2864, ← Real.rpow_add val_fld_2864]; norm_num
  have val_fld_6406 : sc.T ^ (1 / 4 : ℝ) * sc.T ^ (1 / 4 : ℝ) = sc.T ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add val_fld_2864]; norm_num
  have h_le_hyp_12068 : (2 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have : sc.T ^ (1 / 16 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    linarith
  have h_le_hyp_1724 : 0 < o₁ sc := Real.rpow_pos_of_pos val_fld_2864 _
  have h_le_hyp_1830 : o₁ sc ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have hce : ConvexMeasureNs1482.convexMeasureDef_656 sc ≤ o₁ sc := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_ne_zero_hyp_552 : 0 ≤ ConvexMeasureNs1482.convexMeasureDef_656 sc := (Real.rpow_pos_of_pos val_fld_2864 _).le
  have h_step_hyp_29554 : (Fintype.card σ : ℝ) / sc.T ≤ o₁ sc ^ 2 := by
    have h1 : (Fintype.card σ : ℝ) / sc.T ≤ sc.T ^ (1 / 1000 - 1 : ℝ) := by
      rw [Real.rpow_sub val_fld_2864, Real.rpow_one]
      exact div_le_div_of_nonneg_right hE.prop_fld_500 val_fld_2864.le
    have h2 : o₁ sc ^ 2 = sc.T ^ (-((1 / 3 : ℝ) ^ 5) * 2) := by
      unfold o₁ ConvexMeasureNs1482.tendstoDef; rw [Real.rpow_mul val_fld_2864.le, Real.rpow_two]
    rw [h2]; exact h1.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
  have h_step_hyp_20166 : ϖ ≤ 4 := by
    have h_lt_hyp_1466 : 0 < J := by linarith [hH.combinatorics_graph_le_lem_480]
    have hl : Real.log J ≤ J := (Real.log_le_sub_one_of_pos h_lt_hyp_1466).trans (by linarith)
    have h_step_hyp_48100 : ϖ ^ 2 ≤ 10 := by
      rw [hH.val_fld_5384, div_le_iff₀ h_lt_hyp_1466]; nlinarith
    nlinarith only [h_step_hyp_48100, hH.prop_fld_518]
  set s := Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) with hs
  have hs0 : 0 ≤ s := add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h_lt_hyp_1032.le _)) (Real.sqrt_nonneg _)
  have h_le_hyp_1842 : s ≤ 4 := by
    have a1 : Real.sqrt ϖ ≤ 2 := (Real.sqrt_le_sqrt h_step_hyp_20166).trans_eq
      (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num))
    have a2 : η ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one h_lt_hyp_1032.le h_le_hyp_6070 (by norm_num)
    have a3 : Real.sqrt (o₁ sc) ≤ 1 := (Real.sqrt_le_sqrt h_le_hyp_1830).trans_eq Real.sqrt_one
    linarith
  have h_sqrt_le_hyp_70 : ϖ ≤ s ^ 2 := by
    have : ϖ = Real.sqrt ϖ ^ 2 := (Real.sq_sqrt hH.prop_fld_518).symm
    have h0 : Real.sqrt ϖ ≤ s := by
      have := Real.rpow_nonneg h_lt_hyp_1032.le (1 / 4 : ℝ); have := Real.sqrt_nonneg (o₁ sc); linarith
    nlinarith only [this, h0, Real.sqrt_nonneg ϖ]
  have h_step_hyp_56530 : Real.sqrt η ≤ s ^ 2 := by
    have h4 : Real.sqrt η = (η ^ (1 / 4 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1032.le, Real.sqrt_eq_rpow]; norm_num
    have h0 : η ^ (1 / 4 : ℝ) ≤ s := by
      have := Real.sqrt_nonneg ϖ; have := Real.sqrt_nonneg (o₁ sc); linarith
    rw [h4]; nlinarith only [h0, Real.rpow_nonneg h_lt_hyp_1032.le (1 / 4 : ℝ)]
  have primeSpectrumIdealDef_6 : o₁ sc ≤ s ^ 2 := by
    have : o₁ sc = Real.sqrt (o₁ sc) ^ 2 := (Real.sq_sqrt h_le_hyp_1724.le).symm
    have h0 : Real.sqrt (o₁ sc) ≤ s := by
      have := Real.sqrt_nonneg ϖ; have := Real.rpow_nonneg h_lt_hyp_1032.le (1 / 4 : ℝ); linarith
    nlinarith only [this, h0, Real.sqrt_nonneg (o₁ sc)]
  set e₀ := Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ) with h_step_hyp_49440
  have h_step_hyp_61424 : 0 ≤ ϖ + Real.sqrt η + o₁ sc := add_nonneg (add_nonneg h_ne_zero_hyp_1776 (Real.sqrt_nonneg _)) h_le_hyp_1724.le
  have h_le_hyp_13278 : 0 ≤ e₀ := mul_nonneg (mul_nonneg (by linarith) h_step_hyp_61424) (Real.sqrt_nonneg _)
  have h_le_hyp_13084 : e₀ ≤ 3 * Θ ^ c₂ * s ^ 2 * Real.sqrt (Fintype.card σ : ℝ) := by
    rw [h_step_hyp_49440]
    have : ϖ + Real.sqrt η + o₁ sc ≤ 3 * s ^ 2 := by linarith
    calc Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)
        ≤ Θ ^ c₂ * (3 * s ^ 2) * Real.sqrt (Fintype.card σ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by linarith)) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have h_le_hyp_6262 : e₀ ≤ sc.T ^ (1 / 4 : ℝ) := by
    have : ϖ + Real.sqrt η + o₁ sc ≤ 6 := by
      have : Real.sqrt η ≤ 1 := (Real.sqrt_le_sqrt h_le_hyp_6070).trans_eq Real.sqrt_one
      linarith
    rw [h_step_hyp_49440, ← val_fld_1524]
    calc Θ ^ c₂ * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ)
        ≤ sc.T ^ (1 / 8 : ℝ) * 6 * sc.T ^ (1 / 16 : ℝ) :=
          mul_le_mul (mul_le_mul h_le_hyp_5168 this h_step_hyp_61424 (by positivity)) h_step_hyp_40234 (Real.sqrt_nonneg _) (by positivity)
      _ ≤ _ := by gcongr
  have hy : ∀ X : towerBound → ∀ α, ZMod (e.matrix_linear_prop_lem_860 a q α), MatrixLinearNs1134 X →
      norm_integral_eq_of_measurable_lem ((e.injDef_16 hH.inj wi t R'' hH.convex_measure_eq_zero_lem_160 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)).Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    have h1 := log_le_fld_16 X hX
    have h3 : Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
      rw [← val_fld_1524]
      have h_le_hyp_13248 : (1 : ℝ) ≤ sc.T ^ (1 / 16 : ℝ) := by linarith
      calc Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 8 : ℝ) * sc.T ^ (1 / 16 : ℝ) := by gcongr
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h_le_hyp_13248
    rw [← val_fld_6406]
    have h4 := mul_le_mul_of_nonneg_right h_le_hyp_12068 (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ))
    linarith [hsG]
  have h_step_hyp_47996 := ConvexMeasureNs1482.convex_measure_prop_of_card_sum_lem_6 (p := convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f)) hT hE.prop_fld_500 (CoreArithmeticNs1070 := Θ) h_le_hyp_10286 prop_fld_1586
    hgp (e.injDef_16 hH.inj wi t R'' hH.convex_measure_eq_zero_lem_160 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)) h_log_hyp_526 hy h_le_hyp_13278 h_le_hyp_6262 log_le_fld_16 hQ
    (fun α => ⟨h_step_hyp_20778 α, h_le_hyp_1918 α⟩) h_step_hyp_55370 MatrixLinearNs904 hζ'
  refine fun X hX => (h_step_hyp_47996 X hX).trans ?_
  have hδ : Θ * Real.sqrt η + 3 * o₁ sc + ConvexMeasureNs1482.convexMeasureDef_656 sc ≤ 5 * Θ * s ^ 2 := by
    have : Θ * Real.sqrt η ≤ Θ * s ^ 2 := mul_le_mul_of_nonneg_left h_step_hyp_56530 (by linarith)
    have : o₁ sc ≤ Θ * s ^ 2 := le_trans primeSpectrumIdealDef_6 (le_mul_of_one_le_left (sq_nonneg s) h_le_hyp_10286)
    linarith
  have hc : (Θ ^ c₂) ^ 2 * Θ ^ 10 ≤ Θ ^ (2 * (c₁ + 8 * c₂ + 1000)) := by
    rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ h_le_hyp_10286 (by omega)
  exact CoreArithmeticNs1948.abelian_heights_le_of_log_lem_6 h_le_hyp_2356 hP1 hs0 h_le_hyp_1842 prop_fld_1538 h_le_hyp_1724.le h_le_hyp_13278 h_le_hyp_13084 hsG hδ h_step_hyp_29554 hc

end ArtinDedekindLSeries.CoreArithmeticNs2200
