module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure650
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.CoreArithmetic.CoreArithmeticNs2200ConvexMeasureNs1330
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureNs1734CardNonempty2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1058CombinatoricsGraphEq
public import Proofs.MatrixLinear.MatrixLinearNs1286CardLe82
public import Proofs.CoreArithmetic.CoreArithmeticNs278CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs3004ConvexMeasureLe
public import Proofs.CoreArithmetic.CoreArithmeticNs440CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2560CoreArithmeticEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1918ConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinGaloisNs764ConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinGaloisNs720ConvexMeasureEq
public import Proofs.CombinatoricsGraph.CoreArithmeticNs962CombinatoricsGraphIff

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs242

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem convex_measure_ne_zero_of_exp_lem {σ : Type} {P : σ → AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hk₀ : 0 ≤ k₀) (hr : Real.exp (k₁ * η) ≤ 1.9) (hP : ∀ α, (P α).ConvexMeasureSitesNs2 m k₀ k₁) :
    ∀ α j μ, convexMeasureDef_770 h η P α j μ ≠ 0 → h ≤ μ ∧ μ ≤ 19 / 10 * h := by
  intro α j μ coeff_ne_zero_of_val_lem
  simp only [convexMeasureDef_770, AbelianHeightsNs136.convex_measure_eq_lem_2594] at coeff_ne_zero_of_val_lem
  split_ifs at coeff_ne_zero_of_val_lem with hμ
  · obtain ⟨hlo, hhi⟩ := (hP α).2.2.2 j _ coeff_ne_zero_of_val_lem
    have h_step_hyp_31348 : 0 < μ / h := div_pos hμ hh
    constructor
    · have h1 : 0 < ⌈Real.log (μ / h) / η⌉ := by omega
      have h2 : 0 < Real.log (μ / h) / η := Int.ceil_pos.1 h1
      have h3 : 0 < Real.log (μ / h) := by
        rw [← div_mul_cancel₀ (Real.log (μ / h)) hη.ne']; exact mul_pos h2 hη
      have h4 : 1 < μ / h := by
        by_contra hc
        push_neg at hc
        have := Real.log_nonpos h_step_hyp_31348.le hc
        linarith
      exact ((one_lt_div hh).1 h4).le
    · have h1 : ⌈Real.log (μ / h) / η⌉ ≤ k₁ := by omega
      have h2 : Real.log (μ / h) / η ≤ k₁ := Int.ceil_le.1 h1
      have h3 : Real.log (μ / h) ≤ k₁ * η := (div_le_iff₀ hη).1 h2
      have h4 : μ / h ≤ Real.exp (k₁ * η) := (Real.log_le_iff_le_exp h_step_hyp_31348).1 h3
      norm_num at hr
      have h5 : μ / h ≤ 19 / 10 := by linarith
      exact (div_le_iff₀ hh).1 h5
  · exact absurd rfl coeff_ne_zero_of_val_lem

theorem convex_measure_eq_lem_3208 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (Q : σ → ℕ) (α : σ) : e.matrix_linear_prop_lem_860 1 Q α = Q α := by
  unfold CombinatoricsGraphPairNs.matrix_linear_prop_lem_860
  split <;> simp

theorem convex_measure_eq_lem_3198 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (i : h_step_hyp_49496) :
    convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) (e (Sum.inr i)) = convexMeasureDef_770 h η (convexMeasureDef_650 A f) (e (Sum.inr i)) := by
  funext j μ
  simp [convexMeasureDef_770, convexMeasureDef_336, CombinatoricsGraphPairNs.IsAbsEqZeroPred8, AbelianHeightsNs136.convex_measure_eq_lem_2594]

theorem convex_measure_le_lem_676 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {x x' : w.A.M.F} {d : ℝ} (h : dist x x' ≤ d) : norm_integral_eq_of_measurable_lem x ≤ d + norm_integral_eq_of_measurable_lem x' := by
  rw [← ConvexMeasureNs1482.ArtinGaloisNs720.convex_measure_eq_lem_2770 x, ← ConvexMeasureNs1482.ArtinGaloisNs720.convex_measure_eq_lem_2770 x']
  linarith [dist_triangle x x' 0]

theorem convex_measure_le_lem_2124 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {t : ℝ} (ht : sc.T ≤ t) : 2 / t ≤ o₁ sc := by
  have val_fld_5822 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have val_fld_1524 : (4 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (4 : ℝ) ≤ 10).trans (le_self_pow₀ (by norm_num) (by norm_num))) val_fld_5822
  clear val_fld_5822
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) val_fld_1524
  have ho : o₁ sc = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := rfl
  have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := this
      _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) val_fld_1524 (by norm_num)
  have h3 : sc.T ^ (1 / 2 : ℝ) ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) :=
    Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) val_fld_1524) (by norm_num)
  have h4 : sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) * sc.T⁻¹ = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add val_fld_2864]; ring_nf
  have matrix_linear_exists_lem_1318 : 0 < t := lt_of_lt_of_le val_fld_2864 ht
  rw [ho, ← h4]
  calc 2 / t ≤ 2 / sc.T := div_le_div_of_nonneg_left (by norm_num) val_fld_2864 ht
    _ = 2 * sc.T⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) * sc.T⁻¹ :=
        mul_le_mul_of_nonneg_right (h2.trans h3) (inv_nonneg.2 val_fld_2864.le)

theorem convex_measure_le_lem_4014 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) : ConvexMeasureNs1482.tendstoDef sc 4 ≤ o₁ sc := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  unfold o₁ ConvexMeasureNs1482.tendstoDef
  exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)

theorem sqrt_le_lem_50 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {M : ℝ} (hM1 : 1 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Real.sqrt M * ConvexMeasureNs1482.tendstoDef sc 1 ≤ o₁ sc := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have hS : Real.sqrt M ≤ M :=
    calc Real.sqrt M ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = M := Real.sqrt_sq (by linarith)
  unfold o₁ ConvexMeasureNs1482.tendstoDef
  calc Real.sqrt M * sc.T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 1)) :=
        mul_le_mul_of_nonneg_right (hS.trans hM) (Real.rpow_nonneg val_fld_2864.le _)
    _ = sc.T ^ ((1 / 1000 : ℝ) + -((1 / 3 : ℝ) ^ 1)) := (Real.rpow_add val_fld_2864 _ _).symm
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)

theorem convex_measure_le_lem_3688 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {M t : ℝ} (prop_fld_1538 : 0 ≤ M) (hM : M ≤ sc.T)
    (ht : sc.T ^ 3 ≤ t) : 30 * M / t ≤ o₁ sc := by
  have h_le_hyp_4852 : (15 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (15 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have matrix_linear_exists_lem_1318 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1 : 30 * M / t ≤ 2 / sc.T := by
    rw [div_le_div_iff₀ matrix_linear_exists_lem_1318 val_fld_2864]
    have h2 : 30 * M * sc.T ≤ 30 * sc.T * sc.T := by nlinarith
    have h3 : 30 * sc.T * sc.T ≤ 2 * sc.T ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_4852 (sq_nonneg sc.T)]
    linarith
  exact h1.trans (convex_measure_le_lem_2124 hT le_rfl)

theorem card_le_lem_762 (hS : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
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
    ∀ (ζ : ∀ α, ZmodLogZmodStruct w sc (q α) (convexMeasureDef_770 h η (convexMeasureDef_650 A f) α)), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
      ∀ X : towerBound → Box (e.matrix_linear_prop_lem_860 a q), MatrixLinearNs1134 X →
        norm_integral_eq_of_measurable_lem ((e.injDef_16 hH.inj wi t R'' hH.convex_measure_eq_zero_lem_160 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)).Y X) ≤
          Real.sqrt (∑ α, sumIntegralDef sc.n (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) α)
            (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) α)) +
          Θ ^ c * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ) := by
  obtain ⟨coreArithmeticDef_1054, hW⟩ := CoreArithmeticNs278.core_arithmetic_le_lem_592 hS
  obtain ⟨artinGaloisDef_92, hB⟩ := CoreArithmeticNs3004.core_arithmetic_le_lem_3722 hS
  obtain ⟨cF, hF⟩ := CombinatoricsGraphNs1058.log_ne_zero_of_inj_card_lem
  obtain ⟨mvpoly_poly_eq_lem_1628, h_prod_le_hyp_18⟩ := MatrixLinearNs1286.card_le_lem_82
  obtain ⟨cS, h_step_hyp_62178⟩ := ConvexMeasureNs1734.card_nonempty_lem_2 (coreArithmeticDef_1054 + artinGaloisDef_92 + 4)
  refine ⟨cS + 2 * (coreArithmeticDef_1054 + artinGaloisDef_92 + 4) + 2 * cF + mvpoly_poly_eq_lem_1628 + 4, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_step_hyp_49496 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE htT h_le_hyp_6188
    hSup hP hR1 h_le_hyp_668 _ _ _ _ h_le_hyp_872 h_step_hyp_3212 h_le_hyp_11350 hUT hσ1 ζ hζ X hX
  classical
  set C := cS + 2 * (coreArithmeticDef_1054 + artinGaloisDef_92 + 4) + 2 * cF + mvpoly_poly_eq_lem_1628 + 4 with hC
  letI : Fintype h_step_hyp_49496 := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  haveI : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have h_step_hyp_56632 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := hH.polynomial_rings_exists_lem_300
  have h_le_hyp_4852 : (15 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (15 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_step_hyp_56632.1
  have h_log_le_hyp_570 : 5000 * Real.log 10 ≤ Real.log sc.T := by
    have h5 := Real.log_le_log (by positivity) h_step_hyp_56632.1
    rw [Real.log_pow] at h5
    push_cast at h5
    exact h5
  have h_le_hyp_5694 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos h_le_hyp_5694
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg h_le_hyp_5694
  have val_fld_5594 : C ≠ 0 := by omega
  have polynomial_rings_eq_lem_148 : ∀ n : ℕ, n ≤ C → (n : ℝ) * Real.log sc.T ≤ (C : ℝ) * Real.log sc.T :=
    fun n hn => mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_log_height_hyp_12
  have h_step_hyp_19836 : ∀ n : ℕ, n ≤ C → sc.T ^ n ≤ (t : ℝ) := fun n hn => (pow_le_pow_right₀ h_le_hyp_5694 hn).trans htT
  have h_tendsto_hyp_58 : sc.T ≤ (t : ℝ) := (le_self_pow₀ h_le_hyp_5694 val_fld_5594).trans htT
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := h_le_hyp_5694.trans h_tendsto_hyp_58
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ h_le_hyp_5694) hE.polynomial_rings_le_lem_1844
  have h_le_hyp_4734 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 h_le_hyp_5694
  have h_le_hyp_5306 : h * sc.T ≤ sc.G := (le_self_pow₀ h_le_hyp_4734 val_fld_5594).trans hE.prop_fld_2206
  have h_step_hyp_47444 : sc.T ≤ sc.G := le_trans (le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740) h_le_hyp_5306
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := h_le_hyp_5694.trans h_step_hyp_47444
  have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ sc.G := by linarith
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ1
  have h_step_hyp_29554 : (Fintype.card σ : ℝ) ≤ sc.T := hE.prop_fld_500.trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le h_le_hyp_5694 (by norm_num : (1 / 1000 : ℝ) ≤ 1))
  have core_arithmetic_exists_lem_758 : 0 < k := by have := hH.artin_galois_le_lem_1336; omega
  have h_le_hyp_3378 : (1 : ℝ) ≤ Hn := by
    have h1 := hH.nodes ⟨0, core_arithmetic_exists_lem_758⟩
    have h2 : (1 : ℝ) ≤ (ν ⟨0, core_arithmetic_exists_lem_758⟩ : ℝ) := by exact_mod_cast h1.1
    linarith [h1.2]
  have h_le_hyp_5760 : (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hH.mvpoly_poly_le_lem_180.trans (Real.rpow_le_rpow_of_exponent_le h_le_hyp_5694 (by norm_num))
  obtain ⟨wi', h_step_hyp_39114⟩ : ∃ wi' : ℤ, wi' = ⌊Hn⌋ := ⟨_, rfl⟩
  have h_step_hyp_28500 : ∀ v, ν v ≤ wi' := fun v => by rw [h_step_hyp_39114]; exact Int.le_floor.2 (hH.nodes v).2
  have h_le_hyp_10268 : 1 ≤ wi' := le_trans (hH.nodes ⟨0, core_arithmetic_exists_lem_758⟩).1 (h_step_hyp_28500 _)
  have h_le_hyp_842 : (wi' : ℝ) ≤ Hn := by rw [h_step_hyp_39114]; exact Int.floor_le Hn
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = wi' + 1 := ⟨_, rfl⟩
  have h_exp_le_hyp_142 : (s : ℝ) ≤ Hn + 1 := by rw [hs]; push_cast; linarith
  have hs0 : (0 : ℝ) ≤ s := by
    have : (1 : ℝ) ≤ wi' := by exact_mod_cast h_le_hyp_10268
    rw [hs]; push_cast; linarith
  have h_step_hyp_62422 : IsInjNeZeroPred ν (s, 1) := ⟨by simp, fun v => by have := h_step_hyp_28500 v; show s - ν v * 1 ≠ 0; omega⟩
  have h_eq_hyp_1302 : (1 : ℝ) ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
    have : (1 : ℕ) ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow h_le_hyp_5694 (by norm_num))
    exact_mod_cast this
  have h_le_hyp_12262 : Hn ≤ Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  obtain ⟨g, Q, h_ne_zero_hyp_604, h_lt_hyp_672, -, h_step_hyp_6722, h_mem_hyp_2032, hCS, h_log_le_hyp_894, h_step_hyp_40324⟩ :=
    h_step_hyp_62178 (w := w) hH (hE.mono (by omega)) hSup
      (fun α => by have := (h_le_hyp_872 α).1; have := polynomial_rings_eq_lem_148 cS (by omega); linarith) h_step_hyp_3212
      (fun α => by have := h_le_hyp_11350 α; have := polynomial_rings_eq_lem_148 cS (by omega); linarith) hUT h_le_hyp_3378
  haveI := h_ne_zero_hyp_604
  have h_step_hyp_23598 : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (convexMeasureDef_770 h η (convexMeasureDef_650 A f) α) := fun α => Classical.choice (h_step_hyp_40324 α)
  have h_step_hyp_31962 : ∀ n : ℕ, 2 * n ≤ C → ((t : ℝ) * sc.G * sc.T) ^ n ≤ sc.ω.Λ := fun n hn => by
    have h1 : (t : ℝ) * sc.T ≤ sc.G := (mul_le_mul_of_nonneg_right hH.matrix_linear_le_lem_810 val_fld_2864.le).trans h_le_hyp_5306
    have h2 : (t : ℝ) * sc.G * sc.T ≤ sc.G ^ 2 :=
      calc (t : ℝ) * sc.G * sc.T = sc.G * ((t : ℝ) * sc.T) := by ring
        _ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left h1 h_ne_zero_hyp_1506
        _ = sc.G ^ 2 := by ring
    calc ((t : ℝ) * sc.G * sc.T) ^ n ≤ (sc.G ^ 2) ^ n :=
          pow_le_pow_left₀ (mul_nonneg (mul_nonneg (NNReal.coe_nonneg t) h_ne_zero_hyp_1506) val_fld_2864.le) h2 n
      _ = sc.G ^ (2 * n) := by rw [← pow_mul]
      _ ≤ sc.G ^ C := pow_le_pow_right₀ val_fld_2938 hn
      _ ≤ sc.ω.Λ := hE.prop_fld_1654
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun o => e.ex a wi (X o) := convex_measure_eq_lem_5558 (e.convex_measure_prop_lem_310 hH.convex_measure_eq_zero_lem_160 wi) X hX
  have c1 := CoreArithmeticNs440.core_arithmetic_prop_of_log_inj_lem_2 (w := w) hH.convex_measure_eq_zero_lem_160 hH.artin_galois_le_lem_954 hP.1 hP.2.1 h_le_hyp_3378 hH.combinatorics_graph_le_lem_480 hH.abelian_heights_eq_lem_3072 hH.val_fld_5384
    hH.prop_fld_518 hH.inj t R'' (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) X hX
  have h_step_hyp_31628 : IsInjNeZeroPred ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by ring⟩, fun v => ?_⟩
    have h1 := hP.2.2 v
    show (a : ℤ) * wi + 1 - ν v * a ≠ 0
    intro h0
    exact h1 (by linear_combination h0)
  have c2 := CoreArithmeticNs2560.core_arithmetic_eq_of_inj_lem_4 hH.inj h_step_hyp_31628 h_step_hyp_62422 t R''
    (fun v => e.IsLogNeZeroPred (ν v) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)) (fun o => e.ex a wi (X o)) IsConvexMeasureExistsPred82
  have h_step_hyp_47996 : ∀ v, MatrixLinearExpansionNs (e.IsLogNeZeroPred (ν v) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988))
      (PolynomialRingsNs34.matrixLinearDef_1364 e (fun α => (h_step_hyp_23598 α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v) q)
      (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) := fun v =>
    hW (coreArithmeticDef_1054 + artinGaloisDef_92 + 4) (by omega) w sc g h_step_hyp_6722 h_mem_hyp_2032 e _ m 0 k₁.toNat 5 q Q _ hCS h_step_hyp_23598 ζ hζ
      (by have := (hH.nodes v).1; omega) (hH.nodes v).2 h_le_hyp_12262 hH.combinatorics_graph_le_lem_480 hH.abelian_heights_eq_lem_3072 hH.val_fld_5384 hH.prop_fld_518
  have matrix_linear_eq_lem_12938 := ConvexMeasureNs242.convex_measure_le_lem_676 (PolynomialRingsNs52.MatrixLinearExpansionNs.polynomial_rings_mem_of_has_deriv_deriv_lem hH.inj h_step_hyp_62422 core_arithmetic_exists_lem_758 hH.convex_measure_le_lem_750 R'' h_step_hyp_47996 _ IsConvexMeasureExistsPred82)
  haveI : Nonempty (Box Q) := ⟨fun _ => 0⟩
  obtain ⟨B', hB'⟩ := SchemesCurvesNs564.ArtinGaloisNs764.convex_measure_eq_lem_214 (Θ := Box Q) (fun o => e.ex a wi (X o)) IsConvexMeasureExistsPred82
  have h_step_hyp_11636 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' fun o => e.ex a wi (X o)) := CoreArithmeticNs962.core_arithmetic_eq_lem_4472 hB'
  have combinatoricsGraphDef_634 := hB (coreArithmeticDef_1054 + artinGaloisDef_92 + 4) (by omega) w sc g h_step_hyp_6722 h_mem_hyp_2032 e _ m 0 k₁.toNat 5 q Q _ hCS h (19 / 10 * h)
    (convex_measure_ne_zero_of_exp_lem (by linarith) hH.val_fld_6058 hH.prop_fld_644 hH.ratio hH.ok) le_rfl (by linarith) h_step_hyp_23598 ν hH.inj hH.artin_galois_le_lem_1336 h_le_hyp_5760
    (fun v => by
      have h1 : (1 : ℝ) ≤ ν v := by exact_mod_cast (hH.nodes v).1
      have h2 := (hH.nodes v).2
      rw [abs_le]; constructor <;> linarith)
    t (h_step_hyp_19836 _ (by omega)) hH.matrix_linear_le_lem_810 (by rw [← hH.log_abs_sum_mem_lem_4]; linarith [hH.convex_measure_le_lem_2478]) (h_step_hyp_31962 _ (by omega)) R'' hR1 h_le_hyp_668
    s h_step_hyp_62422 (by rw [abs_le]; constructor <;> linarith) B' _ h_step_hyp_11636
  have h_step_hyp_22070 : e.MatrixLinearNs364 1 Q := ⟨le_rfl, fun _ => one_dvd _⟩
  haveI : ∀ α, NeZero (e.matrix_linear_prop_lem_860 1 Q α) := fun α => ⟨by rw [convex_measure_eq_lem_3208]; exact NeZero.ne _⟩
  haveI : Nonempty (Box (e.matrix_linear_prop_lem_860 1 Q)) := ⟨fun _ => 0⟩
  obtain ⟨V, hV⟩ := SchemesCurvesNs564.ArtinGaloisNs764.convex_measure_eq_lem_214 (Θ := Box (e.matrix_linear_prop_lem_860 1 Q)) X hX
  have hX' : MatrixLinearNs1134 V := convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9380 (fun o => (X o, V o)) hV
  have J' : ∀ α, w.ConvexMeasureNs1206 sc (e.matrix_linear_prop_lem_860 1 Q α) (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) α) := fun α =>
    Classical.choice ((hSup _ (convex_measure_prop_lem_1672 hH α)).1 (e.matrix_linear_prop_lem_860 1 Q α) (by rw [convex_measure_eq_lem_3208]; exact (h_log_le_hyp_894 α).1)
      (by rw [convex_measure_eq_lem_3208]; linarith [(h_log_le_hyp_894 α).2.1]))
  have h_step_hyp_48312 : ∀ π, w.ConvexMeasureNs1206 sc (Q (e.lo π)) (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) (e.lo π)) := fun π =>
    Classical.choice ((hSup _ (convex_measure_prop_lem_1672 hH (e.lo π))).1 (Q (e.lo π)) (h_log_le_hyp_894 _).1
      (by linarith [(h_log_le_hyp_894 (e.lo π)).2.1]))
  have h_le_hyp_1782 : MatrixLinearNs104 sc h η m k₀ k₁ e f A q 1 ν Hn J ϖ lam t :=
    { hH with convex_measure_eq_zero_lem_160 := ⟨le_rfl, fun _ => one_dvd _⟩, artin_galois_le_lem_954 := by norm_num }
  have hP1 : ArtinGaloisStruct162 1 ν Hn wi' := ⟨by omega, h_le_hyp_842, fun v => by have := h_step_hyp_28500 v; push_cast; omega⟩
  have hprime := h_prod_le_hyp_18 (w := w) h_le_hyp_1782 (hE.mono (by omega)) h_le_hyp_6188 (h_step_hyp_19836 mvpoly_poly_eq_lem_1628 (by omega)) hP1
  have h_mem_hyp_3552 : sc.T ^ 4 ≤ (g.β * sc.T) ^ (coreArithmeticDef_1054 + artinGaloisDef_92 + 4) := by
    rw [h_lt_hyp_672]
    exact (pow_le_pow_right₀ h_le_hyp_5694 (by omega)).trans
      (pow_le_pow_left₀ val_fld_2864.le (le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740) _)
  have h_step_hyp_30378 : ∀ π, Hn * sc.T ^ 4 * (Q (e.lo π) : ℝ) ≤ Q (e.up π) := fun π => by
    have h1 := hCS.val_fld_5682 π
    have h2 : Hn * sc.T ^ 4 ≤ (Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) * (g.β * sc.T) ^ (coreArithmeticDef_1054 + artinGaloisDef_92 + 4) * 1 := by
      rw [mul_one]
      exact mul_le_mul h_le_hyp_12262 h_mem_hyp_3552 (by positivity) (add_nonneg (by linarith) (Nat.cast_nonneg _))
    exact (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)).trans h1
  have h_lt_hyp_638 : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R'' := by
    have h_le_hyp_7066 : (t : ℝ) ≤ t * sc.G := le_mul_of_one_le_right (NNReal.coe_nonneg t) val_fld_2938
    have hA : (t : ℝ) * (2 * sc.G + 1) + 4 ≤ 7 * t * sc.G := by linarith
    have val_fld_4214 : (7 : ℝ) ≤ sc.G ^ 3 :=
      ((by norm_num : (7 : ℝ) ≤ 15).trans (h_le_hyp_4852.trans h_step_hyp_47444)).trans
        (le_self_pow₀ val_fld_2938 (by norm_num))
    have h_step_hyp_7780 : sc.G * (7 * t * sc.G) ≤ t * sc.G ^ 5 := by
      have := mul_le_mul_of_nonneg_left val_fld_4214 (by positivity : (0 : ℝ) ≤ t * sc.G ^ 2)
      linarith
    calc (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4)
        ≤ sc.G * ((t : ℝ) * (2 * sc.G + 1) + 4) := mul_le_mul_of_nonneg_right (h_step_hyp_29554.trans h_step_hyp_47444)
          (add_nonneg (mul_nonneg (NNReal.coe_nonneg t) (by linarith)) (by norm_num))
      _ ≤ sc.G * (7 * t * sc.G) := mul_le_mul_of_nonneg_left hA h_ne_zero_hyp_1506
      _ ≤ t * sc.G ^ 5 := h_step_hyp_7780
      _ ≤ R'' := by linarith
  have submodule_le_lem_172 := hF (w := w) e h_step_hyp_22070 (by norm_num) h_step_hyp_56632 hE.prop_fld_500 hH.inj hH.artin_galois_le_lem_1336 h_le_hyp_5760 hH.nodes wi' (by omega) h_le_hyp_842
    (fun v => by have := h_step_hyp_28500 v; push_cast; omega) hH.log_le_fld_46 h_step_hyp_30378 t (by exact_mod_cast core_arithmetic_eq_lem_1284) (h_step_hyp_31962 cF (by omega))
    R'' h_lt_hyp_638 (st := convexMeasureDef_770 h η (convexMeasureDef_650 A f)) (st' := convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f))
    (convex_measure_eq_lem_3198 e h η lam A f) h_step_hyp_23598 J' h_step_hyp_48312 (Θ * Real.sqrt η / 2) hprime
    (hE.tot_deg_le_lem_36.trans (inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ h_le_hyp_5694 (by omega))))
  have h_not_hyp_32 := submodule_le_lem_172 V hX'
  have h_eq_hyp_1756 : ((((1 : ℕ) : ℤ) * wi' + 1, ((1 : ℕ) : ℤ)) : ℤ × ℤ) = (s, 1) := by rw [hs]; simp
  rw [h_eq_hyp_1756] at h_not_hyp_32
  have h_eq_hyp_2502 : dist ((polynomial_rings_mem_of_has_deriv_deriv_lem hH.inj (s, 1) t R'' fun v => PolynomialRingsNs34.IsZmodZmodEqPred6 e (fun α => (h_step_hyp_23598 α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y
      fun o => e.ex 1 wi' (V o))
      ((CoreArithmeticNs810.zmodDef_262 e h_step_hyp_22070 (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988)).Y V) ≤
      Real.sqrt (Fintype.card Pl) * (Θ * Real.sqrt η / 2 + o₁ sc + 30 / t) +
        Fintype.card σ * (ConvexMeasureNs1482.tendstoDef sc 1 + 30 / t) := h_not_hyp_32
  have h_step_hyp_59904 : MatrixLinearNs1134 fun o => e.ex 1 wi' (V o) := convex_measure_eq_lem_5558 (e.convex_measure_prop_lem_310 h_step_hyp_22070 wi') V hX'
  have hAdd : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (B' o) (e.ex a wi (X o)) :=
    convex_measure_eq_lem_5558 PolynomialRingsNs34.convex_measure_eq_lem_6780 (mvpoly_poly_eq_lem_28 B' fun o => e.ex a wi (X o)) h_step_hyp_11636
  have combinatoricsGraphDef_290 := PolynomialRingsNs52.matrix_linear_eq_lem_6050
    (polynomial_rings_mem_of_has_deriv_deriv_lem hH.inj (s, 1) t R'' fun v => PolynomialRingsNs34.IsZmodZmodEqPred6 e (fun α => (h_step_hyp_23598 α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)) _ _ hAdd h_step_hyp_59904
  have polynomial_rings_prop_lem_1164 := ConvexMeasureNs242.convex_measure_le_lem_676 h_eq_hyp_2502
  have matrix_linear_prop_lem_1382 := ConvexMeasureNs1918.convex_measure_eq_of_card_lem_8 e h_step_hyp_22070 h_step_hyp_56632 hE.prop_fld_500 J' h_step_hyp_48312 V hX'
  have h_eq_hyp_5400 : 2 * (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    have : 2 * Fintype.card Pl ≤ Fintype.card σ := by omega
    exact_mod_cast this
  have hΘ : (17 : ℝ) ≤ Θ := by
    have h2 : Real.log 2 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    have h3 := Real.log_two_gt_d9
    linarith [hE.log_le_lem_1572]
  have prop_fld_1538 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have hS1 : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hM1
  have h_ne_zero_hyp_630 : Real.sqrt (2 * Fintype.card Pl) ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_le_sqrt h_eq_hyp_5400
  have hP' : Real.sqrt (Fintype.card Pl) ≤ Real.sqrt (Fintype.card σ : ℝ) :=
    Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card Pl)])
  have h_le_hyp_1724 : 0 ≤ o₁ sc := Real.rpow_nonneg val_fld_2864.le _
  have h_lt_hyp_1032 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have h_eq_hyp_8446 := convex_measure_le_lem_2124 h_step_hyp_56632 (le_refl sc.T)
  have h_eq_hyp_8554 := convex_measure_le_lem_2124 h_step_hyp_56632 h_tendsto_hyp_58
  have h_eq_hyp_1866 := convex_measure_le_lem_4014 h_step_hyp_56632
  have h_eq_hyp_5558 := sqrt_le_lem_50 h_step_hyp_56632 hM1 hE.prop_fld_500
  have h_eq_hyp_8602 := convex_measure_le_lem_3688 h_step_hyp_56632 prop_fld_1538 h_step_hyp_29554 (h_step_hyp_19836 3 (by omega))
  have h_le_hyp_10858 : 30 / (t : ℝ) ≤ o₁ sc :=
    le_trans (div_le_div_of_nonneg_right (by linarith) (NNReal.coe_nonneg t)) h_eq_hyp_8602
  have h_le_hyp_9236 : Θ ≤ Θ ^ C := le_self_pow₀ (by linarith) val_fld_5594
  have f1 := mul_le_mul_of_nonneg_right h_ne_zero_hyp_630 hH.prop_fld_518
  have f2 : 20 * Real.sqrt (Fintype.card σ : ℝ) / sc.T ≤ 10 * Real.sqrt (Fintype.card σ : ℝ) * o₁ sc :=
    calc 20 * Real.sqrt (Fintype.card σ : ℝ) / sc.T = 10 * Real.sqrt (Fintype.card σ : ℝ) * (2 / sc.T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_eq_hyp_8446 (by linarith)
  have linear_recurrence_eq_lem_228 := mul_le_mul_of_nonneg_right hP'
    (add_nonneg (add_nonneg (div_nonneg (mul_nonneg (by linarith) h_lt_hyp_1032) (by norm_num)) h_le_hyp_1724)
      (div_nonneg (by norm_num) (NNReal.coe_nonneg t)) : (0 : ℝ) ≤ Θ * Real.sqrt η / 2 + o₁ sc + 30 / t)
  have linear_recurrence_eq_lem_836 := mul_le_mul_of_nonneg_left h_le_hyp_10858 hS0
  have linear_recurrence_eq_lem_360 : (Fintype.card σ : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 ≤ Real.sqrt (Fintype.card σ : ℝ) * o₁ sc :=
    calc (Fintype.card σ : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1
        = Real.sqrt (Fintype.card σ : ℝ) * (Real.sqrt (Fintype.card σ : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1) := by
          rw [← mul_assoc, Real.mul_self_sqrt prop_fld_1538]
      _ ≤ _ := mul_le_mul_of_nonneg_left h_eq_hyp_5558 hS0
  have linear_recurrence_iff_lem_14 : (Fintype.card σ : ℝ) * (30 / t) ≤ o₁ sc :=
    calc (Fintype.card σ : ℝ) * (30 / t) = 30 * Fintype.card σ / t := by ring
      _ ≤ _ := h_eq_hyp_8602
  have matrix_linear_eq_zero_lem_944 : o₁ sc ≤ Real.sqrt (Fintype.card σ : ℝ) * o₁ sc := le_mul_of_one_le_left h_le_hyp_1724 hS1
  have g1 := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ Θ ^ C by linarith) (mul_nonneg hH.prop_fld_518 hS0)
  have g2 := mul_le_mul_of_nonneg_right (show Θ / 2 ≤ Θ ^ C by linarith) (mul_nonneg h_lt_hyp_1032 hS0)
  have coreArithmeticDef_2204 := mul_le_mul_of_nonneg_right (show (17 : ℝ) ≤ Θ ^ C by linarith) (mul_nonneg h_le_hyp_1724 hS0)
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs242
