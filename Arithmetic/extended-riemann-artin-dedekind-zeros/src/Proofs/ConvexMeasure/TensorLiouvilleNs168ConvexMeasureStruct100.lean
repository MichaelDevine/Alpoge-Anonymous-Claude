module
public import Proofs.ConvexMeasure.TensorLiouvilleNs168WittSubspace860
public import Proofs.ConvexMeasure.CoreArithmeticNs2200AuxConvexMeasureExists
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure710
public import Proofs.ConvexMeasure.ConvexMeasureNs2142LogExists20
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.TensorLiouvilleNs168
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200
open ArtinDedekindLSeries.TensorLiouvilleNs168.ConvexMeasureNs2142

structure ConvexMeasureStruct100 (c : ℕ) (Θ : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] (f : Λ → ℤ → ℕ) (θ : ℝ≥0) {k : ℕ} (ν : Fin k → ℤ) (Hn J ϖ lam : ℝ) (t : ℝ≥0)
    (lo U zc z S₀ S₁ h_step_hyp_30626 h_step_hyp_42744 h_step_hyp_34268 h_step_hyp_34208 h_step_hyp_53202 h_step_hyp_5682 : ℝ) : Prop where
  ne : Nonempty Λ
  env : ConvexMeasureNs1330 c Θ sc h η (Fintype.card (Λ × Fin (m + 1)))
  prop_fld_270 : sc.T ^ c ≤ (t : ℝ)
  abelian_heights_eq_lem_2442 : ConvexMeasureNs848 w sc h η m 0 (logDef_38 η) lo (U + 30 * Real.log sc.T) zc
  coreArithmeticDef_804 : ConvexMeasureNs1968 η f
  val_le_lem_24 : ∀ ℓ k, f ℓ k ≤ m
  ratio : Real.exp (logDef_38 η * η) ≤ 1.9
  prop_fld_2084 : 2 * h / lam ≤ θ
  card_norm_exists_of_matrix_lem : θ ≤ 1 / 8
  artin_galois_le_lem_1336 : 3 ≤ k
  mvpoly_poly_le_lem_180 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  inj : Function.Injective ν
  nodes : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn
  log_le_fld_46 : Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ)
  convex_measure_le_lem_750 : 0 < t
  log_abs_sum_mem_lem_4 : lam = k * (t : ℝ)
  convex_measure_le_lem_2478 : 16 * h ≤ lam
  matrix_linear_le_lem_810 : (t : ℝ) ≤ h
  combinatorics_graph_le_lem_480 : 4 ≤ J
  combinatorics_graph_le_lem_1412 : J ≤ sc.T
  val_fld_5384 : ϖ ^ 2 = 10 * Real.log J / J
  prop_fld_518 : 0 ≤ ϖ
  prop_fld_566 : k * Θ ^ c * ϖ ≤ 1
  m_le_n : m ≤ sc.n
  prop_fld_996 : 0 ≤ zc
  core_arithmetic_le_lem_2532 : zc ≤ lo
  floor : zc + c * Real.log sc.T + Real.log 2 ≤ h_step_hyp_42744 * Real.log 2
  val_fld_6600 : (m + 1) * Real.log 5 + c * Real.log sc.T ≤ h_step_hyp_42744 * Real.log 2
  ceil : h_step_hyp_34268 * Real.log 2 ≤ z
  prop_fld_696 : 1 ≤ z
  core_arithmetic_le_lem_4808 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ)
  combinatorics_graph_le_lem_680 : (m : ℝ) ≤ Θ
  prop_fld_1450 : z ≤ Θ
  log_fld_6 : Real.log (2 * Hn) ≤ Θ
  rat : PolynomialRingsNs52.ConvexMeasureStruct30 S₀ S₁ h_step_hyp_30626
  prop_fld_1846 : h_step_hyp_30626 ≤ sc.T⁻¹
  prop_fld_1798 : h_step_hyp_34208 ≤ S₁ / 2
  prop_fld_2262 : h_step_hyp_34208 + 6 ≤ sc.G ^ 5
  sqrt_fld_4 : h_step_hyp_34208 / Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ
  val_fld_5918 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁
  log_le_fld_78 : Real.log S₁ ≤ Θ
  prop_fld_202 : h_step_hyp_53202 ≤ sc.T ^ (-(1 / 2 : ℝ))
  prop_fld_1050 : h_step_hyp_5682 ≤ 1
  lo_le : lo ≤ 3 * Θ
  core_arithmetic_le_lem_1444 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)

def IsLogSqrtExistsPred2 (c : ℕ) (sc : CoreArithmeticNs3364) (h η : ℝ) (M k : ℕ) (Θ lam ε ϖ : ℝ) (t : ℝ≥0) (S₀ S₁ : ℝ) : ℝ :=
  M * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
    (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) + 200 * S₁ ^ 6 * Real.log S₀

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_lem_1808 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) (hL : IsConvexMeasureExistsPred94 hH) : ∃ c : ℕ, ∀ {Θ : ℝ} {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {Λ : Type}
    [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ} {θ : ℝ≥0} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    {lo U zc z S₀ S₁ h_step_hyp_30626 h_step_hyp_42744 h_step_hyp_34268 h_step_hyp_34208 h_step_hyp_53202 h_step_hyp_5682 : ℝ},
    ConvexMeasureStruct100 c Θ w sc h η m f θ ν Hn J ϖ lam t lo U zc z S₀ S₁ h_step_hyp_30626 h_step_hyp_42744 h_step_hyp_34268 h_step_hyp_34208 h_step_hyp_53202 h_step_hyp_5682 →
    IsConvexMeasurePropPred32 w sc h η m f θ Hn J h_step_hyp_42744 h_step_hyp_34268 lo U (S₀ / 10 ^ 10) h_step_hyp_34208 h_step_hyp_53202 h_step_hyp_5682
      (IsLogSqrtExistsPred2 c sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam h_step_hyp_5682 ϖ t S₀ S₁)
      (2000 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁) (100 * h_step_hyp_30626 + 30 / t)
      (Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) (Real.log Hn + 50 * Real.log sc.T)
      (100 * h_step_hyp_53202 + 5 * o₁ sc + 100 / t + Θ * Real.sqrt η) (Real.log Hn + (70 + c) * Real.log sc.T + 20 * Θ) := by
  obtain ⟨c, hc⟩ := hL
  refine ⟨c + 1, ?_⟩
  intro Θ w sc h η m Λ _ _ f θ k ν Hn J ϖ lam t lo U zc z S₀ S₁ h_step_hyp_30626 h_step_hyp_42744 h_step_hyp_34268 h_step_hyp_34208 h_step_hyp_53202 h_step_hyp_5682 exp_eventually_lem_18
  intro s e A D R o ε Uc hs core_arithmetic_eq_lem_4516 val_fld_2332 matrix_linear_mem_lem_1300 hA1 hA2 hD h_eq_hyp_6300 hR ho ho' hε hε' hUc h_card_lt_hyp st
  haveI := exp_eventually_lem_18.ne
  have env := exp_eventually_lem_18.env
  have hη : 0 < η := env.val_fld_6058
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) env.polynomial_rings_exists_lem_300.1
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_step_hyp_48100 : (2 : ℝ) ≤ 10 ^ 5000 :=
    le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0))
  have val_fld_6406 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (le_trans h_step_hyp_48100 env.polynomial_rings_exists_lem_300.1)
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) exp_eventually_lem_18.rat.prop_fld_2148
  have hδr : 0 ≤ h_step_hyp_30626 := le_trans (one_div_nonneg.mpr hS₁) exp_eventually_lem_18.rat.prop_fld_1112
  have h_log_le_hyp_1036 : 0 ≤ Real.log S₁ := Real.log_nonneg (le_trans (by norm_num) exp_eventually_lem_18.rat.prop_fld_2148)
  have hΘ : 1 ≤ Θ := le_trans exp_eventually_lem_18.prop_fld_696 exp_eventually_lem_18.prop_fld_1450
  have ht : (0 : ℝ) < t := NNReal.coe_pos.mpr exp_eventually_lem_18.convex_measure_le_lem_750
  have hh : 0 < h := lt_of_lt_of_le ht exp_eventually_lem_18.matrix_linear_le_lem_810
  have val_fld_4140 : 0 ≤ lam := by linarith [exp_eventually_lem_18.convex_measure_le_lem_2478]
  have h_card_hyp_30 : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg c) h_log_height_hyp_12
  have deriv_coeff_nat_deg_le_lem_6 : Θ ^ c ≤ Θ ^ (c + 1) := pow_le_pow_right₀ hΘ (Nat.le_succ c)
  have h_val_hyp_214 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hη.le _
  have hY : 0 ≤ Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) :=
    add_nonneg (add_nonneg (Real.sqrt_nonneg ϖ) h_val_hyp_214) (Real.sqrt_nonneg _)
  have h_le_hyp_10888 : 0 ≤ Real.log Hn := by
    have core_arithmetic_eq_lem_15176 := exp_eventually_lem_18.nodes ⟨0, by have := exp_eventually_lem_18.artin_galois_le_lem_1336; omega⟩
    have h1 : (1 : ℝ) ≤ (ν ⟨0, by have := exp_eventually_lem_18.artin_galois_le_lem_1336; omega⟩ : ℝ) := by exact_mod_cast core_arithmetic_eq_lem_15176.1
    exact Real.log_nonneg (le_trans h1 core_arithmetic_eq_lem_15176.2)
  have hfl := exp_eventually_lem_18.floor
  have h_eq_hyp_6238 := exp_eventually_lem_18.val_fld_6600
  have h_eq_hyp_5988 := h_card_lt_hyp
  push_cast at hfl h_eq_hyp_6238 h_eq_hyp_5988
  have hm : ∀ α : Λ × Fin (m + 1), h_step_hyp_42744 ≤ (e α.2 : ℝ) ∧ (e α.2 : ℝ) + 1 ≤ h_step_hyp_34268 := fun α =>
    matrix_linear_mem_lem_1300 α.2 (Nat.lt_succ_iff.mp α.2.isLt)
  have hb : ∀ α : Λ × Fin (m + 1), h_step_hyp_42744 * Real.log 2 ≤ e α.2 * Real.log 2 ∧
      e α.2 * Real.log 2 + Real.log 2 ≤ h_step_hyp_34268 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hm α).1 polynomial_rings_mem_of_mvpoly_poly_lem_170.le, by
      have := mul_le_mul_of_nonneg_right (hm α).2 polynomial_rings_mem_of_mvpoly_poly_lem_170.le
      linarith⟩
  have hlm : ∀ α : Λ × Fin (m + 1), h_step_hyp_42744 - 1 ≤ (IsConvexMeasureLtPred6 e s α.2 : ℝ) ∧ (IsConvexMeasureLtPred6 e s α.2 : ℝ) ≤ h_step_hyp_34268 := by
    intro α
    have hα := hm α
    unfold IsConvexMeasureLtPred6
    simp only [Function.update_apply]
    split_ifs with h1 h2
    · rw [h1] at hα
      push_cast [Nat.cast_sub core_arithmetic_eq_lem_4516]
      constructor <;> linarith [hα.1, hα.2]
    · have h3 := matrix_linear_mem_lem_1300 (s + 1) (by omega)
      push_cast
      exact ⟨by linarith only [h3.1, h3.2], by linarith only [h3.1, h3.2]⟩
    · exact ⟨by linarith only [hα.1, hα.2], by linarith only [hα.1, hα.2]⟩
  have hba : ∀ α : Λ × Fin (m + 1), (h_step_hyp_42744 - 1) * Real.log 2 ≤ IsConvexMeasureLtPred6 e s α.2 * Real.log 2 ∧
      IsConvexMeasureLtPred6 e s α.2 * Real.log 2 ≤ h_step_hyp_34268 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hlm α).1 polynomial_rings_mem_of_mvpoly_poly_lem_170.le, mul_le_mul_of_nonneg_right (hlm α).2 polynomial_rings_mem_of_mvpoly_poly_lem_170.le⟩
  obtain ⟨h_eq_hyp_5914, hqa⟩ := convex_measure_eq_lem_3548 (Λ := Λ) s hs core_arithmetic_eq_lem_4516
  haveI : ∀ α, NeZero ((convexMeasureDef_620 m s hs Λ).matrix_linear_prop_lem_860 2 (convexMeasureDef_632 m e) α) := fun α => by
    rw [hqa]
    infer_instance
  have hlq : ∀ α : Λ × Fin (m + 1), Real.log ((convexMeasureDef_632 m e α : ℕ) : ℝ) = e α.2 * Real.log 2 := fun α =>
    log_exists_lem_20 _
  have h_step_hyp_8060 : ∀ α : Λ × Fin (m + 1), Real.log (((convexMeasureDef_620 m s hs Λ).matrix_linear_prop_lem_860 2 (convexMeasureDef_632 m e) α : ℕ) : ℝ) =
      IsConvexMeasureLtPred6 e s α.2 * Real.log 2 := fun α => by
    rw [hqa]
    exact log_exists_lem_20 _
  have hA : (A : ℝ) ≤ 1 := by exact_mod_cast hA2
  have h_step_hyp_3106 : MatrixLinearNs104 sc h η m 0 (logDef_38 η) (convexMeasureDef_620 m s hs Λ) (convexMeasureDef_848 m f) A (convexMeasureDef_632 m e) 2 ν Hn J ϖ lam t :=
    { polynomial_rings_exists_lem_300 := env.polynomial_rings_exists_lem_300
      val_fld_6058 := hη
      ideal_prime_card_le_lem_2 := by
        rw [← NNReal.coe_le_coe]
        have : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
        rw [this]
        linarith [NNReal.coe_nonneg θ]
      core_arithmetic_le_lem_2526 := hA2
      val_le_lem_24 := fun α j => by
        unfold convexMeasureDef_848
        have := exp_eventually_lem_18.val_le_lem_24 α.1 j
        omega
      combinatorics_graph_le_lem_680 := exp_eventually_lem_18.m_le_n
      CombinatoricsGraphNs350 := fun π j => convex_measure_prop_lem_1554 s hs f π j
      ok := fun α => convex_measure_prop_lem_58 hη hA2 exp_eventually_lem_18.coreArithmeticDef_804 exp_eventually_lem_18.val_le_lem_24 α
      prop_fld_644 := le_refl 0
      ratio := exp_eventually_lem_18.ratio
      convex_measure_eq_zero_lem_160 := h_eq_hyp_5914
      tensor_liouville_eq_lem_354 := fun α => ⟨e α.2, rfl⟩
      artin_galois_le_lem_954 := le_refl 2
      artin_galois_le_lem_1336 := exp_eventually_lem_18.artin_galois_le_lem_1336
      mvpoly_poly_le_lem_180 := exp_eventually_lem_18.mvpoly_poly_le_lem_180
      inj := exp_eventually_lem_18.inj
      nodes := exp_eventually_lem_18.nodes
      log_le_fld_46 := exp_eventually_lem_18.log_le_fld_46
      convex_measure_le_lem_750 := exp_eventually_lem_18.convex_measure_le_lem_750
      log_abs_sum_mem_lem_4 := exp_eventually_lem_18.log_abs_sum_mem_lem_4
      convex_measure_le_lem_2478 := exp_eventually_lem_18.convex_measure_le_lem_2478
      matrix_linear_le_lem_810 := exp_eventually_lem_18.matrix_linear_le_lem_810
      abelian_heights_eq_lem_3072 := fun π => by
        obtain ⟨hu, hl⟩ := convex_measure_eq_lem_390 (Λ := Λ) s hs π
        rw [hu, hl]
        simpa [convexMeasureDef_632] using val_fld_2332
      combinatorics_graph_le_lem_480 := exp_eventually_lem_18.combinatorics_graph_le_lem_480
      combinatorics_graph_le_lem_1412 := exp_eventually_lem_18.combinatorics_graph_le_lem_1412
      prop_fld_518 := exp_eventually_lem_18.prop_fld_518
      val_fld_5384 := exp_eventually_lem_18.val_fld_5384 }
  have h_ne_zero_hyp_608 : 0 ≤ wittSubspaceDef_860 η m f s := Finset.sum_nonneg fun ℓ _ => prime_spectrum_log_le_lem_2 _ hη _ _ _
  have val_fld_1682 : 0 ≤ wittSubspaceDef_860 η m f (s + 1) := Finset.sum_nonneg fun ℓ _ => prime_spectrum_log_le_lem_2 _ hη _ _ _
  have hsum : (∑ π : Λ, ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (convexMeasureDef_848 m f ((convexMeasureDef_620 m s hs Λ).up π))).wt η m 0 (logDef_38 η) -
      (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (convexMeasureDef_848 m f ((convexMeasureDef_620 m s hs Λ).lo π))).wt η m 0 (logDef_38 η))) =
      wittSubspaceDef_860 η m f (s + 1) - wittSubspaceDef_860 η m f s := by
    unfold wittSubspaceDef_860
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    obtain ⟨hu, hl⟩ := convex_measure_eq_lem_390 (Λ := Λ) s hs ℓ
    rw [hu, hl]
    rfl
  have hX : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t +
        Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) ≤
      (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ (c + 1) * (lam * (h_step_hyp_5682 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t +
        Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) := by
    have hr : 0 ≤ (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) :=
      mul_nonneg (by linarith only [val_fld_4140, hh]) (Real.rpow_nonneg (by linarith only [val_fld_5822]) _)
    have hx0 : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
        (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by
      have := mul_nonneg val_fld_4140 (add_nonneg (add_nonneg (add_nonneg hε (Real.sqrt_nonneg ϖ)) h_val_hyp_214) (Real.sqrt_nonneg (o₁ sc)))
      have := Real.sqrt_nonneg (k * lam * h * ϖ)
      linarith
    have h_le_hyp_15230 : lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) ≤ lam * (h_step_hyp_5682 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
      mul_le_mul_of_nonneg_left (by linarith) val_fld_4140
    have hc0 : (0 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := Nat.cast_nonneg _
    exact mul_le_mul (mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 hc0) (by linarith) hx0
      (mul_nonneg hc0 (le_trans (pow_nonneg (by linarith) _) deriv_coeff_nat_deg_le_lem_6))
  have h_prod_le_hyp_10 : D + convexMeasureDef_124 sc h η m 0 (logDef_38 η) (convexMeasureDef_620 m s hs Λ) (convexMeasureDef_848 m f) A 2 k c Θ lam ε ϖ t +
        200 * S₁ ^ 6 * Real.log S₀ ≤
      D + A * h * (wittSubspaceDef_860 η m f (s + 1) - wittSubspaceDef_860 η m f s) * Real.log 2 +
        IsLogSqrtExistsPred2 (c + 1) sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam h_step_hyp_5682 ϖ t S₀ S₁ := by
    unfold convexMeasureDef_124 IsLogSqrtExistsPred2
    rw [hsum]
    push_cast
    linarith [hX]
  have h_log_hyp_526 : (A : ℝ) * h * (wittSubspaceDef_860 η m f (s + 1) - wittSubspaceDef_860 η m f s) * Real.log 2 ≤
      h * wittSubspaceDef_860 η m f (s + 1) * Real.log 2 := by
    have h_coeff_nat_deg_eq_hyp : (A : ℝ) * (wittSubspaceDef_860 η m f (s + 1) - wittSubspaceDef_860 η m f s) ≤ wittSubspaceDef_860 η m f (s + 1) := by
      nlinarith [mul_nonneg (NNReal.coe_nonneg A) h_ne_zero_hyp_608, mul_le_mul_of_nonneg_right hA val_fld_1682]
    have := mul_le_mul_of_nonneg_left h_coeff_nat_deg_eq_hyp (mul_nonneg hh.le polynomial_rings_mem_of_mvpoly_poly_lem_170.le)
    nlinarith [this]
  have h_eq_hyp_1778 : R ≤ h_step_hyp_34208 := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2000) (Real.sqrt_nonneg
      ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * z))) h_log_le_hyp_1036
    linarith
  have h_step_hyp_12692 : R / Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ :=
    le_trans (div_le_div_of_nonneg_right h_eq_hyp_1778 (Real.sqrt_nonneg _)) exp_eventually_lem_18.sqrt_fld_4
  have hto : 0 ≤ 30 / (t : ℝ) := div_nonneg (by norm_num) ht.le
  have h7 : ∀ α : Λ × Fin (m + 1), zc + c * Real.log sc.T + Real.log 2 ≤ Real.log ((convexMeasureDef_632 m e α : ℕ) : ℝ) :=
    fun α => by rw [hlq α]; linarith [(hb α).1]
  have h_dvd_hyp_98 : ∀ α : Λ × Fin (m + 1), Real.log ((convexMeasureDef_632 m e α : ℕ) : ℝ) ≤ z :=
    fun α => by rw [hlq α]; linarith [(hb α).2, exp_eventually_lem_18.ceil]
  have h_eq_hyp_32 : ∀ α : Λ × Fin (m + 1), Real.log (((convexMeasureDef_620 m s hs Λ).matrix_linear_prop_lem_860 2 (convexMeasureDef_632 m e) α : ℕ) : ℝ) ≤ z :=
    fun α => by rw [h_step_hyp_8060 α]; linarith [(hba α).2, exp_eventually_lem_18.ceil]
  have h21 : D + convexMeasureDef_124 sc h η m 0 (logDef_38 η) (convexMeasureDef_620 m s hs Λ) (convexMeasureDef_848 m f) A 2 k c Θ lam ε ϖ t +
      200 * S₁ ^ 6 * Real.log S₀ ≤ S₀ / 10 ^ 10 := by linarith [h_prod_le_hyp_10, h_eq_hyp_6300, h_log_hyp_526]
  have h_step_hyp_31432 : ∀ α : Λ × Fin (m + 1), Real.log ((convexMeasureDef_632 m e α : ℕ) : ℝ) + Real.log Hn + 70 * Real.log sc.T ≤ Uc :=
    fun α => by rw [hlq α]; linarith [(hb α).2]
  have h_eq_hyp_3496 : lo + (c + 60) * Real.log sc.T + Real.log Hn ≤ Uc := by
    have h0 := matrix_linear_mem_lem_1300 0 (Nat.zero_le m)
    have he0 : (0 : ℝ) ≤ e 0 := Nat.cast_nonneg _
    have := mul_nonneg (show (0 : ℝ) ≤ h_step_hyp_34268 by linarith [h0.2]) polynomial_rings_mem_of_mvpoly_poly_lem_170.le
    linarith [exp_eventually_lem_18.lo_le]
  have h32 : (k : ℝ) * Θ ^ c * ϖ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left deriv_coeff_nat_deg_le_lem_6 (Nat.cast_nonneg k))
      exp_eventually_lem_18.prop_fld_518) exp_eventually_lem_18.prop_fld_566
  have h_step_hyp_36580 : ∀ α : Λ × Fin (m + 1), ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log ((convexMeasureDef_632 m e α : ℕ) : ℝ) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤
        Real.log (((convexMeasureDef_620 m s hs Λ).matrix_linear_prop_lem_860 2 (convexMeasureDef_632 m e) α : ℕ) : ℝ) :=
    fun α => ⟨by rw [hlq α]; linarith [(hb α).1], by rw [h_step_hyp_8060 α]; linarith [(hba α).1]⟩
  have h_step_hyp_20874 : ∀ α : Λ × Fin (m + 1), 20 * Θ + c * Real.log sc.T ≤ Uc - Real.log ((convexMeasureDef_632 m e α : ℕ) : ℝ) - Real.log Hn :=
    fun α => by rw [hlq α]; linarith [(hb α).2]
  have hsup : ConvexMeasureNs848 w sc h η m 0 (logDef_38 η) lo (Uc + 30 * Real.log sc.T) zc := ConvexMeasureNs848.mono (by linarith) exp_eventually_lem_18.abelian_heights_eq_lem_2442
  have htc : sc.T ^ c ≤ (t : ℝ) := le_trans (pow_le_pow_right₀ val_fld_5822 (Nat.le_succ c)) exp_eventually_lem_18.prop_fld_270
  have h_step_hyp_36482 : ConvexMeasureNs1330 c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) := ConvexMeasureNs1330.mono (Nat.le_succ c) env
  obtain ⟨wi, R', q'', _, -, s', -, h_step_hyp_46372⟩ := hc h_step_hyp_3106 h_step_hyp_36482 htc hsup exp_eventually_lem_18.prop_fld_2084 exp_eventually_lem_18.card_norm_exists_of_matrix_lem exp_eventually_lem_18.prop_fld_996 h7 h_dvd_hyp_98 h_eq_hyp_32
    exp_eventually_lem_18.prop_fld_696 exp_eventually_lem_18.core_arithmetic_le_lem_4808 exp_eventually_lem_18.combinatorics_graph_le_lem_680 exp_eventually_lem_18.prop_fld_1450 h_step_hyp_12692 exp_eventually_lem_18.log_fld_6 exp_eventually_lem_18.rat exp_eventually_lem_18.prop_fld_1846
    (by linarith [exp_eventually_lem_18.prop_fld_1798]) exp_eventually_lem_18.val_fld_5918 hD h21 ho (by linarith [exp_eventually_lem_18.prop_fld_202]) hε
    (le_trans hε' exp_eventually_lem_18.prop_fld_1050) h_step_hyp_31432 h_eq_hyp_3496 exp_eventually_lem_18.core_arithmetic_le_lem_2532 (by linarith [exp_eventually_lem_18.core_arithmetic_le_lem_1444]) (by linarith [exp_eventually_lem_18.prop_fld_2262]) exp_eventually_lem_18.log_le_fld_78
    Fintype.card_pos h32 h_step_hyp_36580 exp_eventually_lem_18.lo_le h_step_hyp_20874 st
  obtain ⟨s₂, hs₂⟩ := AbelianHeightsNs16.mono
    (D' := D + A * h * (wittSubspaceDef_860 η m f (s + 1) - wittSubspaceDef_860 η m f s) * Real.log 2 +
      IsLogSqrtExistsPred2 (c + 1) sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam h_step_hyp_5682 ϖ t S₀ S₁)
    (R' := R + 2000 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁)
    (o' := o + (100 * h_step_hyp_30626 + 30 / t))
    (ε' := ε + (Θ ^ (c + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc)) h_prod_le_hyp_10 le_rfl (by linarith)
    (by nlinarith [mul_le_mul_of_nonneg_right deriv_coeff_nat_deg_le_lem_6 hY]) s'
  obtain ⟨s₃, hs₃⟩ := convex_measure_prop_lem_386 hqa s₂ (convexMeasureDef_770 h η (convexMeasureDef_692 (A - 2 * θ) (convexMeasureDef_310 m f)))
  refine ⟨s₃, fun δ hδ => hs₃ _ _ _ ?_⟩
  rw [hs₂]
  exact convex_measure_prop_lem_32 (by linarith) (by linarith [exp_eventually_lem_18.prop_fld_202]) (h_step_hyp_46372 δ hδ)

structure ConvexMeasureStruct18 (c : ℕ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (lo U zc z S₀ S₁ h_step_hyp_30626 h_step_hyp_42744 h_step_hyp_34268 h_step_hyp_34208 : ℝ) : Prop where
  val_fld_6058 : 0 < η
  prop_fld_242 : 0 ≤ lo
  core_arithmetic_le_lem_2532 : zc ≤ lo
  polynomial_rings_exists_lem_300 : ConvexMeasureNs1482.IsTendstoEqPred20 sc
  tot_deg_le_lem_36 : sc.e ≤ (sc.T ^ c)⁻¹
  abelian_heights_eq_lem_2442 : ConvexMeasureNs848 w sc h η m 0 (logDef_38 η) lo (U + 30 * Real.log sc.T) zc
  coreArithmeticDef_804 : ConvexMeasureNs1968 η f
  val_le_lem_24 : ∀ ℓ k, f ℓ k ≤ m
  floor : zc ≤ h_step_hyp_42744 * Real.log 2
  ceil : h_step_hyp_34268 * Real.log 2 ≤ z
  prop_fld_696 : 1 ≤ z
  core_arithmetic_le_lem_4808 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ)
  rat : PolynomialRingsNs52.ConvexMeasureStruct30 S₀ S₁ h_step_hyp_30626
  prop_fld_1798 : h_step_hyp_34208 ≤ S₁ / 2
  val_fld_5918 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁
  core_arithmetic_le_lem_1444 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)

theorem log_nonempty_lem : ∃ c : ℕ, ∀ {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {lo U zc z S₀ S₁ h_step_hyp_30626 h_step_hyp_42744 h_step_hyp_34268 h_step_hyp_34208 h_step_hyp_53202 : ℝ},
    ConvexMeasureStruct18 c w sc h η m f lo U zc z S₀ S₁ h_step_hyp_30626 h_step_hyp_42744 h_step_hyp_34268 h_step_hyp_34208 →
    IsConvexMeasurePropPred16 w sc h η m f h_step_hyp_42744 h_step_hyp_34268 lo U (S₀ / 10 ^ 10) h_step_hyp_34208 h_step_hyp_53202 (S₁ ^ 6 * Real.log S₀) h_step_hyp_30626 (2 * h_step_hyp_30626) (o₁ sc)
      (10 * Real.log sc.T) (o₁ sc) (lo + (c + 30) * Real.log sc.T) := by
  obtain ⟨c, hc⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.log_card_le_lem_72
  refine ⟨c, ?_⟩
  intro w sc h η m Λ _ _ _ f lo U zc z S₀ S₁ h_step_hyp_30626 h_step_hyp_42744 h_step_hyp_34268 h_step_hyp_34208 h_step_hyp_53202 exp_eventually_lem_18
  intro e₀ e A D R o ε Uc matrix_linear_mem_lem_1300 he₀ hA hD h_eq_hyp_6300 hR ho ho' hUc h_card_lt_hyp st
  have hη : 0 < η := exp_eventually_lem_18.val_fld_6058
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) exp_eventually_lem_18.polynomial_rings_exists_lem_300.1
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_eq_hyp_2056 : 0 ≤ Real.log S₀ := Real.log_nonneg (le_trans (by norm_num) exp_eventually_lem_18.rat.prop_fld_1016)
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) exp_eventually_lem_18.rat.prop_fld_2148
  have hδr : 0 ≤ h_step_hyp_30626 := le_trans (one_div_nonneg.mpr hS₁) exp_eventually_lem_18.rat.prop_fld_1112
  have h_step_hyp_15468 : 0 ≤ S₁ ^ 6 * Real.log S₀ := mul_nonneg (pow_nonneg hS₁ 6) h_eq_hyp_2056
  have h_card_hyp_30 : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg c) h_log_height_hyp_12
  have hlo := exp_eventually_lem_18.prop_fld_242
  have h_le_hyp_11100 : 0 ≤ h_step_hyp_34268 := by
    have h0 := matrix_linear_mem_lem_1300 0 (Nat.zero_le m)
    have : (0 : ℝ) ≤ e 0 := Nat.cast_nonneg _
    linarith [h0.2]
  have h_log_le_hyp_78 : 0 ≤ h_step_hyp_34268 * Real.log 2 := mul_nonneg h_le_hyp_11100 polynomial_rings_mem_of_mvpoly_poly_lem_170.le
  have h_step_hyp_32718 : lo + (c + 30) * Real.log sc.T ≤ Uc := by linarith
  have hm : ∀ α : Λ × Fin (m + 1), h_step_hyp_42744 ≤ (e α.2 : ℝ) ∧ (e α.2 : ℝ) + 1 ≤ h_step_hyp_34268 := fun α =>
    matrix_linear_mem_lem_1300 α.2 (Nat.lt_succ_iff.mp α.2.isLt)
  have hu : ∀ α : Λ × Fin (m + 1), h_step_hyp_42744 ≤ ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) ∧
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) + 1 ≤ h_step_hyp_34268 := by
    intro α
    rw [Function.update_apply]
    split_ifs
    · exact he₀
    · exact hm α
  have hb : ∀ α : Λ × Fin (m + 1), h_step_hyp_42744 * Real.log 2 ≤ e α.2 * Real.log 2 ∧
      e α.2 * Real.log 2 + Real.log 2 ≤ h_step_hyp_34268 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hm α).1 polynomial_rings_mem_of_mvpoly_poly_lem_170.le, by
      have := mul_le_mul_of_nonneg_right (hm α).2 polynomial_rings_mem_of_mvpoly_poly_lem_170.le
      linarith⟩
  have hb₂ : ∀ α : Λ × Fin (m + 1), h_step_hyp_42744 * Real.log 2 ≤ ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ∧
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 + Real.log 2 ≤ h_step_hyp_34268 * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hu α).1 polynomial_rings_mem_of_mvpoly_poly_lem_170.le, by
      have := mul_le_mul_of_nonneg_right (hu α).2 polynomial_rings_mem_of_mvpoly_poly_lem_170.le
      linarith⟩
  have hlq : ∀ α : Λ × Fin (m + 1), Real.log ((convexMeasureDef_632 m e α : ℕ) : ℝ) = e α.2 * Real.log 2 := fun α =>
    log_exists_lem_20 _
  have h_step_hyp_17102 : ∀ α : Λ × Fin (m + 1), Real.log ((convexMeasureDef_632 m (Function.update e 0 e₀) α : ℕ) : ℝ) =
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 := fun α => log_exists_lem_20 _
  have hq : convexMeasureDef_510 (convexMeasureDef_692 A (convexMeasureDef_310 m f)) (convexMeasureDef_632 m e) (convexMeasureDef_632 m (Function.update e 0 e₀)) =
      convexMeasureDef_632 m (Function.update e 0 e₀) := by
    funext α
    unfold convexMeasureDef_510
    split_ifs with hz
    · rfl
    · have h0 : (α.2 : ℕ) ≠ 0 := fun h0 => hz (convex_measure_prop_lem_1244 exp_eventually_lem_18.val_le_lem_24 A α h0)
      simp only [convexMeasureDef_632, Function.update_of_ne h0]
  haveI : ∀ α, NeZero (convexMeasureDef_510 (convexMeasureDef_692 A (convexMeasureDef_310 m f)) (convexMeasureDef_632 m e) (convexMeasureDef_632 m (Function.update e 0 e₀)) α) :=
    fun α => by
      unfold convexMeasureDef_510
      split_ifs <;> infer_instance
  obtain ⟨s', -, h_step_hyp_46372⟩ := hc (k₀ := 0) (k₁ := logDef_38 η) (U := Uc) (S := S₀) (σ := Λ × Fin (m + 1))
    (P := convexMeasureDef_692 A (convexMeasureDef_310 m f)) (q := convexMeasureDef_632 m e) (convexMeasureDef_632 m (Function.update e 0 e₀)) exp_eventually_lem_18.polynomial_rings_exists_lem_300 exp_eventually_lem_18.tot_deg_le_lem_36
    (ConvexMeasureNs848.mono (by linarith) exp_eventually_lem_18.abelian_heights_eq_lem_2442) (fun α => convex_measure_prop_lem_58 hη hA exp_eventually_lem_18.coreArithmeticDef_804 exp_eventually_lem_18.val_le_lem_24 α)
    (fun α => by rw [hlq α]; linarith [(hb α).1, exp_eventually_lem_18.floor])
    (fun α => by rw [hlq α]; linarith [(hb α).2, exp_eventually_lem_18.ceil]) exp_eventually_lem_18.prop_fld_696 exp_eventually_lem_18.core_arithmetic_le_lem_4808 exp_eventually_lem_18.rat
    (by linarith [exp_eventually_lem_18.prop_fld_1798]) exp_eventually_lem_18.val_fld_5918 (by linarith)
    (fun α => by rw [hlq α]; linarith [(hb α).2]) h_step_hyp_32718 exp_eventually_lem_18.core_arithmetic_le_lem_2532 (by linarith [exp_eventually_lem_18.core_arithmetic_le_lem_1444])
    (fun α => ⟨by rw [h_step_hyp_17102 α]; linarith [(hb₂ α).1, exp_eventually_lem_18.floor], by rw [h_step_hyp_17102 α]; linarith [(hb₂ α).2, exp_eventually_lem_18.ceil]⟩)
    (fun α => by rw [h_step_hyp_17102 α]; linarith [(hb₂ α).2]) Fintype.card_pos st
  obtain ⟨st', hst'⟩ := convex_measure_prop_lem_386 hq s' (convexMeasureDef_770 h η (convexMeasureDef_692 A (convexMeasureDef_310 m f)))
  exact ⟨st', fun δ hδ => hst' _ _ _ (h_step_hyp_46372 δ hδ)⟩

end ArtinDedekindLSeries.TensorLiouvilleNs168
