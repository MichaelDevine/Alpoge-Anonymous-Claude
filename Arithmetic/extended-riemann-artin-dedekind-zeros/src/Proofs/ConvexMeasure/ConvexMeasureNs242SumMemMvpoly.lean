module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure650
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.CoreArithmetic.CoreArithmeticNs2200ConvexMeasureNs1330
public import Proofs.ConvexMeasure.CoreArithmeticNs2200CardLe166
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure578
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2154ConvexMeasure376

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs242

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

private theorem sum_mem_of_mvpoly_poly_lem {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {M t : ℝ} (h_le_hyp_11634 : 0 ≤ M)
    (hM : M ≤ sc.T ^ (1 / 1000 : ℝ) + 3) (ht : sc.T ≤ t) :
    ConvexMeasureNs1482.tendstoDef sc 1 + 100 * (M / sc.T) + 100 / t ≤ o₁ sc := by
  have val_fld_2864 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le (by positivity) val_fld_2864
  have val_fld_5822 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) val_fld_2864
  set s := sc.T ^ ((1 / 3 : ℝ) ^ 5) with hs
  have h_lt_hyp_1232 : 0 < s := Real.rpow_pos_of_pos h_lt_hyp_1728 _
  have h_le_hyp_8240 : sc.T = s ^ (243 : ℕ) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1728.le]; norm_num
  have h_step_hyp_2420 : ConvexMeasureNs1482.tendstoDef sc 1 = s⁻¹ ^ (81 : ℕ) := by
    rw [inv_pow, hs, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1728.le, ← Real.rpow_neg h_lt_hyp_1728.le, ConvexMeasureNs1482.tendstoDef]; norm_num
  have ho : o₁ sc = s⁻¹ := by
    rw [o₁, ConvexMeasureNs1482.tendstoDef, Real.rpow_neg h_lt_hyp_1728.le]
  have h_ne_zero_hyp_1336 : 10 ≤ s := by
    by_contra hlt
    push Not at hlt
    have h1 : s ^ 243 < (10 : ℝ) ^ 243 := pow_lt_pow_left₀ hlt h_lt_hyp_1232.le (by norm_num)
    have h2 : (10 : ℝ) ^ 243 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h3 : sc.T < 10 ^ 5000 := by rw [h_le_hyp_8240]; exact h1.trans_le h2
    exact absurd val_fld_2864 (not_le.mpr h3)
  have hMs : M ≤ 2 * s := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ s := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    linarith
  set u := s⁻¹ with hu
  have hu0 : 0 < u := inv_pos.mpr h_lt_hyp_1232
  have hu1 : u ≤ 1 / 10 := by
    rw [hu, one_div]; exact inv_anti₀ (by norm_num) h_ne_zero_hyp_1336
  have artin_galois_eq_lem_9628 : s * u = 1 := mul_inv_cancel₀ h_lt_hyp_1232.ne'
  have h_step_hyp_98 : sc.T⁻¹ = u ^ 243 := by rw [h_le_hyp_8240, hu, inv_pow]
  have h_step_hyp_29554 : M / sc.T ≤ 2 * u ^ 242 := by
    rw [div_eq_mul_inv, h_step_hyp_98]
    calc M * u ^ 243 ≤ (2 * s) * u ^ 243 := by gcongr
      _ = 2 * ((s * u) * u ^ 242) := by ring
      _ = 2 * u ^ 242 := by rw [artin_galois_eq_lem_9628, one_mul]
  have htT : 100 / t ≤ 100 * u ^ 243 := by
    rw [← h_step_hyp_98, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) h_lt_hyp_1728 ht
  have hu2 : u ^ 2 ≤ 1 / 100 := by nlinarith
  have hu3 : u ^ 3 ≤ 1 / 1000 := by nlinarith
  have a1 : u ^ 80 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have a2 : u ^ 241 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have a3 : u ^ 242 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have e1 : u ^ 81 = u * u ^ 80 := by ring
  have e2 : u ^ 242 = u * u ^ 241 := by ring
  have matrix_linear_eq_lem_9940 : u ^ 243 = u * u ^ 242 := by ring
  have mvpoly_poly_eq_lem_1986 : u * u ^ 80 ≤ u * (1 / 100) := mul_le_mul_of_nonneg_left (a1.trans hu2) hu0.le
  have polynomial_rings_eq_lem_4406 : u * u ^ 241 ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (a2.trans hu3) hu0.le
  have polynomial_rings_eq_lem_3516 : u * u ^ 242 ≤ u * (1 / 1000) := mul_le_mul_of_nonneg_left (a3.trans hu3) hu0.le
  rw [h_step_hyp_2420, ho]
  nlinarith

theorem card_le_lem_1198 (hS : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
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
    ∀ (ζ : ∀ α, ZmodLogZmodStruct w sc (q α) (convexMeasureDef_770 h η (convexMeasureDef_650 A f) α)), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
      ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f))
        (e.injDef_16 hH.inj wi t R'' hH.convex_measure_eq_zero_lem_160 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)) lo
        (U - Real.log Hn - 20 * Real.log sc.T) (Θ * Real.sqrt η + 3 * o₁ sc) := by
  obtain ⟨c₀, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := card_le_lem_166
  refine ⟨c₀ + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_step_hyp_49496 _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE h_tendsto_hyp_58 h_le_hyp_6188 hSup
    h_step_hyp_29500 hR1 h_le_hyp_668 hq h_ne_zero_hyp_434 hlo h_mem_hyp_3974 h_card_eq_hyp_2 h_step_hyp_49896 h_card_lt_hyp hUT ζ hζ
  have h_step_hyp_4904 : ConvexMeasureNs1330 c₀ Θ sc h η (Fintype.card σ) := ConvexMeasureNs1330.mono (Nat.le_succ c₀) hE
  have h_step_hyp_56632 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := hE.polynomial_rings_exists_lem_300
  have val_fld_2864 : (10 : ℝ) ^ 5000 ≤ sc.T := h_step_hyp_56632.1
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le (by positivity) val_fld_2864
  have val_fld_5822 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) val_fld_2864
  have h_ne_zero_hyp_2010 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) val_fld_2864
  clear val_fld_2864
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have matrix_linear_exists_lem_1318 : sc.T ^ c₀ ≤ (t : ℝ) := (pow_le_pow_right₀ val_fld_5822 (Nat.le_succ c₀)).trans h_tendsto_hyp_58
  have htT : sc.T ≤ (t : ℝ) := by
    have := pow_le_pow_right₀ val_fld_5822 (Nat.succ_le_succ (Nat.zero_le c₀))
    rw [pow_one] at this
    exact this.trans h_tendsto_hyp_58
  have h_lt_hyp_462 : (0 : ℝ) < t := lt_of_lt_of_le h_lt_hyp_1728 htT
  have hz : ∀ α, Real.log (q α) ≤ z := fun α => (hq α).2.2.1
  have hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hE.prop_fld_500
  have hG : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have hrange : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (R'' : ℝ) / t := by
    have h_step_hyp_29554 : (Fintype.card σ : ℝ) ≤ sc.G := by
      refine hM.trans (le_trans ?_ hG)
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
        _ = sc.T := Real.rpow_one _
    have h_le_hyp_13034 : 10 ≤ sc.G := le_trans h_ne_zero_hyp_2010 hG
    have val_fld_4290 : (10 : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) h_le_hyp_13034 3
    have h5 : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ sc.G ^ 5 := by
      have h_ne_zero_hyp_1506 : (0 : ℝ) ≤ sc.G := le_trans (by norm_num) h_le_hyp_13034
      have h_finrank_le_hyp_18 : sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left h_step_hyp_29554 h_ne_zero_hyp_1506
      have h_step_hyp_40434 : (10 : ℝ) * 10 ≤ sc.G * sc.G := mul_le_mul h_le_hyp_13034 h_le_hyp_13034 (by norm_num) h_ne_zero_hyp_1506
      have h_sqrt_le_hyp_26 : Real.sqrt (Fintype.card σ) ≤ sc.G :=
        Real.sqrt_le_iff.mpr ⟨h_ne_zero_hyp_1506, by nlinarith⟩
      have h_log_le_hyp_990 : Real.log sc.T ≤ sc.G := by
        have := Real.log_le_sub_one_of_pos h_lt_hyp_1728
        linarith
      have h_le_hyp_4054 : 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ 60 * (sc.G * sc.G) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h_sqrt_le_hyp_26 h_log_le_hyp_990 h_log_height_hyp_12 h_ne_zero_hyp_1506) (by norm_num)
      have val_fld_3692 : (sc.G * sc.G) * 10 ^ 3 ≤ (sc.G * sc.G) * sc.G ^ 3 :=
        mul_le_mul_of_nonneg_left val_fld_4290 (mul_nonneg h_ne_zero_hyp_1506 h_ne_zero_hyp_1506)
      have : sc.G ^ 5 = (sc.G * sc.G) * sc.G ^ 3 := by ring
      linarith only [h_finrank_le_hyp_18, h_step_hyp_40434, h_le_hyp_4054, val_fld_3692, this]
    refine h5.trans ?_
    rw [le_div_iff₀ h_lt_hyp_462]
    nlinarith
  have val_fld_5684 : ∀ v, WittSubspaceNs982 (e.IsLogNeZeroPred (ν v) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)) ((R'' : ℝ) / t)
      (((Fintype.card σ : ℝ) + 3) / sc.T) := fun v =>
    ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2154.convex_measure_prop_lem_376 (log_sqrt_card_eq_lem e ζ hζ (ν v) h_step_hyp_56632 hM) hrange
  have h_step_hyp_46372 : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_650 A f)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) lo U (ConvexMeasureNs1482.tendstoDef sc 1) := by
    intro Q _ hQq h_step_hyp_20778 matrixLinearDef_602
    have key : ∀ α, Le (ConvexMeasureNs1482.zmodZmodDef_162 (Q α) (q α)) (matrixLinearDef_602 α).toArtinGaloisNs814.toConvexMeasureNs1988 (ζ α).toConvexMeasureNs1988 (ConvexMeasureNs1482.tendstoDef sc 1) := by
      intro α
      have hc0 : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr h_lt_hyp_1728
      have h_ne_zero_hyp_604 : Q α ≠ 0 := NeZero.ne _
      have : NeZero (Q α * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero h_ne_zero_hyp_604 (pow_ne_zero _ hc0.ne')⟩
      have h_le_hyp_14532 : (1 : ℝ) ≤ ⌈sc.T⌉₊ := by exact_mod_cast hc0
      have h_le_hyp_8308 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
        have := Nat.ceil_lt_add_one h_lt_hyp_1728.le
        linarith
      have h_lt_hyp_742 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero h_ne_zero_hyp_604
      have h_log_hyp_436 : Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) = Real.log (Q α) + 10 * Real.log ⌈sc.T⌉₊ := by
        push_cast
        rw [Real.log_mul h_lt_hyp_742.ne' (by positivity), Real.log_pow]
        norm_num
      have h_log_le_hyp_1216 : 0 ≤ Real.log (⌈sc.T⌉₊ : ℝ) := Real.log_nonneg h_le_hyp_14532
      have h_log_hyp_482 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
        rw [← Real.log_mul (by norm_num) h_lt_hyp_1728.ne']
        exact Real.log_le_log (by linarith) h_le_hyp_8308
      have h_log_eq_hyp_6 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
      have h_eq_hyp_4082 := h_step_hyp_20778 α
      have h_log_hyp_138 : Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ U + 30 * Real.log sc.T := by
        rw [h_log_hyp_436]; nlinarith
      have h_lt_hyp_1814 : lo ≤ Real.log ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
        rw [h_log_hyp_436]; nlinarith
      have h_le_hyp_5118 := ((hSup (convexMeasureDef_650 A f α) (hH.ok α)).1 (Q α * ⌈sc.T⌉₊ ^ 10) h_lt_hyp_1814 h_log_hyp_138).some
      have h_le_hyp_3110 : (Q α : ℝ) * sc.T ^ 10 ≤ ((Q α * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
        push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_lt_hyp_1728.le (Nat.le_ceil _) 10) h_lt_hyp_742.le
      exact ConvexMeasureNs1482.convex_measure_prop_of_log_lem_58 (fun _ _ => le_rfl) (matrixLinearDef_602 α) (matrixLinearDef_602 α) h_le_hyp_3110 (h_log_hyp_138.trans hUT) h_le_hyp_5118 (hζ α) (hQq α)
        (by linarith [h_eq_hyp_4082.2]) h_step_hyp_56632
    have hpi := ArtinDedekindLSeries.PolynomialRingsNs52.sqrt_sum_eq_lem key
    have hsq : Real.sqrt (∑ _α : σ, ConvexMeasureNs1482.tendstoDef sc 1 ^ 2) = ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card σ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (show (0 : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 1 from Real.rpow_nonneg h_lt_hyp_1728.le _), mul_comm]
    rw [hsq] at hpi
    exact hpi
  have h_step_hyp_61474 := polynomial_rings_le_of_mvpoly_poly_lem_152 (R' := R'') (o' := ((Fintype.card σ : ℝ) + 3) / sc.T) (δ := ConvexMeasureNs1482.tendstoDef sc 1) hH h_step_hyp_4904 matrix_linear_exists_lem_1318 h_le_hyp_6188 hSup h_step_hyp_29500 hz
    h_ne_zero_hyp_434 hlo hUT h_mem_hyp_3974 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) val_fld_5684 h_step_hyp_46372
  refine convex_measure_prop_lem_32 le_rfl ?_ h_step_hyp_61474
  have := sum_mem_of_mvpoly_poly_lem h_step_hyp_56632 (M := (Fintype.card σ : ℝ) + 3) (by positivity) (by linarith [hM]) htT
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs242
