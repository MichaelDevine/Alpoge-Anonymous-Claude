module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure650
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.CoreArithmetic.CoreArithmeticNs2200ConvexMeasureNs1330
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure1686
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureLe
public import Proofs.ConvexMeasure.CoreArithmeticNs2200MonoEqZeroPart2
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureLt
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

section Aux

variable {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]

theorem ConvexMeasureAuxNs2.convex_measure_exists_lem_130 {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {q : σ → ℕ} (hq : ∀ α, ∃ j : ℕ, q α = 2 ^ j) (α : σ)
    (coeff_ne_zero_of_val_lem : e.matrix_linear_prop_lem_860 2 q α ≠ 0) :
    (∃ j : ℕ, e.matrix_linear_prop_lem_860 2 q α = 2 ^ j) ∧ e.matrix_linear_prop_lem_860 2 q α ≤ 2 * q α ∧ q α ≤ 2 * e.matrix_linear_prop_lem_860 2 q α := by
  obtain ⟨j, hj⟩ := hq α
  unfold CombinatoricsGraphPairNs.matrix_linear_prop_lem_860 at coeff_ne_zero_of_val_lem ⊢
  rcases hs : e.symm α with ⟨π, i⟩ | x
  · simp only [hs] at coeff_ne_zero_of_val_lem ⊢
    split_ifs at coeff_ne_zero_of_val_lem ⊢ with hi
    · exact ⟨⟨j + 1, by rw [hj, pow_succ, mul_comm]⟩, le_rfl, by omega⟩
    · rcases j with _ | j
      · simp [hj] at coeff_ne_zero_of_val_lem
      · refine ⟨⟨j, by rw [hj, pow_succ, Nat.mul_div_cancel _ two_pos]⟩, by omega, ?_⟩
        rw [hj, pow_succ, Nat.mul_div_cancel _ two_pos]
        exact le_of_eq (mul_comm _ _)
  · simp only [hs] at coeff_ne_zero_of_val_lem ⊢
    exact ⟨⟨j, hj⟩, by omega, by omega⟩

end Aux

def IsConvexMeasureExistsPred94 (hS : AnalyticZeroFree.IsExpGaloisExistsPred) : Prop :=
  ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {f : σ → ℤ → ℕ} {A θ : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 2 q α)] {D R o ε S S₁ h_step_hyp_30626 : ℝ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q 2 ν Hn J ϖ lam t),
    ConvexMeasureNs1330 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → 2 * h / lam ≤ θ → θ ≤ 1 / 8 →
    0 ≤ zc → (∀ α, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) →
    (∀ α, Real.log (e.matrix_linear_prop_lem_860 2 q α) ≤ z) →
    1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626 → h_step_hyp_30626 ≤ (sc.T)⁻¹ → R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + convexMeasureDef_124 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, Real.log (q α) + Real.log Hn + 70 * Real.log sc.T ≤ U) → lo + (c + 60) * Real.log sc.T + Real.log Hn ≤ U → zc ≤ lo →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 → Real.log S₁ ≤ Θ →
    1 ≤ Fintype.card σ → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.matrix_linear_prop_lem_860 2 q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    ∀ s : AbelianHeightsNs16 w sc h η (convexMeasureDef_650 A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ) (q'' : σ → ℕ) (_ : ∀ α, NeZero (q'' α)), ArtinGaloisStruct162 2 ν Hn wi ∧
        ∃ s' : AbelianHeightsNs16 w sc h η (convexMeasureDef_650 (A - 2 * θ) f) (e.matrix_linear_prop_lem_860 2 q)
            (D + convexMeasureDef_124 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S)
            (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 100 * h_step_hyp_30626 + 30 / t)
            (ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc),
          s'.y = IsZmodZmodPropPred38 (A - 2 * θ) q'' (card_prop_lem_8 θ (e.injDef_16 hH.inj wi t R' hH.convex_measure_eq_zero_lem_160 s.y)) ∧
          ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_650 A f)) s.y lo U δ →
            ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_650 (A - 2 * θ) f)) s'.y lo
              (U - Real.log Hn - 50 * Real.log sc.T) (δ + 100 * o + 5 * o₁ sc + 100 / t + Θ * Real.sqrt η)

theorem core_arithmetic_prop_lem_3928 (hS : AnalyticZeroFree.IsExpGaloisExistsPred) : IsConvexMeasureExistsPred94 hS := by
  obtain ⟨cS, hSt⟩ := card_le_lem_426 hS
  obtain ⟨mvpoly_poly_coeff_le_lem_92, h_step_hyp_5954⟩ := log_card_le_lem_308
  obtain ⟨matrixDef_390, h_step_hyp_51282⟩ := log_card_le_lem_152
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = cS + mvpoly_poly_coeff_le_lem_92 + matrixDef_390 + 30 := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_step_hyp_49496 _ _ _ _ e f A θ q _ _ D R o ε S S₁ h_step_hyp_30626 k ν Hn J ϖ lam t hH
    hE h_tendsto_hyp_58 hSup hθ h_eq_hyp_3120 deriv_card_coeff_prop_lem hfl hqz h_step_hyp_25272 hz h_step_hyp_25610 h_le_hyp_6188 h_step_hyp_57702 h_step_hyp_12692 h_step_hyp_49210 h_eq_hyp_1778 hδr h_le_hyp_12916 h_le_hyp_1922 hD h_mem_hyp_3828 h_le_hyp_1724 ho hε0 prop_fld_734
    h_step_hyp_2330 hlo h_log_le_hyp_308 hUT hG h_step_hyp_37178 hσ h_step_hyp_24474 h_eq_hyp_6238 h_step_hyp_49896 h_le_hyp_15286 s
  have h_mem_hyp_1054 : cS ≤ c := by omega
  have hT := hE.polynomial_rings_exists_lem_300.1
  have h_step_hyp_48100 : (10 : ℝ) ≤ sc.T := (le_self_pow₀ (by norm_num) (by norm_num)).trans hT
  clear hT
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_lt_hyp_1728 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_4022 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have hL2 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_step_hyp_40126 : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_le_hyp_4022
  have h_le_hyp_10286 : 1 ≤ Θ := hz.trans h_step_hyp_57702
  have h_log_le_hyp_850 : (cS : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h_mem_hyp_1054) h_le_hyp_4022
  have h_le_hyp_3378 : (1 : ℝ) ≤ Hn := by
    have hk : 0 < k := by have := hH.artin_galois_le_lem_1336; omega
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, hk⟩
    have h_eq_hyp_8490 : (1 : ℝ) ≤ (ν ⟨0, hk⟩ : ℝ) := by exact_mod_cast h1
    linarith
  have h_log_le_hyp_2 : 0 ≤ Real.log Hn := Real.log_nonneg h_le_hyp_3378
  have hS1 : (1 : ℝ) ≤ S := by linarith [h_eq_hyp_1778.prop_fld_1016]
  have h_le_hyp_7976 : (1 : ℝ) ≤ S₁ := by linarith [h_eq_hyp_1778.prop_fld_2148]
  have h_mem_hyp_2646 : 0 ≤ Real.log S := Real.log_nonneg hS1
  have h_log_le_hyp_1036 : 0 ≤ Real.log S₁ := Real.log_nonneg h_le_hyp_7976
  have val_fld_6544 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_mem_hyp_2646
  have hsq : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ := mul_nonneg (Real.sqrt_nonneg _) h_log_le_hyp_1036
  have prop_fld_1244 : 0 ≤ h_step_hyp_30626 := (one_div_pos.mpr (by linarith)).le.trans h_eq_hyp_1778.prop_fld_1112
  have h_step_hyp_39688 : 10 / (t : ℝ) ≤ 30 / t := div_le_div_of_nonneg_right (by norm_num) (NNReal.coe_nonneg t)
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := le_trans (NNReal.coe_nonneg t) hH.matrix_linear_le_lem_810
  have h_le_hyp_11608 : 0 ≤ lam := by linarith [hH.convex_measure_le_lem_2478]
  have hlc : convexMeasureDef_124 sc h η m k₀ k₁ e f A 2 k cS Θ lam ε ϖ t ≤ convexMeasureDef_124 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t :=
    convex_measure_le_lem_1158 h_mem_hyp_1054 h_le_hyp_10286 h_le_hyp_11608 hε0 hH.prop_fld_518 infPlaceFinPlaceDiscrDef
  have h_eq_hyp_7168 : Θ ^ cS ≤ Θ ^ c := pow_le_pow_right₀ h_le_hyp_10286 h_mem_hyp_1054
  have h_log_le_hyp_228 : (mvpoly_poly_coeff_le_lem_92 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show mvpoly_poly_coeff_le_lem_92 ≤ c by omega)) h_le_hyp_4022
  have h_log_le_hyp_562 : (matrixDef_390 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show matrixDef_390 ≤ c by omega)) h_le_hyp_4022
  have h_le_hyp_11020 : Θ ^ cS * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) ≤
      Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
    mul_le_mul_of_nonneg_right h_eq_hyp_7168
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hH.val_fld_6058.le _)) (Real.sqrt_nonneg _))
  have hab := convex_measure_le_lem_338 hE.polynomial_rings_exists_lem_300 hδr
  have h_mem_hyp_2086 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_step_hyp_44712 : ∀ α, (0 : ℝ) < e.matrix_linear_prop_lem_860 2 q α := fun α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (e.matrix_linear_prop_lem_860 2 q α))
  have hqa : ∀ α, Real.log (e.matrix_linear_prop_lem_860 2 q α) ≤ Real.log (q α) + Real.log 2 ∧
      Real.log (q α) ≤ Real.log (e.matrix_linear_prop_lem_860 2 q α) + Real.log 2 := by
    intro α
    obtain ⟨-, h1, h2⟩ := ConvexMeasureAuxNs2.convex_measure_exists_lem_130 hH.tensor_liouville_eq_lem_354 α (NeZero.ne (e.matrix_linear_prop_lem_860 2 q α))
    have h_eq_hyp_8490 : ((e.matrix_linear_prop_lem_860 2 q α : ℕ) : ℝ) ≤ 2 * q α := by exact_mod_cast h1
    have h2' : ((q α : ℕ) : ℝ) ≤ 2 * e.matrix_linear_prop_lem_860 2 q α := by exact_mod_cast h2
    have a1 := Real.log_le_log (h_step_hyp_44712 α) h_eq_hyp_8490
    have a2 := Real.log_le_log (h_mem_hyp_2086 α) h2'
    rw [Real.log_mul (by norm_num) (h_mem_hyp_2086 α).ne'] at a1
    rw [Real.log_mul (by norm_num) (h_step_hyp_44712 α).ne'] at a2
    constructor <;> linarith
  have h_eq_hyp_4600 : ∀ n : ℕ, n + 20 ≤ c → ∀ α, ∃ d : ℕ, d ∣ e.matrix_linear_prop_lem_860 2 q α ∧ NeZero d ∧
      (d : ℝ) * sc.T ^ n ≤ e.matrix_linear_prop_lem_860 2 q α ∧ (e.matrix_linear_prop_lem_860 2 q α : ℝ) ≤ 2 * sc.T ^ n * d ∧ zc ≤ Real.log d := by
    intro n hn α
    have hnc : ((n : ℝ) + 20) * Real.log sc.T ≤ c * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_le_hyp_4022
    have h5 : 0 ≤ ((m : ℝ) + 1) * Real.log 5 := mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    have hY : (1 : ℝ) ≤ sc.T ^ n := one_le_pow₀ val_fld_5822
    have h_eq_zero_hyp_34 : sc.T ^ n ≤ (e.matrix_linear_prop_lem_860 2 q α : ℝ) := by
      rw [← Real.log_le_log_iff (pow_pos h_lt_hyp_1728 n) (h_step_hyp_44712 α), Real.log_pow]
      linarith [(h_eq_hyp_6238 α).2]
    obtain ⟨p2, -, -⟩ := ConvexMeasureAuxNs2.convex_measure_exists_lem_130 hH.tensor_liouville_eq_lem_354 α (NeZero.ne (e.matrix_linear_prop_lem_860 2 q α))
    obtain ⟨d, hd, ⟨i, hi⟩, h1, h2⟩ := convex_measure_exists_lem_548 p2 hY h_eq_zero_hyp_34
    have h_lt_hyp_842 : (0 : ℝ) < d := by rw [hi]; positivity
    refine ⟨d, hd, ⟨by rw [hi]; positivity⟩, by rw [mul_comm]; exact h1, h2, ?_⟩
    have a := Real.log_le_log (h_step_hyp_44712 α) h2
    rw [Real.log_mul (mul_pos two_pos (pow_pos h_lt_hyp_1728 n)).ne' h_lt_hyp_842.ne',
      Real.log_mul two_ne_zero (pow_pos h_lt_hyp_1728 n).ne', Real.log_pow] at a
    linarith [(hqa α).2, hfl α]
  choose matrix_linear_ne_zero_lem_334 h_step_hyp_15588 h_ne_zero_hyp_452 h_step_hyp_62590 h_step_hyp_22178 h_step_hyp_26130 using h_eq_hyp_4600 mvpoly_poly_coeff_le_lem_92 (by omega)
  choose core_arithmetic_exists_lem_182 h_nat_deg_hyp_84 h_ne_zero_hyp_672 h_le_hyp_9276 h_step_hyp_62956 h_step_hyp_8598 using h_eq_hyp_4600 4 (by omega)
  have h_step_hyp_43182 : ConvexMeasureNs1330 cS Θ sc h η (Fintype.card σ) := ConvexMeasureNs1330.mono h_mem_hyp_1054 hE
  have h_le_hyp_3224 : sc.T ^ cS ≤ (t : ℝ) := (pow_le_pow_right₀ val_fld_5822 h_mem_hyp_1054).trans h_tendsto_hyp_58
  have h_step_hyp_44812 : ∀ α, zc + (cS : ℝ) * Real.log sc.T + Real.log 2 ≤ Real.log (q α) := fun α => by
    linarith [hfl α]
  have h_sqrt_hyp_70 : R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 := by linarith
  have h_step_hyp_2398 : D + convexMeasureDef_124 sc h η m k₀ k₁ e f A 2 k cS Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤
      S / 10 ^ 10 := by linarith
  have h_log_le_hyp_982 : lo + 60 * Real.log sc.T + Real.log Hn ≤ U := by linarith
  have h_log_hyp_44 : ∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U := fun α => by linarith [h_step_hyp_2330 α]
  have h_sqrt_hyp_74 : R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 := by linarith
  have h_le_hyp_7898 : (k : ℝ) * Θ ^ cS * ϖ ≤ 1 := by
    have : (k : ℝ) * Θ ^ cS * ϖ ≤ (k : ℝ) * Θ ^ c * ϖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_eq_hyp_7168 (by positivity)) hH.prop_fld_518
    linarith
  have h_step_hyp_6156 : ∀ α, ((m : ℝ) + 1) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + cS * Real.log sc.T ≤ Real.log (e.matrix_linear_prop_lem_860 2 q α) :=
    fun α => ⟨by linarith [(h_eq_hyp_6238 α).1], by linarith [(h_eq_hyp_6238 α).2]⟩
  have h_log_le_hyp_958 : ∀ α, 20 * Θ + cS * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [h_le_hyp_15286 α]
  obtain ⟨wi, R', h_step_hyp_29500, -, -, s₁, hy1, hA1⟩ := hSt hH h_step_hyp_43182 h_le_hyp_3224 hSup h_step_hyp_44812 h_step_hyp_25272 hqz hz h_step_hyp_25610 h_le_hyp_6188 h_step_hyp_57702 h_step_hyp_12692
    h_step_hyp_49210 h_eq_hyp_1778 hδr h_sqrt_hyp_70 h_le_hyp_1922 hD h_step_hyp_2398 h_le_hyp_1724 ho hε0 prop_fld_734 h_log_hyp_44 h_log_le_hyp_982 hUT h_sqrt_hyp_74 h_step_hyp_37178 hσ h_le_hyp_7898 h_step_hyp_6156 h_step_hyp_49896 h_log_le_hyp_958 s
  have hUle : U - Real.log Hn - 20 * Real.log sc.T + 30 * Real.log sc.T ≤ U + 30 * Real.log sc.T := by
    linarith
  obtain ⟨s₂, hy2, hA2⟩ := h_step_hyp_5954 (U := U - Real.log Hn - 20 * Real.log sc.T) (P := convexMeasureDef_336 e h η lam A f)
    θ matrix_linear_ne_zero_lem_334 hE.polynomial_rings_exists_lem_300 (ConvexMeasureNs1330.mono (by omega) hE).tot_deg_le_lem_36 (ConvexMeasureNs848.mono hUle hSup) (convex_measure_prop_lem_1672 hH)
    (fun α => by linarith [(hqa α).2, hfl α]) h_step_hyp_25272 hz h_step_hyp_25610 h_eq_hyp_1778 (by linarith) h_le_hyp_1922 (by linarith)
    (fun α => by linarith [(hqa α).1, h_step_hyp_2330 α]) (by linarith) h_log_le_hyp_308 (by linarith)
    (by have h_dvd_hyp_98 : (θ : ℝ) ≤ 1 / 8 := by exact_mod_cast h_eq_hyp_3120
        exact_mod_cast (show (θ : ℝ) ≤ 1      by linarith))
    (fun α => ⟨h_step_hyp_15588 α, h_step_hyp_62590 α, h_step_hyp_26130 α⟩) hσ deriv_card_coeff_prop_lem s₁
  have h_step_hyp_28524 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.ideal_prime_card_le_lem_2
  have h_norm_le_hyp_48 : (θ : ℝ) ≤ 1 / 8 := by exact_mod_cast h_eq_hyp_3120
  have h_deriv_norm_hyp_2 : 2 * θ ≤ A := by
    have h_le_hyp_7764 : ((2 * θ : ℝ≥0) : ℝ) ≤ (A : ℝ) := by push_cast; linarith
    exact_mod_cast h_le_hyp_7764
  have h_step_hyp_53286 : (sc.T)⁻¹ ≤ 1 / 4 := by
    calc (sc.T)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 1 / 4 := by norm_num
  have h_le_hyp_13812 : (sc.T)⁻¹ ≤ ((A - 2 * θ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sub h_deriv_norm_hyp_2]; push_cast; linarith
  have h_le_hyp_13674 : A - 2 * θ ≤ 1 := tsub_le_self.trans hH.core_arithmetic_le_lem_2526
  have h_le_hyp_13204 : ∀ α, (2 * sc.T ^ 4 * core_arithmetic_exists_lem_182 α : ℝ) ≤ 2 * sc.T ^ 10 * core_arithmetic_exists_lem_182 α := fun α =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num))
      (by norm_num)) (Nat.cast_nonneg _)
  obtain ⟨s₃, h_eq_hyp_7082, val_fld_2980⟩ := h_step_hyp_51282 (U := U - Real.log Hn - 20 * Real.log sc.T - 10 * Real.log sc.T)
    (P := convexMeasureDef_176 θ (convexMeasureDef_336 e h η lam A f)) (A - 2 * θ) core_arithmetic_exists_lem_182
    hE.polynomial_rings_exists_lem_300 (ConvexMeasureNs1330.mono (by omega) hE).tot_deg_le_lem_36 (ConvexMeasureNs848.mono (by linarith) hSup)
    (fun α => convex_measure_prop_lem_948 θ (convex_measure_prop_lem_1672 hH) α)
    (fun α => by linarith [(hqa α).2, hfl α]) h_step_hyp_25272 hz h_step_hyp_25610 h_eq_hyp_1778 (by linarith) h_le_hyp_1922 (by linarith)
    (fun α => by linarith [(hqa α).1, h_step_hyp_2330 α]) (by linarith) h_log_le_hyp_308 (by linarith)
    h_le_hyp_13812 h_le_hyp_13674 h_nat_deg_hyp_84 (fun α => ⟨h_le_hyp_9276 α, (h_step_hyp_62956 α).trans (h_le_hyp_13204 α)⟩) h_step_hyp_8598 hσ (by linarith) s₂
  have h_eq_hyp_3744 := convex_measure_eq_lem_5022 hH hθ h_deriv_norm_hyp_2
  obtain ⟨s₄, h_norm_le_hyp_32⟩ := AbelianHeightsNs16.convex_measure_eq_lem_6832 h_eq_hyp_3744 s₃
  obtain ⟨s₅, h_step_hyp_14034⟩ := AbelianHeightsNs16.mono
    (D' := D + convexMeasureDef_124 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 200 * S₁ ^ 6 * Real.log S)
    (R' := R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o' := o + 100 * h_step_hyp_30626 + 30 / t)
    (ε' := ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc)
    (by linarith) (by linarith) (by linarith) (by linarith) s₄
  refine ⟨wi, R', core_arithmetic_exists_lem_182, h_ne_zero_hyp_672, h_step_hyp_29500, s₅, ?_, ?_⟩
  · rw [h_step_hyp_14034, h_norm_le_hyp_32, h_eq_hyp_7082, hy2, hy1]
  · intro δ hδ
    have a3 := val_fld_2980 _ (hA2 _ (hA1 δ hδ))
    rw [h_step_hyp_14034, h_norm_le_hyp_32]
    generalize s₃.y = Y at a3 ⊢
    rw [h_eq_hyp_3744] at a3
    exact convex_measure_prop_lem_32 (by linarith) (by linarith) a3

end ArtinDedekindLSeries.CoreArithmeticNs2200
