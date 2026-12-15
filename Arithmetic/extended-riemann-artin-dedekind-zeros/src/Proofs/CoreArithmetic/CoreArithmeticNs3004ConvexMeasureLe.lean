module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ConvexMeasureNs1720SqrtLe60
public import Proofs.ConvexMeasure.ConvexMeasureNs1312ConvexMeasureNe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart4
public import Proofs.ConvexMeasure.ConvexMeasureNs1856ConvexMeasure144
public import Proofs.ConvexMeasure.ConvexMeasureNs1856IntegralLe142

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3004

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

private theorem convex_measure_le_lem_1632 {T M F t ε : ℝ} (hT : 2 ≤ T) (hε : ε = ((T ^ 20)⁻¹) ^ 2)
    (h_step_hyp_29554 : M ≤ T) (hF0 : 0 ≤ F) (h_le_hyp_9538 : F ≤ T) (ht : T ^ 40 ≤ t) :
    100 * (ε + √(ε + 100 * M * F / t) + √((ε + ε + 1 / t) * (F + 1)) + ε + 1 / t) ≤ 1 / T := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have h_step_hyp_41014 : (2 : ℝ) ^ 18 ≤ T ^ 18 := pow_le_pow_left₀ (by norm_num) hT 18
  have hu : T ^ 2 * 2 ^ 18 ≤ T ^ 20 := by
    have : T ^ 20 = T ^ 2 * T ^ 18 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left h_step_hyp_41014 (by positivity)
  have hu0 : 0 < T ^ 20 := by positivity
  set s : ℝ := (T ^ 20)⁻¹ with h_step_hyp_2560
  have hs0 : 0 < s := inv_pos.2 hu0
  have artin_galois_eq_lem_9628 : s * T ^ 20 = 1 := inv_mul_cancel₀ hu0.ne'
  have hu1 : 1 ≤ T ^ 20 := one_le_pow₀ val_fld_5822
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ hu1
  have h_le_hyp_8090 : s ^ 2 ≤ T * s := by nlinarith
  have matrix_linear_exists_lem_1318 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1t : 1 / t ≤ s ^ 2 := by
    have h_eq_hyp_5498 : T ^ 40 = (T ^ 20) ^ 2 := by ring
    rw [h_step_hyp_2560, inv_pow, ← h_eq_hyp_5498, one_div]
    exact inv_anti₀ (by positivity) ht
  have h_step_hyp_4056 : 0 ≤ 1 / t := by positivity
  have val_fld_1900 : M * F ≤ T ^ 2 := by
    have := mul_le_mul h_step_hyp_29554 h_le_hyp_9538 hF0 (by linarith)
    nlinarith
  have hA : ε + 100 * M * F / t ≤ (11 * T * s) ^ 2 := by
    have e1 : 100 * M * F / t = 100 * (M * F) * (1 / t) := by ring
    have e2 : 100 * (M * F) * (1 / t) ≤ 100 * T ^ 2 * s ^ 2 := by
      have := mul_le_mul val_fld_1900 h1t h_step_hyp_4056 (by positivity)
      nlinarith
    have matrix_linear_eq_lem_9940 : s ^ 2 ≤ T ^ 2 * s ^ 2 := le_mul_of_one_le_left (sq_nonneg s) (by nlinarith)
    rw [e1, hε]
    nlinarith [e2, matrix_linear_eq_lem_9940]
  have hB : (ε + ε + 1 / t) * (F + 1) ≤ (3 * T * s) ^ 2 := by
    have e1 : ε + ε + 1 / t ≤ 3 * s ^ 2 := by rw [hε]; linarith
    have e2 : F + 1 ≤ 2 * T := by linarith
    have := mul_le_mul e1 e2 (by linarith) (by positivity)
    nlinarith
  have hA' : √(ε + 100 * M * F / t) ≤ 11 * T * s :=
    (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (by positivity))
  have hB' : √((ε + ε + 1 / t) * (F + 1)) ≤ 3 * T * s :=
    (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_sq (by positivity))
  have hfin : 1700 * T * s ≤ 1 / T := by
    rw [le_div_iff₀ val_fld_2864]
    have : 1700 * T ^ 2 * s ≤ T ^ 20 * s := mul_le_mul_of_nonneg_right (by nlinarith) hs0.le
    nlinarith
  linarith [hε, hA', hB', hfin, h1t, h_le_hyp_8090]

theorem core_arithmetic_le_lem_3722 (hS : IsExpGaloisExistsPred) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PolynomialRingsNs34.ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo' hi' : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') → hi' ≤ 19 / 10 * lo' → lo' ≤ hi' →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ v, (|ν v| : ℝ) ≤ H) →
    ∀ (t : ℝ≥0), sc.T ^ c ≤ (t : ℝ) → (t : ℝ) ≤ lo' → 4 * hi' ≤ k * t → ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (t : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, IsInjNeZeroPred ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
      norm_integral_eq_of_measurable_lem ((polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) t R fun v => PolynomialRingsNs34.matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v) N).Y Z) ≤
        norm_integral_eq_of_measurable_lem ((polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) t R fun v => PolynomialRingsNs34.IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y
          fun o => IsZmodZmodEqPred20 (B' o) (Z o)) + ConvexMeasureNs1482.tendstoDef sc 4 := by
  obtain ⟨artinGaloisDef_92, hB⟩ := PolynomialRingsNs34.ConvexMeasureNs1720.convex_measure_le_lem_2392 hS 40
  obtain ⟨cS, h_step_hyp_57186⟩ := PolynomialRingsNs34.convex_measure_le_lem_4048 hS 40
  obtain ⟨matrixDef_284, hR⟩ := PolynomialRingsNs34.ConvexMeasureNs1856.convex_measure_le_lem_334 hS 40
  refine ⟨artinGaloisDef_92 + cS + matrixDef_284 + 40, ?_⟩
  intro c hc w sc g h_step_hyp_6722 hG σ Pl h_step_hyp_49496 _ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo' hi' hsupp hhi h_exp_hyp_76 J k ν hν hk
    h_mem_hyp_2636 h_step_hyp_12624 t h_tendsto_hyp_58 h_le_hyp_8578 core_arithmetic_eq_lem_17526 hΛ R hR1 h_le_hyp_668 s hs h_exp_le_hyp_142 B' Z h_step_hyp_62732
  have val_fld_6406 : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hC.prime.two_le) hC.artin_galois_le_lem_2970
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_mem_hyp_1064 : sc.T ^ 40 ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_le_hyp_4318 : sc.T ^ 40 ≤ (t : ℝ) := h_mem_hyp_1064.trans h_tendsto_hyp_58
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ (t : ℝ) := (one_le_pow₀ val_fld_5822).trans h_le_hyp_4318
  have h_val_eq_hyp_8 : (1 : ℝ≥0) ≤ t := by exact_mod_cast core_arithmetic_eq_lem_1284
  have matrix_linear_exists_lem_1318 : (0 : ℝ≥0) < t := lt_of_lt_of_le one_pos h_val_eq_hyp_8
  set ε : ℝ := (sc.T ^ 40)⁻¹ with h_step_hyp_16728
  have hε0 : 0 ≤ ε := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [mul_comm (t : ℝ) (sc.G ^ 5)]
  have hrange := fun v => hR c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H hC J (ν v) (h_step_hyp_12624 v) _ hρ
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := h_step_hyp_57186 c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H hC lo' hi' hsupp hhi h_exp_hyp_76 J ν hν hk h_mem_hyp_2636 h_step_hyp_12624 t
    h_val_eq_hyp_8 h_le_hyp_8578 core_arithmetic_eq_lem_17526 hΛ R hR1 h_le_hyp_668 s hs h_exp_le_hyp_142 B' Z h_step_hyp_62732
  have h₀ : ∀ v, dist ((PolynomialRingsNs34.IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ((PolynomialRingsNs34.matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v) N).Y Z ⊞₂
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ ε := fun v =>
    hB c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H hC J (ν v) (h_step_hyp_12624 v) B' Z h_step_hyp_62732
  have hK := ConvexMeasureNs1482.convex_measure_prop_of_inj_lem_36 (by omega : 0 < k) hν hs matrix_linear_exists_lem_1318 (R := R)
    (fun v => PolynomialRingsNs34.IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v))
    (fun v => PolynomialRingsNs34.matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v) N)
    (fun V : Box Q × Box N => IsZmodZmodEqPred20 V.1 V.2) PolynomialRingsNs34.convex_measure_eq_lem_6780 (e₀ := ε)
    (e₁ := ε + 100 * Fintype.card σ * √(∑ α, Real.log (Q α)) / t)
    (o := ε) hε0 hε0 (fun v => (hrange v).1) (fun v => (hrange v).2) (B := B') (X := Z) h_step_hyp_62732 h₀ polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_eq_hyp_84 := PolynomialRingsNs34.ConvexMeasureNs1856.log_sum_eq_lem_34 w B' Z h_step_hyp_62732
  have hF0 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') := convex_measure_eq_zero_lem_728 _
  have hsq : √(∑ α, Real.log (Q α)) = norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') := by
    rw [← h_eq_hyp_84, Real.sqrt_sq hF0]
  rw [hsq] at hK
  have h_step_hyp_29554 : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_sum_hyp_202 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_fld_2 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have h_le_hyp_9538 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ sc.T := by
    have h2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ^ 2 ≤ sc.T ^ 2 := by
      rw [h_eq_hyp_84]
      have := mul_le_mul_of_nonneg_right h_step_hyp_29554 (by linarith : (0 : ℝ) ≤ sc.T / 100)
      nlinarith
    exact (pow_le_pow_iff_left₀ hF0 (by linarith) two_ne_zero).1 h2
  have h_eq_hyp_3802 := convex_measure_le_lem_1632 (ε := ε) val_fld_6406 (by rw [h_step_hyp_16728]; ring) h_step_hyp_29554 hF0 h_le_hyp_9538 h_le_hyp_4318
  generalize (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) t R fun v => PolynomialRingsNs34.matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v) N).Y Z = wittSubspaceDef_1026
    at hK ⊢
  generalize (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) t R fun v => PolynomialRingsNs34.IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y
    (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) = absDef_186 at hK ⊢
  generalize IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B' = mvpolyPolyMvpolyDef_246 at hK h_eq_hyp_3802
  have h_eq_hyp_6180 : norm_integral_eq_of_measurable_lem wittSubspaceDef_1026 ≤ norm_integral_eq_of_measurable_lem absDef_186 + dist (absDef_186 ⊞₂ mvpolyPolyMvpolyDef_246) (wittSubspaceDef_1026 ⊞₂ mvpolyPolyMvpolyDef_246) := by
    have h1 : norm_integral_eq_of_measurable_lem wittSubspaceDef_1026 = dist mvpolyPolyMvpolyDef_246 (wittSubspaceDef_1026 ⊞₂ mvpolyPolyMvpolyDef_246) := by rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5090, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_le_lem_3588]
    have h2 : norm_integral_eq_of_measurable_lem absDef_186 = dist mvpolyPolyMvpolyDef_246 (absDef_186 ⊞₂ mvpolyPolyMvpolyDef_246) := by rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5090, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_le_lem_3588]
    rw [h1, h2]
    exact dist_triangle _ _ _
  have h_sum_hyp_8 : 1 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3004
