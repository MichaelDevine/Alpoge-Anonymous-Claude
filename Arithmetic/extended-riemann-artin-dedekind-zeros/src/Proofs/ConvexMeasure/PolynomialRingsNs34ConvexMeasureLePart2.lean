module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1720SqrtLe60
public import Proofs.ConvexMeasure.ConvexMeasureNs1312ConvexMeasureNe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart4
public import Proofs.ConvexMeasure.ConvexMeasureNs1182Sum38
public import Proofs.ConvexMeasure.ConvexMeasureNs1856ConvexMeasure144
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq
public import Proofs.CoreArithmetic.CoreArithmeticNs480CoreArithmeticLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1856IntegralLe142
public import Proofs.CoreArithmetic.ConvexMeasureNs1856CoreArithmeticLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200

namespace ConvexMeasureNs404

theorem convex_measure_le_lem_2788 {M P m Θ T F ε y2 s2 : ℝ} (prop_fld_1538 : 0 ≤ M) (hP : P ≤ M) (hm0 : 0 ≤ m)
    (hT : 2 ≤ T) (h_step_hyp_29554 : M ≤ T) (prop_fld_734 : ε ≤ 1) (hF0 : 0 ≤ F) (hsq : s2 ≤ M * m)
    (hy2 : y2 ≤ s2 + P * m + ε) (h_le_hyp_11044 : F ^ 2 ≤ M * Θ) (h_le_hyp_9538 : F ^ 2 ≤ M * (T / 100))
    (h_mem_hyp_3830 : M = 0 ∨ (1 ≤ M ∧ m * 0.69 + 1 ≤ Θ ∧ m * 0.69 + 1 ≤ T / 100)) :
    1 ≤ M ^ 2 * Θ + 1 ∧ M * F ≤ M ^ 2 * Θ + 1 ∧ F + 1 ≤ 2 * (M ^ 2 * Θ + 1) ∧ F ≤ T ∧
      y2 ≤ 4 * (M ^ 2 * Θ + 1) ∧ y2 ≤ T ^ 2 := by
  have val_fld_2864 : 0 ≤ T := by linarith
  have val_fld_1524 : 4 ≤ T ^ 2 := by nlinarith
  have h_step_hyp_1450 : P * m ≤ M * m := mul_le_mul_of_nonneg_right hP hm0
  have h_le_hyp_2092 : 0 ≤ M * m := mul_nonneg prop_fld_1538 hm0
  rcases h_mem_hyp_3830 with hM | ⟨hM1, h_step_hyp_24050, hTm⟩
  · subst hM
    have val_fld_2760 : F ^ 2 ≤ 0 := by simpa using h_le_hyp_11044
    have h_step_hyp_10432 : F = 0 := by nlinarith [sq_nonneg F]
    subst h_step_hyp_10432
    refine ⟨by simp, by simp, by norm_num, val_fld_2864, ?_, ?_⟩
    · simp at hsq h_step_hyp_1450; linarith
    · simp at hsq h_step_hyp_1450; linarith
  · have h_le_hyp_10286 : 1 ≤ Θ := by linarith [mul_nonneg hm0 (by norm_num : (0 : ℝ) ≤ 0.69)]
    have h_le_hyp_6660 : 0 ≤ Θ := by linarith
    have h_le_hyp_14318 : 1 ≤ M * Θ := one_le_mul_of_one_le_of_one_le hM1 h_le_hyp_10286
    have h_le_hyp_6800 : M ≤ M * M := le_mul_of_one_le_left prop_fld_1538 hM1
    have h_le_hyp_13374 : M * Θ ≤ M ^  2 * Θ := by
      rw [pow_two]; exact mul_le_mul_of_nonneg_right h_le_hyp_6800 h_le_hyp_6660
    have h_le_hyp_13978 : 0 ≤ M * Θ := by linarith
    have h_le_hyp_6994 : F ≤ M * Θ := by
      have h2 : F ^ 2 ≤ (M *    Θ) ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ hF0 h_le_hyp_13978 two_ne_zero).1 h2
    have h_step_hyp_27126 : F ≤ T := by
      have h2 : F ^ 2 ≤ T ^     2 := by
        have := mul_le_mul_of_nonneg_right h_step_hyp_29554 (by linarith : (0 : ℝ) ≤ T / 100)
        nlinarith
      exact (pow_le_pow_iff_left₀ hF0 val_fld_2864 two_ne_zero).1 h2
    have val_fld_1900 : M * F ≤ M ^ 2 * Θ := by
      calc M * F ≤ M * (M *     Θ) := mul_le_mul_of_nonneg_left h_le_hyp_6994 prop_fld_1538
        _ = M ^ 2 * Θ := by     ring
    have h_step_hyp_27176 : M * (m * 0.69) ≤ M * Θ := mul_le_mul_of_nonneg_left (by linarith) prop_fld_1538
    have h_le_hyp_6510 : M * m ≤ T *  m := mul_le_mul_of_nonneg_right h_step_hyp_29554 hm0
    have h_step_hyp_51916 : T * (m * 0.69) ≤ T * (T / 100) := mul_le_mul_of_nonneg_left (by linarith) val_fld_2864
    refine ⟨by linarith, by     linarith, by linarith, h_step_hyp_27126, ?_, ?_⟩
    · nlinarith
    · nlinarith

end ConvexMeasureNs404

private theorem convex_measure_prop_lem_756 {c c' : ℕ} (hcc : c ≤ c') {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (hT : (100 : ℝ) ≤ sc.T)
    (h_mem_hyp_3552 : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl h_step_hyp_49496 σ : Type} [Fintype σ] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : ConvexMeasureNs1776 c' sc g e st m l L q₀ N Q H) :
    ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have h_mem_hyp_1064 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ val_fld_5822 hcc
  have h_step_hyp_61750 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ h_mem_hyp_3552 hcc
  refine { h with convex_measure_le_lem_1188 := fun α => ?_, prop_fld_278 := fun α => ?_, prop_fld_720 := fun α => ?_, val_fld_5682 := fun π => ?_ }
  · have h1 := h.convex_measure_le_lem_1188 α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.prop_fld_278 α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.prop_fld_720 α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.val_fld_5682 π
    have hH : 0 ≤ H := le_trans zero_le_one h.convex_measure_eq_zero_lem_708
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

set_option maxHeartbeats 800000 in
theorem convex_measure_le_lem_3156 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, PolynomialRingsNs52.IsInjNeZeroPred ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) → ∀ Z : towerBound → Box N, MatrixLinearNs1134 Z →
      norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v) N).Y Z) ^ 2 ≤
        sumDef_196 sc.n st - 2 * sumDef_172 e sc.n st / (k * σ') +
          2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
          c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) + (sc.T ^ c₁)⁻¹ := by
  obtain ⟨artinGaloisDef_92, hB⟩ := ConvexMeasureNs1720.convex_measure_le_lem_2392 hS (2 * c₁ + 60)
  obtain ⟨cS, h_step_hyp_57186⟩ := convex_measure_le_lem_4048 hS (2 * c₁ + 60)
  obtain ⟨cN, hN⟩ := ConvexMeasureNs1856.convex_measure_le_lem_2180 hS (2 * c₁ + 60)
  obtain ⟨matrixDef_284, hR⟩ := ConvexMeasureNs1856.convex_measure_le_lem_334 hS (2 * c₁ + 60)
  refine ⟨artinGaloisDef_92 + cS + cN + matrixDef_284 + 4000000 * (cN + 1) + 2 * cN + 160000 + 4000000, ?_⟩
  intro c hc w sc g h_step_hyp_6722 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hsupp hhi h_exp_hyp_76 J k ν hν hk h_mem_hyp_2636
    h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_4526 hΛ R hR1 h_le_hyp_668 s hs h_exp_le_hyp_142 Θ hΘ Z IsConvexMeasureExistsPred82
  obtain ⟨B', h_step_hyp_62732⟩ := ConvexMeasureNs1856.convex_measure_eq_lem_610 Q Z IsConvexMeasureExistsPred82
  have val_fld_6406 : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hC.prime.two_le) hC.artin_galois_le_lem_2970
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ (σ' : ℝ) := by exact_mod_cast hσ1
  have matrix_linear_exists_lem_1318 : (0 : ℝ≥0) < σ' := lt_of_lt_of_le one_pos hσ1
  have h_le_hyp_3136 : (1 : ℝ) ≤ lo := le_trans core_arithmetic_eq_lem_1284 h_le_hyp_11510
  have hε0 : 0 ≤ (sc.T ^ (2 * c₁ + 60))⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have prop_fld_734 : (sc.T ^ (2 * c₁ + 60))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  obtain ⟨hsq, matrix_linear_eq_lem_5466, hPl, h_log_hyp_64⟩ := ConvexMeasureNs1856.card_le_lem_382 (by omega : 1 ≤ c) hC hsupp h_le_hyp_3136 hhi
  have h₀ : ∀ v, dist ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v) N).Y Z ⊞₂
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ (sc.T ^ (2 * c₁ + 60))⁻¹ := fun v =>
    hB c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H hC J (ν v) (h_step_hyp_12624 v) B' Z h_step_hyp_62732
  have hρ : sc.G ^ 5 ≤ (R : ℝ) / (σ' : ℝ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith [mul_comm (σ' : ℝ) (sc.G ^ 5)]
  have hrange := fun v => hR c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H hC J (ν v) (h_step_hyp_12624 v) _ hρ
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := h_step_hyp_57186 c (by omega) w sc g h_step_hyp_6722 hG e st m l L q₀ N Q H hC lo hi hsupp hhi h_exp_hyp_76 J ν hν hk h_mem_hyp_2636 h_step_hyp_12624 σ'
    hσ1 h_le_hyp_11510 h_le_hyp_4526 hΛ R hR1 h_le_hyp_668 s hs h_exp_le_hyp_142 B' Z h_step_hyp_62732
  have hK := ConvexMeasureNs1482.convex_measure_prop_of_inj_lem_36 (by omega : 0 < k) hν hs matrix_linear_exists_lem_1318 (R := R)
    (fun v => IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v))
    (fun v => matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v) N)
    (fun V : Box Q × Box N => IsZmodZmodEqPred20 V.1 V.2) convex_measure_eq_lem_6780 (e₀ := (sc.T ^ (2 * c₁ + 60))⁻¹)
    (e₁ := (sc.T ^ (2 * c₁ + 60))⁻¹ + 100 * Fintype.card σ * √(∑ α, Real.log (Q α)) / σ')
    (o := (sc.T ^ (2 * c₁ + 60))⁻¹) hε0 hε0
    (fun v => (hrange v).1) (fun v => (hrange v).2) (B := B') (X := Z) h_step_hyp_62732 h₀ polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_eq_hyp_84 := ConvexMeasureNs1856.log_sum_eq_lem_34 w B' Z h_step_hyp_62732
  set F : ℝ := √(∑ α, Real.log (Q α)) with h_step_hyp_33128
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') = F := by
    rw [h_step_hyp_33128, ← h_eq_hyp_84, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
  have hK' : dist ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y
        (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
      ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v) N).Y Z ⊞₂
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤
      100 * ((sc.T ^ (2 * c₁ + 60))⁻¹ + √((sc.T ^ (2 * c₁ + 60))⁻¹ + 100 * Fintype.card σ * F / σ') +
        √(((sc.T ^ (2 * c₁ + 60))⁻¹ + (sc.T ^ (2 * c₁ + 60))⁻¹ + 1 / σ') * (F + 1)) +
        (sc.T ^ (2 * c₁ + 60))⁻¹ + 1 / σ') := by
    have hK2 := hK
    rw [h_ne_zero_hyp_980] at hK2
    exact hK2
  have h_le_hyp_2026 : cN ≤ c := by omega
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_le_hyp_14072 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := h_step_hyp_6722.2.2.2.1
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T :=
    one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ h_le_hyp_14072) hβ) h_le_hyp_14072
  have h_mem_hyp_2608 : (0 : ℝ) ≤ sc.Y := by
    have h1 := h_step_hyp_6722.2.2.2.2.1
    have h2 := sc.combinatorics_graph_le_lem_1604
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := pow_nonneg (by linarith) _
    linarith
  have h_log_le_hyp_542 : (g.β * sc.T) ^ cN ≤ sc.G := le_trans (pow_le_pow_right₀ h_le_hyp_5008 h_le_hyp_2026) hG
  have h_le_hyp_8582 : ((σ' : ℝ) * sc.G * sc.T) ^ cN ≤ sc.ω.Λ := by
    have val_fld_2938 : (1 : ℝ) ≤ sc.G := le_trans (one_le_pow₀ h_le_hyp_5008) hG
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le core_arithmetic_eq_lem_1284 val_fld_2938) h_le_hyp_14072
    exact le_trans (pow_le_pow_right₀ h1 h_le_hyp_2026) hΛ
  obtain ⟨hy1, hy2⟩ := hN cN le_rfl w sc g (AnalyticZeroFree.ConvexMeasureNs326.mono h_le_hyp_2026 h_step_hyp_6722) h_log_le_hyp_542 e st m l L q₀ N Q H
    (convex_measure_prop_lem_756 h_le_hyp_2026 h_le_hyp_13692 h_le_hyp_5008 h_mem_hyp_2608 hC) lo hi hsupp hhi h_exp_hyp_76 J ν hν hk h_mem_hyp_2636 h_step_hyp_12624 σ'
    hσ1 h_le_hyp_11510 h_le_hyp_4526 h_le_hyp_8582 R hR1 h_le_hyp_668 s hs h_exp_le_hyp_142 B' Z h_step_hyp_62732
  generalize hX : (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v) N).Y Z = wittSubspaceDef_1026
    at hK' ⊢
  generalize hY : (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y
    (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) = absDef_186 at hK' hy1 hy2
  generalize h_step_hyp_38824 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B' = mvpolyPolyMvpolyDef_246 at hK'
  have h_eq_hyp_6180 : norm_integral_eq_of_measurable_lem wittSubspaceDef_1026 ≤ norm_integral_eq_of_measurable_lem absDef_186 + dist (absDef_186 ⊞₂ mvpolyPolyMvpolyDef_246) (wittSubspaceDef_1026 ⊞₂ mvpolyPolyMvpolyDef_246) := by
    have h1 : norm_integral_eq_of_measurable_lem wittSubspaceDef_1026 = dist mvpolyPolyMvpolyDef_246 (wittSubspaceDef_1026 ⊞₂ mvpolyPolyMvpolyDef_246) := by rw [convex_measure_eq_lem_5090, convex_measure_le_lem_3588]
    have h2 : norm_integral_eq_of_measurable_lem absDef_186 = dist mvpolyPolyMvpolyDef_246 (absDef_186 ⊞₂ mvpolyPolyMvpolyDef_246) := by rw [convex_measure_eq_lem_5090, convex_measure_le_lem_3588]
    rw [h1, h2]
    exact dist_triangle _ _ _
  have h_step_hyp_29554 : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_inf_place_finrank_hyp : ∑ α, Real.log (Q α) ≤ Fintype.card σ * Θ := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => hΘ α
      _ = Fintype.card σ * Θ := by simp
  have h_sum_hyp_202 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_fld_2 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have h_log_eq_hyp_6 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_step_hyp_63116 : F ^ 2 = ∑ α, Real.log (Q α) := by rw [← h_ne_zero_hyp_980]; exact h_eq_hyp_84
  have h_mem_hyp_3830 : (Fintype.card σ : ℝ) = 0 ∨ (1 ≤ (Fintype.card σ : ℝ) ∧ (m : ℝ) * 0.69 + 1 ≤ Θ ∧
      (m : ℝ) * 0.69 + 1 ≤ sc.T / 100) := by
    rcases isEmpty_or_nonempty σ with h_zmod_eq_hyp_50 | ⟨⟨α₀⟩⟩
    · left
      have := h_zmod_eq_hyp_50
      simp
    · right
      have h_log_lt_hyp_42 : (m : ℝ) * 0.69 ≤ (m : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left h_log_eq_hyp_6.le hm0
      exact ⟨by exact_mod_cast Fintype.card_pos_iff.2 ⟨α₀⟩, by linarith [(h_log_hyp_64 α₀).trans (hΘ α₀)],
        by linarith [(h_log_hyp_64 α₀).trans (hC.log_fld_2 α₀)]⟩
  obtain ⟨E, h_step_hyp_46612⟩ : ∃ E : ℝ, E = (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) / (σ' : ℝ) :=
    ⟨_, rfl⟩
  rw [← h_step_hyp_46612] at hy1 hy2
  have h_step_hyp_4904 : 0 ≤ E := by rw [h_step_hyp_46612]; positivity
  have h_step_hyp_32506 : 1 ≤ √(σ' : ℝ) := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(σ' : ℝ) := Real.sqrt_le_sqrt core_arithmetic_eq_lem_1284
  have h_step_hyp_19012 : √(σ' : ℝ) ≤ σ' := by
    have h := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ σ')
    calc √(σ' : ℝ) = √(σ' : ℝ) * 1 := (mul_one _).symm
      _ ≤ √(σ' : ℝ) * √(σ' : ℝ) := mul_le_mul_of_nonneg_left h_step_hyp_32506 (Real.sqrt_nonneg _)
      _ = σ' := h
  have hmn : (m : ℝ) ≤ sc.n := by exact_mod_cast hC.depth
  have hP0 : 0 ≤ 2 * (Fintype.card Pl : ℝ) * (hi ^ 2 * Real.log 2) :=
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by norm_num)))
  have h1 : 2 * (Fintype.card Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hmn hP0]
  have h_eq_hyp_1426 : ((4000000 * (cN + 1) + 2 * cN + 160000 : ℕ) : ℝ) ≤ c := by
    exact_mod_cast (by omega : 4000000 * (cN + 1) + 2 * cN + 160000 ≤ c)
  push_cast at h_eq_hyp_1426
  have h_step_hyp_12686 : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
  rcases h_mem_hyp_3830 with prop_fld_1538 | ⟨hM1, h_step_hyp_24050, hTm⟩
  · have val_fld_2760 : F ^ 2 ≤ 0 := by rw [h_step_hyp_63116]; rw [prop_fld_1538] at h_inf_place_finrank_hyp; linarith
    have h_step_hyp_10432 : F = 0 := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm val_fld_2760 (sq_nonneg F))
    have h_card_le_hyp_428 : (Fintype.card Pl : ℝ) = 0 := le_antisymm (hPl.trans prop_fld_1538.le) (Nat.cast_nonneg _)
    have h_le_hyp_7788 : sumDef_196 sc.n st ≤ 0 := by rw [prop_fld_1538] at hsq; linarith
    have h_le_hyp_13580 : 0 ≤ 2 * sumDef_172 e sc.n st / (k * σ') := div_nonneg (by linarith) (by positivity)
    have val_fld_2826 : E ≤ cN / √(σ' : ℝ) := by
      have h0 : (0 : ℝ) ^ 2 * ((m   : ℝ) + 1) + 1 = 1 := by ring
      rw [h_step_hyp_46612, prop_fld_1538, h0, mul_one]
      exact div_le_div_of_nonneg_left h_step_hyp_12686 (by linarith) h_step_hyp_19012
    have h_step_hyp_8982 : sumDef_196 sc.n st - 2 * sumDef_172 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m     * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ≤ 0 := by
      have hz : 2 * (Fintype.card   Pl : ℝ) * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 = 0 := by
        rw [h_card_le_hyp_428]; ring
      rw [hz, add_zero, sub_nonpos]
      exact h_le_hyp_7788.trans h_le_hyp_13580
    have hfin := CoreArithmeticNs480.core_arithmetic_le_lem_6830    (x := norm_integral_eq_of_measurable_lem wittSubspaceDef_1026) (y := norm_integral_eq_of_measurable_lem absDef_186) (E := E)
      (P₀ := sumDef_196 sc.n st - 2 *  sumDef_172 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m     * hi ^ 2 * Real.log 2 / (k * σ') ^ 2)
      (M := Fintype.card σ) (F :=   F) (t := σ') (T := sc.T)
      (ε := (sc.T ^ (2 * c₁ + 60))⁻¹) (c₁ := c₁) (c₂ := 2 * c₁ + 60)
      val_fld_6406 le_rfl rfl core_arithmetic_eq_lem_1284 (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) prop_fld_1538 h_step_hyp_10432 h_step_hyp_8982 h_step_hyp_4904
      (by linarith [hy1]) (by linarith [h_eq_hyp_6180, hK'])
    have h2 : (2 * cN + 160000 :    ℝ) / √(σ' : ℝ) ≤ c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      have h0 : (0 : ℝ) ^ 2 * Θ     + 1 = 1 := by ring
      rw [prop_fld_1538, h0, mul_one]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h3 : (2 * cN + 160000 :    ℝ) / √(σ' : ℝ) = 2 * (cN / √(σ' : ℝ)) + 160000 / √(σ' : ℝ) := by ring
    linarith [hfin, h1, val_fld_2826, h2, h3]
  · obtain ⟨α₀⟩ : Nonempty σ :=
      Fintype.card_pos_iff.1 (by exact_mod_cast (by linarith : (0 : ℝ) < Fintype.card σ))
    have hN1 : (1 : ℝ) ≤ N α₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α₀))
    have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
    have h_le_hyp_13766 : sc.T ^ c ≤ (Q α₀ : ℝ) :=
      le_trans (le_mul_of_one_le_left (pow_nonneg val_fld_2864.le _) hN1) (hC.prop_fld_278 α₀)
    have h_log_height_hyp_12 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) val_fld_6406
    have h_finrank_le_hyp : (c : ℝ) * Real.log sc.T ≤ Real.log (Q α₀) := by
      rw [← Real.log_pow]; exact Real.log_le_log (pow_pos val_fld_2864 _) h_le_hyp_13766
    have h_card_hyp_30 : (c : ℝ) ≤ sc.T / 69 := by
      have h1 := hC.log_fld_2 α₀
      have h2 : (c : ℝ) * 0.69 ≤ (c : ℝ) * Real.log sc.T :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith
    have h_le_hyp_2486 : (cN : ℝ) ≤ sc.T / 69 := le_trans (by exact_mod_cast h_le_hyp_2026) h_card_hyp_30
    have h_le_hyp_13140 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    have h_le_hyp_9580 : (m : ℝ) + 1 ≤ sc.T := by linarith
    have h_le_hyp_6660 : 0 ≤ Θ := by linarith
    have h_ne_zero_hyp_1368 : 0 ≤ (Fintype.card σ : ℝ) ^ 2 * Θ + 1 := by
      have := mul_nonneg (sq_nonneg (Fintype.card σ : ℝ)) h_le_hyp_6660
      linarith
    have h_card_le_hyp_78 : (Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1 ≤ 2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) := by
      have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (Fintype.card σ : ℝ))
      linarith
    have val_fld_1674 : E ≤ 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      rw [h_step_hyp_46612]
      calc (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) / σ'
          ≤ (cN : ℝ) * (2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / σ' := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left h_card_le_hyp_78 h_step_hyp_12686
        _ ≤ (cN : ℝ) * (2 * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) :=
            div_le_div_of_nonneg_left (mul_nonneg h_step_hyp_12686 (by linarith)) (by linarith) h_step_hyp_19012
        _ = 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by ring
    have val_fld_2138 : E ≤ 2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) :=
      val_fld_1674.trans (div_le_self (mul_nonneg (mul_nonneg (by norm_num) h_step_hyp_12686) h_ne_zero_hyp_1368) h_step_hyp_32506)
    obtain ⟨hA1, val_fld_1900, val_fld_1424, h_le_hyp_9538, hyA, hyT⟩ := ConvexMeasureNs404.convex_measure_le_lem_2788 (y2 := norm_integral_eq_of_measurable_lem absDef_186 ^ 2 - E) h_le_hyp_13140 hPl hm0
      val_fld_6406 h_step_hyp_29554 prop_fld_734 hF0 hsq (by linarith [hy2]) (h_step_hyp_63116 ▸ h_inf_place_finrank_hyp) (h_step_hyp_63116 ▸ h_sum_hyp_202) (Or.inr ⟨hM1, h_step_hyp_24050, hTm⟩)
    have h_le_hyp_7238 : E ≤ sc.T ^ 4 / 23 := by
      have h_le_hyp_6800 : (Fintype.card σ : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ h_le_hyp_13140 h_step_hyp_29554 2
      have h_le_hyp_8126 : (Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1 ≤ sc.T ^ 2 * sc.T + 1 := by
        have := mul_le_mul h_le_hyp_6800 h_le_hyp_9580 (by positivity) (by positivity)
        linarith
      have val_fld_2596 : E ≤ (cN : ℝ) * ((Fintype.card σ : ℝ) ^ 2 * ((m : ℝ) + 1) + 1) := by
        rw [h_step_hyp_46612]; exact div_le_self (by positivity) core_arithmetic_eq_lem_1284
      have h5 := mul_le_mul h_le_hyp_2486 h_le_hyp_8126 (by positivity) (by linarith)
      have val_fld_1524 : sc.T ^ 1 ≤ sc.T ^ 4 := pow_le_pow_right₀ h_le_hyp_14072 (by norm_num)
      rw [pow_one] at val_fld_1524
      linarith [pow_nonneg val_fld_2864.le 4]
    have h_le_hyp_3992 : norm_integral_eq_of_measurable_lem absDef_186 ≤ sc.T ^ 2 := by
      have h_le_hyp_5664 : (4 : ℝ) ≤ sc.T ^ 2 := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ sc.T ^ 2 := pow_le_pow_left₀ (by norm_num) val_fld_6406 2
      have h_step_hyp_26376 := mul_le_mul_of_nonneg_right h_le_hyp_5664 (sq_nonneg sc.T)
      have h4 : norm_integral_eq_of_measurable_lem absDef_186 ^ 2 ≤ (sc.T ^ 2) ^ 2 := by linarith [hyT, h_le_hyp_7238]
      exact (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (by positivity) two_ne_zero).1 h4
    have hK1 : (1 : ℝ) ≤ (cN : ℝ) + 1 := by linarith
    have h_step_hyp_46682 : (Fintype.card σ : ℝ) ^ 2 * Θ + 1 ≤ ((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) :=
      le_mul_of_one_le_left h_ne_zero_hyp_1368 hK1
    have hfin := CoreArithmeticNs480.core_arithmetic_le_lem_1756 (x := norm_integral_eq_of_measurable_lem wittSubspaceDef_1026) (y := norm_integral_eq_of_measurable_lem absDef_186)
      (P₀ := sumDef_196 sc.n st - 2 * sumDef_172 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 + E)
      (A := ((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) (F := F) (M := Fintype.card σ)
      (t := σ') (T := sc.T) (ε := (sc.T ^ (2 * c₁ + 60))⁻¹) (c₁ := c₁) (c₂ := 2 * c₁ + 60)
      val_fld_6406 le_rfl rfl core_arithmetic_eq_lem_1284 h_le_hyp_13140 hF0 (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) (by linarith) (by linarith) (by linarith) h_le_hyp_9538
      (by linarith [hy1]) (by linarith [hyA, val_fld_2138, mul_nonneg h_step_hyp_12686 h_ne_zero_hyp_1368]) h_le_hyp_3992 (by linarith [h_eq_hyp_6180, hK'])
    have h2 : (4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) ≤
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      have := mul_le_mul_of_nonneg_right (show 4000000 * ((cN : ℝ) + 1) + 2 * cN ≤ c by linarith) h_ne_zero_hyp_1368
      linarith
    have h3 : (4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) =
        4000000 * (((cN : ℝ) + 1) * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1)) / √(σ' : ℝ) +
        2 * cN * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / √(σ' : ℝ) := by ring
    linarith [hfin, h1, val_fld_1674, h2, h3]

end ArtinDedekindLSeries.PolynomialRingsNs34
