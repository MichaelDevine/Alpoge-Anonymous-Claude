module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.CoreArithmetic.PolynomialRingsNs34CoreArithmetic3260
public import Proofs.ConvexMeasure.ConvexMeasureNs1120SumLe944

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34 ArtinDedekindLSeries.ConvexMeasureNs1120

theorem convex_measure_le_lem_3376 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoreArithmeticNs2996 : ℝ), 2 ≤ CoreArithmeticNs2996 → IsConvexMeasureLePred28 e N 1 CoreArithmeticNs2996 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : towerBound → Box N), MatrixLinearNs1134 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : ConvexMeasureNs2026.Data2 w.A.M k, (∀ u, D.g u = convexMeasureDef_306 (ν u)) →
      (∀ u, dist (D.z u) (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) ≤ e₀) →
      k * σ' * sumDef_196 sc.n st - sumDef_172 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z) := by
  obtain ⟨c₀, -, h_norm_lt_hyp_26⟩ := convex_measure_le_lem_1758 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g h_le_hyp_14146 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ h_le_hyp_6188 h_step_hyp_55406 J k ν hν hk
    h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_3880 hΛ h_eq_hyp_6070 Z h_step_hyp_21332 e₀ he₀ s h_exp_le_hyp_142 h_sum_hyp_34 D h_eq_hyp_986 hDz
  obtain ⟨witt_subspace_eq_zero_lem_174, hε, hb, -⟩ := h_norm_lt_hyp_26 c hc w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC lo hi hs hhi Θ h_step_hyp_55406 J σ' h_le_hyp_11510 h_eq_hyp_6070 Z h_step_hyp_21332
  obtain ⟨hsq, matrix_linear_eq_lem_5466, -, -⟩ := convex_measure_eq_zero_lem_120 e sc.n witt_subspace_eq_zero_lem_174
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_16530 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_lt_hyp_202 : 0 ≤ hi := by linarith
  have prop_fld_734 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, norm_integral_eq_of_measurable_lem (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    have h1 : ∑ u, norm_integral_eq_of_measurable_lem (D.z u) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => convex_measure_le_lem_3782 (hDz u) (hε _ (h_step_hyp_12624 u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith [mul_nonneg h_lt_hyp_202 (by linarith : (0 : ℝ) ≤ sc.T)]
  have key := convex_measure_le_of_sum_lem_26 D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (convex_measure_eq_lem_2810 (by linarith) c₁) prop_fld_734 (hε s h_exp_le_hyp_142)
    (hb s h_exp_le_hyp_142) h_lt_hyp_202 h_le_hyp_3880 hS
  rw [hsq, matrix_linear_eq_lem_5466]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg h_lt_hyp_202 (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, sub_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

theorem convex_measure_le_lem_776 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoreArithmeticNs2996 : ℝ), 2 ≤ CoreArithmeticNs2996 → IsConvexMeasureLePred28 e N 1 CoreArithmeticNs2996 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : towerBound → Box N), MatrixLinearNs1134 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : ConvexMeasureNs2026.Data2 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = convexMeasureDef_306 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = convexMeasureDef_306 v →
      dist (D.z (Fin.last k)) (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v Z)) ≤ e₀ →
      k * σ' * sumDef_196 sc.n st - sumDef_172 e sc.n st + lo * sumDef_504 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z) := by
  obtain ⟨c₀, -, h_norm_lt_hyp_26⟩ := convex_measure_le_lem_1758 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g h_le_hyp_14146 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ h_le_hyp_6188 h_step_hyp_55406 J k ν hν hk
    h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_3880 hΛ h_eq_hyp_6070 Z h_step_hyp_21332 e₀ he₀ s h_exp_le_hyp_142 h_sum_hyp_34 v core_arithmetic_eq_lem_15176 h_lt_hyp_592 artin_galois_eq_lem_4258 D h_eq_hyp_986 hDz h_step_hyp_17800 h_step_hyp_33960
  obtain ⟨witt_subspace_eq_zero_lem_174, hε, hb, h_step_hyp_45158⟩ := h_norm_lt_hyp_26 c hc w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC lo hi hs hhi Θ h_step_hyp_55406 J σ' h_le_hyp_11510 h_eq_hyp_6070 Z h_step_hyp_21332
  obtain ⟨hsq, matrix_linear_eq_lem_5466, mvpoly_poly_ideal_exists_lem_42, h_log_height_eq_hyp_10⟩ := convex_measure_eq_zero_lem_120 e sc.n witt_subspace_eq_zero_lem_174
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_16530 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_le_hyp_15048 : 0 ≤ lo := by linarith
  have h_lt_hyp_202 : 0 ≤ hi := by linarith
  have prop_fld_734 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, norm_integral_eq_of_measurable_lem (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, norm_integral_eq_of_measurable_lem (D.z u.castSucc) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => convex_measure_le_lem_3782 (hDz u) (hε _ (h_step_hyp_12624 u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := convex_measure_le_lem_3782 h_step_hyp_33960 (h_step_hyp_45158 (fun z π => e.wittSubspaceDef_454 v z (e.up π)))
    rw [Real.coe_toNNReal _ h_le_hyp_15048] at h2
    have h3 : lo * sc.T ≤ hi * sc.T := mul_le_mul_of_nonneg_right hlh (by linarith)
    linarith
  have key := convex_measure_le_of_sum_lem_26 D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (convex_measure_eq_lem_2810 (by linarith) c₁) prop_fld_734 (hε s h_exp_le_hyp_142)
    (hb s h_exp_le_hyp_142) h_lt_hyp_202 h_le_hyp_3880 hS
  rw [hsq, matrix_linear_eq_lem_5466, mvpoly_poly_ideal_exists_lem_42]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg h_lt_hyp_202 (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, sub_zero, add_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

theorem convex_measure_le_lem_1738 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoreArithmeticNs2996 : ℝ), 2 ≤ CoreArithmeticNs2996 → IsConvexMeasureLePred28 e N 1 CoreArithmeticNs2996 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3 →
    ∀ (Z : towerBound → Box N), MatrixLinearNs1134 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : ConvexMeasureNs2026.Data2 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = convexMeasureDef_306 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = ConvexMeasureNs2026.matrixDef_26 OnePoint.infty →
      dist (D.z (Fin.last k)) (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z)) ≤ e₀ →
      k * σ' * sumDef_196 sc.n st + hi * sumDef_564 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z) := by
  obtain ⟨c₀, -, h_norm_lt_hyp_26⟩ := convex_measure_le_lem_1758 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g h_le_hyp_14146 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ h_le_hyp_6188 h_step_hyp_55406 J k ν hν hk
    h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_3880 hΛ h_eq_hyp_6070 Z h_step_hyp_21332 e₀ he₀ s h_exp_le_hyp_142 h_sum_hyp_34 D h_eq_hyp_986 hDz h_step_hyp_17800 h_step_hyp_33960
  obtain ⟨witt_subspace_eq_zero_lem_174, hε, hb, h_step_hyp_45158⟩ := h_norm_lt_hyp_26 c hc w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC lo hi hs hhi Θ h_step_hyp_55406 J σ' h_le_hyp_11510 h_eq_hyp_6070 Z h_step_hyp_21332
  obtain ⟨hsq, matrix_linear_eq_lem_5466, mvpoly_poly_ideal_exists_lem_42, h_log_height_eq_hyp_10⟩ := convex_measure_eq_zero_lem_120 e sc.n witt_subspace_eq_zero_lem_174
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_16530 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_le_hyp_15048 : 0 ≤ lo := by linarith
  have h_lt_hyp_202 : 0 ≤ hi := by linarith
  have prop_fld_734 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hS : ∑ u, norm_integral_eq_of_measurable_lem (D.z u) ≤ k * (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) + (e₀ + hi * sc.T) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, norm_integral_eq_of_measurable_lem (D.z u.castSucc) ≤ ∑ _u : Fin k, (e₀ + σ' * (sc.T ^ (c₁ + 1))⁻¹) :=
      Finset.sum_le_sum fun u _ => convex_measure_le_lem_3782 (hDz u) (hε _ (h_step_hyp_12624 u))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 := convex_measure_le_lem_3782 h_step_hyp_33960 (h_step_hyp_45158 (fun z x => z (IsZmodEqPred30 e x)))
    rw [Real.coe_toNNReal _ h_lt_hyp_202] at h2
    have h3 : hi * sc.T ≤ hi * sc.T := mul_le_mul_of_nonneg_right le_rfl (by linarith)
    linarith
  have key := convex_measure_le_of_sum_lem_26 D s _ (Nat.cast_nonneg k) he₀ σ'.2 hT (convex_measure_eq_lem_2810 (by linarith) c₁) prop_fld_734 (hε s h_exp_le_hyp_142)
    (hb s h_exp_le_hyp_142) h_lt_hyp_202 h_le_hyp_3880 hS
  rw [hsq, h_log_height_eq_hyp_10]
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k)) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg h_lt_hyp_202 (Real.sqrt_nonneg _))
      (Nat.cast_nonneg _)))
  have hE : (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      ((k : ℝ) + 1) * e₀ * ((c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ)) := by ring
  have hD : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k)) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  rw [hD, hE]
  refine le_trans ?_ key
  simp only [mul_zero, add_zero, zero_sub]
  rw [add_assoc]
  exact neg_le_neg (le_add_of_nonneg_left hX)

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440
