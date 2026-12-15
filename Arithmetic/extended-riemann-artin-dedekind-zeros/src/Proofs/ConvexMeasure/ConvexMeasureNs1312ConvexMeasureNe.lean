module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1312ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1312ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1312ArtinGaloisNot
public import Proofs.ConvexMeasure.ConvexMeasureNs1312ConvexMeasureSurj

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem convex_measure_ne_zero_lem_160 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Unit Empty σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, PolynomialRingsNs52.IsInjNeZeroPred ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
      tensorLiouvilleDef_126 ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y
               (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ (sc.T ^ c₁)⁻¹ + 50 * √(∑ α, Real.log (Q α)) / σ' := by
  obtain ⟨coreArithmeticDef_1054, hW⟩ := convex_measure_ne_zero_lem_188 hS (c₁ + 2)
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := exp_prime_le_lem hS (c₁ + 1)
  refine ⟨max coreArithmeticDef_1054 mvpoly_poly_coeff_le_lem_92, fun c hc w sc g hR hG σ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hst hhi h_exp_hyp_76 J k ν hν hk h_mem_hyp_2636 h_step_hyp_12624 σ' hσ h_le_hyp_11510 h_le_hyp_4526 hΛ R hR1 h_le_hyp_668 s hs h_exp_le_hyp_142 B' Z h_step_hyp_11636 => ?_⟩
  have hP := hW c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hCS lo hi hst hhi h_exp_hyp_76 J ν hν hk h_mem_hyp_2636 h_step_hyp_12624 σ' hσ h_le_hyp_11510 h_le_hyp_4526 hΛ R hR1 h_le_hyp_668 s hs h_exp_le_hyp_142 B' Z h_step_hyp_11636
  have hcard : (Fintype.card σ : ℝ) ≤ 2 := by
    have h2 : Fintype.card σ = 2 := by
      rw [← Fintype.card_congr e]
      simp
    rw [h2]
    norm_num
  have val_fld_6406 : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hCS.prime.two_le) hCS.artin_galois_le_lem_2970
  have val_fld_2864 : 0 < sc.T := by linarith
  have hδ : 0 ≤ ((sc.T ^ (c₁ + 2))⁻¹ + 40 / (σ' : ℝ)) * √(∑ α, Real.log (Q α)) := by positivity
  have h1 := hC c (le_of_max_le_right hc) w sc g hR hG m l L q₀ N Q hCS.prime hCS.artin_galois_le_lem_2970 hCS.contNormDef
    hCS.log_exp_le_lem_162 hCS.depth hCS.convex_measure_le_lem_1188 hCS.prop_fld_278 hCS.log_fld_2 hCS.prop_fld_720 hcard B' Z h_step_hyp_11636 _ _ hδ hP
  refine h1.trans ?_
  have hθ : √(∑ α, Real.log (Q α)) ≤ sc.T := by
    have hs1 : ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hCS.log_fld_2 α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs1
    have det_eq_lem_132 : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 := by nlinarith
    calc √(∑ α, Real.log (Q α)) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt det_eq_lem_132
      _ = sc.T := Real.sqrt_sq val_fld_2864.le
  set a := (sc.T ^ c₁)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have e1 : (sc.T ^ (c₁ + 1))⁻¹ = a * sc.T⁻¹ := by rw [pow_succ, mul_inv]
  have e2 : (sc.T ^ (c₁ + 2))⁻¹ = a * sc.T⁻¹ * sc.T⁻¹ := by
    rw [show c₁ + 2 = c₁ + 1 + 1 by ring, pow_succ, pow_succ, mul_inv, mul_inv]
  rw [e1, e2]
  have hTi : sc.T⁻¹ * 2 ≤ 1 := by rw [inv_mul_le_iff₀ val_fld_2864]; linarith
  have hx : a * sc.T⁻¹ * sc.T⁻¹ * √(∑ α, Real.log (Q α)) ≤ a * sc.T⁻¹ := by
    calc a * sc.T⁻¹ * sc.T⁻¹ * √(∑ α, Real.log (Q α)) ≤ a * sc.T⁻¹ * sc.T⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_left hθ (by positivity)
      _ = a * sc.T⁻¹ := by field_simp
  have h_le_hyp_11494 : (0 : ℝ) < σ' := by
    have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ
    linarith
  have hy : 40 / (σ' : ℝ) * √(∑ α, Real.log (Q α)) ≤ 50 * √(∑ α, Real.log (Q α)) / σ' := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ h_le_hyp_11494.le
    nlinarith [Real.sqrt_nonneg (∑ α, Real.log (Q α))]
  have h_step_hyp_34306 := mul_le_mul_of_nonneg_left hTi ha0.le
  nlinarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1312

namespace ArtinDedekindLSeries.PolynomialRingsNs34

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem convex_measure_le_lem_4048 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, PolynomialRingsNs52.IsInjNeZeroPred ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
      tensorLiouvilleDef_126 ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v => IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y
               (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤
        (sc.T ^ c₁)⁻¹ + 100 * Fintype.card σ * √(∑ α, Real.log (Q α)) / σ' := by
  obtain ⟨cS, hSp⟩ := ConvexMeasureNs1312.convex_measure_le_lem_178 hS (c₁ + 1)
  obtain ⟨mvpoly_poly_eq_lem_1628, hPl⟩ := ConvexMeasureNs1312.convex_measure_ne_zero_lem_160 hS (c₁ + 1)
  refine ⟨max cS mvpoly_poly_eq_lem_1628, fun c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hst hhi h_exp_hyp_76 J k ν hν hk h_mem_hyp_2636 h_step_hyp_12624 σ' hσ h_le_hyp_11510 h_le_hyp_4526 hΛ R hR1 h_le_hyp_668 s hs h_exp_le_hyp_142 B' Z h_step_hyp_11636 => ?_⟩
  refine (hSp c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hCS lo hi hst hhi h_exp_hyp_76 J ν hν hk h_mem_hyp_2636 h_step_hyp_12624 σ' hσ h_le_hyp_11510 h_le_hyp_4526 hΛ R hR1 h_le_hyp_668 s hs h_exp_le_hyp_142 B' Z h_step_hyp_11636).trans ?_
  refine (add_le_add (add_le_add (Finset.sum_le_sum fun π _ =>
    hPl c (le_of_max_le_right hc) w sc g hR hG ConvexMeasureNs1312.abelianHeightsDef_530 (fun i => st (ConvexMeasureNs1312.injDef_22 e π i)) m l
      L q₀ (fun i => N (ConvexMeasureNs1312.injDef_22 e π i)) (fun i => Q (ConvexMeasureNs1312.injDef_22 e π i)) H
      (ConvexMeasureNs1312.convex_measure_eq_lem_2518 e hCS π) lo hi (fun _ j μ h => hst _ j μ h) hhi h_exp_hyp_76
      (fun i => J (ConvexMeasureNs1312.injDef_22 e π i)) ν hν hk h_mem_hyp_2636 h_step_hyp_12624 σ' hσ h_le_hyp_11510 h_le_hyp_4526 hΛ R hR1 h_le_hyp_668 s hs h_exp_le_hyp_142 _ _
      (ConvexMeasureNs1312.matrix_linear_eq_lem_14012 e h_step_hyp_11636 π)) le_rfl) le_rfl).trans ?_
  have val_fld_6406 : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hCS.prime.two_le) hCS.artin_galois_le_lem_2970
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_11494 : (0 : ℝ) < σ' := by
    have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ
    linarith
  have diff_on_diff_exists_lem_8 : ∀ α, 0 ≤ Real.log (Q α) := fun α =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q α)))
  set θ := √(∑ α, Real.log (Q α)) with h_step_hyp_38700
  have hθπ : ∀ π, √(∑ i, Real.log (Q (ConvexMeasureNs1312.injDef_22 e π i))) ≤ θ := fun π => by
    apply Real.sqrt_le_sqrt
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun α => Real.log (Q α))
      (Finset.subset_univ (Finset.univ.map ⟨_, ConvexMeasureNs1312.inj_eq_lem_270 e π⟩)) fun α _ _ => diff_on_diff_exists_lem_8 α
    rw [Finset.sum_map] at h
    simpa using h
  have hsum : ∑ π, ((sc.T ^ (c₁ + 1))⁻¹ + 50 * √(∑ i, Real.log (Q (ConvexMeasureNs1312.injDef_22 e π i))) / (σ' : ℝ)) ≤
      Fintype.card Pl * ((sc.T ^ (c₁ + 1))⁻¹ + 50 * θ / σ') := by
    calc _ ≤ ∑ h_step_hyp_26946 : Pl, ((sc.T ^ (c₁ + 1))⁻¹ + 50 * θ / (σ' : ℝ)) := Finset.sum_le_sum fun π _ => by
            gcongr
            exact hθπ π
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine le_trans (add_le_add (add_le_add hsum le_rfl) le_rfl) ?_
  have h_eq_hyp_352 : (Fintype.card Pl : ℝ) * 2 + Fintype.card h_step_hyp_49496 = Fintype.card σ := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast h
  have h_step_hyp_59844 : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hCS.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_card_le_hyp_294 : (0 : ℝ) ≤ Fintype.card h_step_hyp_49496 := Nat.cast_nonneg _
  set a := (sc.T ^ c₁)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have e1 : (sc.T ^ (c₁ + 1))⁻¹ = a * sc.T⁻¹ := by rw [pow_succ, mul_inv]
  rw [e1]
  have h_step_hyp_50318 : ((Fintype.card Pl : ℝ) + 1) * sc.T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one val_fld_2864]
    linarith
  set u := θ / (σ' : ℝ) with hu
  have hu0 : 0 ≤ u := by positivity
  have d1 : 50 * θ / (σ' : ℝ) = 50 * u := by rw [hu, mul_div_assoc]
  have d2 : 60 * (Fintype.card σ : ℝ) * θ / σ' = 60 * Fintype.card σ * u := by rw [hu, mul_div_assoc]
  have d3 : 100 * (Fintype.card σ : ℝ) * θ / σ' = 100 * Fintype.card σ * u := by rw [hu, mul_div_assoc]
  rw [d1, d2, d3]
  have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_left h_step_hyp_50318 ha0.le
  have linear_recurrence_eq_lem_500 : (Fintype.card Pl : ℝ) * 2 * u ≤ Fintype.card σ * u :=
    mul_le_mul_of_nonneg_right (by linarith) hu0
  nlinarith

end ArtinDedekindLSeries.PolynomialRingsNs34
