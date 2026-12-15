module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.CoreArithmetic.PolynomialRingsNs34CoreArithmetic3260
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart4
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs966ConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs966ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs966ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs966IntegralLe154
public import Proofs.ConvexMeasure.ConvexMeasureNs966Extend2
public import Proofs.ConvexMeasure.ConvexMeasureNs2100ConvexMeasure756
public import Proofs.CoreArithmetic.CoreArithmeticNs3672MatrixLinearLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExistsPart7

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs966

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

set_option maxHeartbeats 800000 in
theorem coreArithmeticDef_992 (hS : IsExpGaloisExistsPred) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoreArithmeticNs2996 : ℝ), 2 ≤ CoreArithmeticNs2996 → IsConvexMeasureLePred28 e N 1 CoreArithmeticNs2996 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
      sc.n * Real.log sc.Y ≤ Θ → Real.log H ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0 ∧ ν u ≠ 1) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : towerBound → Box N), MatrixLinearNs1134 Z →
    ∀ D : ConvexMeasureNs2026.Data2 w.A.M k, (∀ u, D.g u = convexMeasureDef_306 (ν u)) → (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      ∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, CoreArithmeticNs28 ℓ D.matrixLinearDef_38 v q ≤
        Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := convex_measure_le_lem_2718 hS 1
  obtain ⟨mvpoly_poly_eq_lem_1628, hP⟩ := convex_measure_le_lem_2336 hS 1
  obtain ⟨artinGaloisDef_324, hI⟩ := convex_measure_le_lem_1022 hS 1
  obtain ⟨cF, hF⟩ := convex_measure_le_lem_1528 hS
  refine ⟨mvpoly_poly_coeff_le_lem_92 + mvpoly_poly_eq_lem_1628 + artinGaloisDef_324 + cF + (cF + 2) + 300 * (100 * (mvpoly_poly_eq_lem_1628 + artinGaloisDef_324 + 1)) + 10, fun c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ _ e st
    m l L q₀ N Q _ _ H h_closed_hyp_32 lo hi hsupp h_step_hyp_60428 hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ hm hQ h_le_hyp_15186 hH h_mem_hyp_3552 J k ν hν prop_fld_1940 h_mem_hyp_2636 h_step_hyp_12624 h_ne_zero_hyp_1974 σ' hσ1 h_le_hyp_11510 h_step_hyp_15642
    hΛ Z IsConvexMeasureExistsPred82 D h_eq_hyp_986 h_le_hyp_866 hDz ℓ q => ?_⟩
  classical
  obtain ⟨h_le_hyp_13692, h_le_hyp_5008, h_mem_hyp_2608, h_le_hyp_2356, hn, h_le_hyp_4612⟩ := ConvexMeasureNs2100.matrix_linear_eq_lem_6056 (by omega) hR hσ1 h_mem_hyp_3552 h_le_hyp_15186 hΛ
  have h_step_hyp_13540 : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc' =>
    le_trans (pow_le_pow_right₀ h_le_hyp_5008 hc') hG
  have h_step_hyp_5052 : ∀ c' : ℕ, c' ≤ c → ConvexMeasureNs1776 c' sc g e st m l L q₀ N Q H := fun c' hc' =>
    ConvexMeasureNs2100.convex_measure_prop_lem_756 hc' h_le_hyp_13692 h_le_hyp_5008 h_mem_hyp_2608 h_closed_hyp_32
  have h_le_hyp_14146 : ∀ c' : ℕ, c' ≤ c → ConvexMeasureNs326 c' sc g := fun c' hc' => ConvexMeasureNs326.mono hc' hR
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_hyp_13692
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hM1 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) := by exact_mod_cast Fintype.card_pos
  have h_step_hyp_16530 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by norm_num) prop_fld_1940)
  have h_le_hyp_12786 : (σ' : ℝ) ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (σ' : ℝ) = (σ' : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le h_step_hyp_16530 (by norm_num)
  have h_le_hyp_15048 : (0 : ℝ) < lo := lt_of_lt_of_le zero_lt_one (le_trans h_step_hyp_16530 h_le_hyp_11510)
  have h_lt_hyp_202 : 0 ≤ hi := le_trans h_le_hyp_15048.le hlh
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_1782 : (1 : ℝ) ≤ H := h_closed_hyp_32.convex_measure_eq_zero_lem_708
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((100 * (mvpoly_poly_eq_lem_1628 + artinGaloisDef_324 + 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ, Φ = Θ ^ (cF + 2) := ⟨_, rfl⟩
  have h_le_hyp_1900 : Θ ^ 2 ≤ Φ := by rw [hΦ]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have h_eq_hyp_8538 : Θ ^ cF ≤ Φ := by rw [hΦ]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have h_le_hyp_5982 : (0 : ℝ) ≤ Θ ^ cF := pow_nonneg h_le_hyp_6660 _
  have hKP : 16 * (mvpoly_poly_eq_lem_1628 : ℝ) + 3 ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg artinGaloisDef_324 : (0 : ℝ) ≤ artinGaloisDef_324)]
  have hKI : 16 * (artinGaloisDef_324 : ℝ) + 3 ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg mvpoly_poly_eq_lem_1628 : (0 : ℝ) ≤ mvpoly_poly_eq_lem_1628)]
  have h_le_hyp_9632 : (100 : ℝ) ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg mvpoly_poly_eq_lem_1628 : (0 : ℝ) ≤ mvpoly_poly_eq_lem_1628),
    (Nat.cast_nonneg artinGaloisDef_324 : (0 : ℝ) ≤ artinGaloisDef_324)]
  have h_eq_hyp_5802 : CoreArithmeticNs3672.Std k σ' lo hi (Fintype.card σ) Θ sc.T (√(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996))
      ((σ' : ℝ) ^ ((3 : ℝ) / 2)) Φ K :=
    ⟨schemes_curves_mem_lem_272, h_step_hyp_16530, h_le_hyp_12786, hM1, h_le_hyp_2356, h_le_hyp_13692, h_le_hyp_1900, h_le_hyp_15048, hlh, h_step_hyp_15642, Real.sqrt_nonneg _, h_le_hyp_9632⟩
  obtain ⟨err, h_step_hyp_57810⟩ : ∃ err : ℝ, err = K * Φ * Fintype.card σ *
      CoreArithmeticNs3672.matrix_linear_le_of_matrix_lem_2 k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := ⟨_, rfl⟩
  have h_lt_hyp_1542 := CoreArithmeticNs3672.core_arithmetic_le_lem_380 h_eq_hyp_5802
  have h_step_hyp_51018 : 0 ≤ err := by
    rw [h_step_hyp_57810]; exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) h_lt_hyp_1542
  obtain ⟨hS0, hSn⟩ := card_le_lem_832 sc.n st h_le_hyp_15048 hsupp h_step_hyp_60428 h_closed_hyp_32.le_one
  have h_step_hyp_24688 : sumDef_196 sc.n st ≤ Fintype.card σ * Θ :=
    le_trans hSn (mul_le_mul_of_nonneg_left hn (by linarith))
  have h_step_hyp_38442 : -(Fintype.card σ * Θ * hi) ≤ sumDef_172 e sc.n st := by
    have h1 := card_le_lem_288 e sc.n st h_le_hyp_15048 h_lt_hyp_202 hsupp h_closed_hyp_32.le_one
    have h2 : (Fintype.card σ : ℝ) * sc.n * hi ≤ Fintype.card σ * Θ * hi :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by linarith)) h_lt_hyp_202
    linarith
  obtain ⟨h_step_hyp_19222, h_ne_zero_hyp_2054, h_ideal_norm_ideal_le_hyp_8⟩ := sum_le_lem_1112 e sc.n st
  have he₀ : (0 : ℝ) ≤ 2 + (σ' : ℝ) / sc.T ^ 2 := by positivity
  have h_le_hyp_13904 : (2 : ℝ) ≤ 2 + (σ' : ℝ) / sc.T ^ 2 := le_add_of_nonneg_right (by positivity)
  have h_step_hyp_32258 : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      norm_integral_eq_of_measurable_lem ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) ^ 2 ≤ sumDef_196 sc.n st + sc.T⁻¹ := by
    intro u hu
    have h := (hC mvpoly_poly_coeff_le_lem_92 le_rfl w sc g (h_le_hyp_14146 mvpoly_poly_coeff_le_lem_92 (by omega)) (h_step_hyp_13540 mvpoly_poly_coeff_le_lem_92 (by omega)) e st m l L q₀ N Q H
      (h_step_hyp_5052 mvpoly_poly_coeff_le_lem_92 (by omega)) J u hu).2.1 Z IsConvexMeasureExistsPred82
    rw [pow_one] at h
    linarith [(abs_le.1 h).2]
  obtain ⟨B₀, hB₀⟩ := convex_measure_eq_lem_1522 IsConvexMeasureExistsPred82
  have htop : B₀.top w.A.toConvexMeasureNs210 = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z := hB₀.top
  have h_ne_zero_hyp_118 : ∀ α, Real.log (N α) ≤ Real.log (Q α) := by
    intro α
    have h1 := h_closed_hyp_32.prop_fld_278 α
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ val_fld_5822
    have val_fld_4070 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    exact Real.log_le_log val_fld_4070 (le_trans (le_mul_of_one_le_right val_fld_4070.le h2) h1)
  have hlc : Real.log (Fintype.card (CoreArithmeticNs2200.Box N)) ≤ Fintype.card σ * Θ :=
    ConvexMeasureNs2100.log_card_le_lem_104 N fun α => (h_ne_zero_hyp_118 α).trans (hQ α)
  have h_log_hyp_102 : Real.log (Fintype.card (CoreArithmeticNs2200.Box N)) ≤ sc.T ^ 2 := by
    have h1 := ConvexMeasureNs2100.log_card_le_lem_104 (Θ := sc.T / 100) N fun α => (h_ne_zero_hyp_118 α).trans (h_closed_hyp_32.log_fld_2 α)
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T :=
      le_trans h_closed_hyp_32.card_le (by
        calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
          _ = sc.T := Real.rpow_one _)
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ sc.T / 100)
    linarith [sq_nonneg sc.T]
  have h_step_hyp_2642 : norm_integral_eq_of_measurable_lem (B₀.top w.A.toConvexMeasureNs210) ^ 2 ≤ Real.log (Fintype.card (CoreArithmeticNs2200.Box N)) := by
    have h := log_card_le_lem_222 w B₀ Z hB₀ IsConvexMeasureExistsPred82 id
    rw [htop]; exact h
  have h_step_hyp_33072 : norm_integral_eq_of_measurable_lem (B₀.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) ^ 2 ≤ Fintype.card σ * Θ := by
    rw [convex_measure_eq_zero_lem_150]; exact h_step_hyp_2642.trans hlc
  have h_step_hyp_57530 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z)) ^ 2 ≤ Fintype.card σ * Θ :=
    (log_card_le_lem_222 w B₀ Z hB₀ IsConvexMeasureExistsPred82 (fun b x => b (IsZmodEqPred30 e x))).trans hlc
  have h_step_hyp_31862 : ∀ v : ℤ, norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v Z)) ^ 2 ≤ Fintype.card σ * Θ := fun v =>
    (log_card_le_lem_222 w B₀ Z hB₀ IsConvexMeasureExistsPred82 (fun b π => e.wittSubspaceDef_454 v b (e.up π))).trans hlc
  obtain ⟨R₁, hR₁⟩ := convex_measure_le_lem_3868 w (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z))
  obtain ⟨R₂, hR₂⟩ := convex_measure_le_lem_3868 w (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e ((0 : ℕ) : ℤ) Z))
  obtain ⟨R₃, h_le_hyp_12424⟩ := convex_measure_le_lem_3868 w (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e ((1 : ℕ) : ℤ) Z))
  obtain ⟨R, h_eq_hyp_7114⟩ : ∃ R : ℕ, R = R₁ + R₂ + R₃ := ⟨_, rfl⟩
  have h_step_hyp_37684 : dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z)))
      (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z)) ≤ 2 := by
    rw [dist_comm]; exact hR₁ R (by omega)
  have hxd : ∀ v : Fin 2, dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e ((v : ℕ) : ℤ) Z)))
      (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e ((v : ℕ) : ℤ) Z)) ≤ 2 := by
    intro v
    rw [dist_comm]
    fin_cases v
    · exact hR₂ R (by omega)
    · exact h_le_hyp_12424 R (by omega)
  have h_eq_hyp_626 : (ConvexMeasureNs2026.matrixDef_26 (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by
    simp [ConvexMeasureNs2026.matrixDef_26, Matrix.det_fin_two]
  have h_step_hyp_60678 : ∀ u, D.g u 0 0 * ConvexMeasureNs2026.matrixDef_26 (OnePoint.infty : OnePoint ℚ) 0 1 ≠
      D.g u 0 1 * ConvexMeasureNs2026.matrixDef_26 (OnePoint.infty : OnePoint ℚ) 0 0 := by
    intro u; rw [h_eq_hyp_986 u]; simp [ConvexMeasureNs2026.matrixDef_26, convexMeasureDef_306]
  obtain ⟨h_step_hyp_7600, hgi, hzi, h_integrable_hyp_56, h_step_hyp_22532, h_step_hyp_7002, h_mem_hyp_2112⟩ := extend_2 D (ConvexMeasureNs2026.matrixDef_26 OnePoint.infty) h_eq_hyp_626 h_step_hyp_60678
    (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z))) R (ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _)
  have schemes_curves_eq_lem_3492 : ∀ v : Fin 2, ∃ D' : ConvexMeasureNs2026.Data2 w.A.M (k + 1), (∀ u : Fin k, D'.g u.castSucc = D.g u) ∧
      (∀ u : Fin k, D'.z u.castSucc = D.z u) ∧ (∀ u : Fin k, D'.R u.castSucc = D.R u) ∧
      D'.g (Fin.last k) = convexMeasureDef_306 ((v : ℕ) : ℤ) ∧
      D'.z (Fin.last k) = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e ((v : ℕ) : ℤ) Z)) ∧
      D'.R (Fin.last k) = R := by
    intro v
    refine extend_2 D (convexMeasureDef_306 ((v : ℕ) : ℤ)) (by simp [convexMeasureDef_306, Matrix.det_fin_two]) ?_ _ R (ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _)
    intro u
    rw [h_eq_hyp_986 u]
    have h0 := (h_ne_zero_hyp_1974 u).1
    have h1 := (h_ne_zero_hyp_1974 u).2
    fin_cases v <;> simp [convexMeasureDef_306] <;> first | exact_mod_cast h0 | exact_mod_cast h1 |
                   (intro h; exact h0 (by exact_mod_cast h.symm)) | (intro h; exact h1 (by exact_mod_cast h.symm))
  choose CoreArithmeticNs1746 h_step_hyp_15664 witt_subspace_prop_lem_538 h_supp_mem_hyp_58 hgl h_log_height_finrank_le_hyp h_step_hyp_27298 using schemes_curves_eq_lem_3492
  have h_step_hyp_18944 : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
  have hz : ∀ u, (k : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (D.z u) ^ 2 ≤ (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * sumDef_196 sc.n st) + err := by
    intro u
    have core_arithmetic_mem_lem_832 := h_step_hyp_32258 (ν u) (h_step_hyp_12624 u)
    have hnz : norm_integral_eq_of_measurable_lem (D.z u) ≤ (σ' : ℝ) * norm_integral_eq_of_measurable_lem ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) +
        (2 + (σ' : ℝ) / sc.T ^ 2) := by
      have h1 := ConvexMeasureNs2100.convex_measure_le_lem_2176 w (D.z u) (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z)
      rw [convex_measure_eq_lem_6884] at h1
      linarith [hDz u]
    rw [h_step_hyp_57810]
    exact CoreArithmeticNs3672.core_arithmetic_le_lem_5876 h_eq_hyp_5802 hS0 h_step_hyp_24688 (convex_measure_eq_zero_lem_728 _) core_arithmetic_mem_lem_832 (convex_measure_eq_zero_lem_728 _) hnz
  have mvpoly_poly_ideal_exists_lem_42 := hF cF le_rfl w sc g (h_le_hyp_14146 cF (by omega)) (h_step_hyp_13540 cF (by omega)) e st m l L q₀ N Q H (h_step_hyp_5052 cF (by omega))
    lo hi hsupp h_step_hyp_60428 hlh Θ hm hQ h_le_hyp_15186 h_mem_hyp_3552 J ν hν prop_fld_1940 h_mem_hyp_2636 h_step_hyp_12624 (fun u => (h_ne_zero_hyp_1974 u).1) σ' hσ1 h_le_hyp_11510 h_step_hyp_15642
    (h_le_hyp_4612 cF (by omega)) Z IsConvexMeasureExistsPred82 D h_eq_hyp_986 h_le_hyp_866 hDz (0, 1) h_step_hyp_18944
  have hh : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 ≤ (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * sumDef_196 sc.n st) -
      2 * k * ((σ' : ℝ) * sumDef_172 e sc.n st) + err := by
    rw [h_step_hyp_57810]; exact CoreArithmeticNs3672.core_arithmetic_le_lem_2200 h_eq_hyp_5802 h_le_hyp_5982 h_eq_hyp_8538 mvpoly_poly_ideal_exists_lem_42
  have hδ : 2 * norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ≤ err := by
    rw [h_step_hyp_57810]; exact CoreArithmeticNs3672.core_arithmetic_le_lem_4492 h_eq_hyp_5802 hS0 h_step_hyp_24688 h_step_hyp_38442 h_le_hyp_5982 h_eq_hyp_8538 (convex_measure_eq_zero_lem_728 _) mvpoly_poly_ideal_exists_lem_42
  have hinf : (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * sumDef_196 sc.n st) + 2 * k * hi * ((σ' : ℝ) * sumDef_564 e sc.n st) - err ≤
      norm_integral_eq_of_measurable_lem (h_step_hyp_7600.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 := by
    have h_eq_hyp_8154 := hI artinGaloisDef_324 le_rfl w sc g (h_le_hyp_14146 artinGaloisDef_324 (by omega)) (h_step_hyp_13540 artinGaloisDef_324 (by omega)) e st m l L q₀ N Q H
      (h_step_hyp_5052 artinGaloisDef_324 (by omega)) lo hi hsupp h_step_hyp_60428 hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ hm hQ J ν hν prop_fld_1940 h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_step_hyp_15642
      (h_le_hyp_4612 artinGaloisDef_324 (by omega)) Z IsConvexMeasureExistsPred82 (2 + (σ' : ℝ) / sc.T ^ 2) he₀ 0 (by simp; linarith) (fun u h => (h_ne_zero_hyp_1974 u).1 h.symm)
      h_step_hyp_7600 (fun u => (hgi u).trans (h_eq_hyp_986 u)) (fun u => by rw [hzi u]; exact hDz u) h_step_hyp_22532
      (by rw [h_step_hyp_7002]; exact h_step_hyp_37684.trans h_le_hyp_13904)
    rw [pow_one, Int.cast_zero] at h_eq_hyp_8154
    have submodule_le_lem_172 := ConvexMeasureNs2100.convex_measure_le_lem_1440 w (h_step_hyp_7600.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1))
      ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) 0 N).Y Z) (a := k * σ') (by positivity)
    have h_log_height_eq_hyp_10 := CoreArithmeticNs3672.core_arithmetic_le_lem_3366 h_eq_hyp_5802 artinGaloisDef_324 (Nat.cast_nonneg _) hKI (h_step_hyp_32258 0 (by simp; linarith)) submodule_le_lem_172 h_eq_hyp_8154
    rw [h_step_hyp_57810]; linarith
  have h_eq_hyp_322 : ∀ v s : ℤ, (v = 0 ∨ v = 1) → (s = 0 ∨ s = 1) → s ≠ v → ∀ h_step_hyp_12666 : ConvexMeasureNs2026.Data2 w.A.M (k + 1),
      (∀ u : Fin k, h_step_hyp_12666.g u.castSucc = D.g u) → (∀ u : Fin k, h_step_hyp_12666.z u.castSucc = D.z u) →
      h_step_hyp_12666.g (Fin.last k) = convexMeasureDef_306 v →
      dist (h_step_hyp_12666.z (Fin.last k)) (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v Z)) ≤ 2 →
      (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * sumDef_196 sc.n st) - 2 * k * ((σ' : ℝ) * sumDef_172 e sc.n st) +
        2 * k * lo * ((σ' : ℝ) * sumDef_504 e sc.n st) - err ≤ norm_integral_eq_of_measurable_lem (h_step_hyp_12666.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 := by
    intro v s h_step_hyp_37898 h_step_hyp_26216 artin_galois_eq_lem_4258 h_step_hyp_12666 matrix_linear_mem_lem_2216 deriv_card_coeff_prop_lem h_ne_zero_hyp_698 h_val_hyp_38
    have h_sum_hyp_34 : ∀ u, s ≠ ν u := fun u h => by
      rcases h_step_hyp_26216 with h0 | h0
      · exact (h_ne_zero_hyp_1974 u).1 (h.symm.trans h0)
      · exact (h_ne_zero_hyp_1974 u).2 (h.symm.trans h0)
    have h_lt_hyp_592 : ∀ u, ν u ≠ v := fun u h => by
      rcases h_step_hyp_37898 with h0 | h0
      · exact (h_ne_zero_hyp_1974 u).1 (h.trans h0)
      · exact (h_ne_zero_hyp_1974 u).2 (h.trans h0)
    have h_exp_le_hyp_142 : (|s| : ℝ) ≤ H := by
      rcases h_step_hyp_26216 with h0 | h0 <;> subst h0 <;> simp <;> linarith
    have h_card_le_hyp_150 := hP mvpoly_poly_eq_lem_1628 le_rfl w sc g (h_le_hyp_14146 mvpoly_poly_eq_lem_1628 (by omega)) (h_step_hyp_13540 mvpoly_poly_eq_lem_1628 (by omega)) e st m l L q₀ N Q H
      (h_step_hyp_5052 mvpoly_poly_eq_lem_1628 (by omega)) lo hi hsupp h_step_hyp_60428 hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ hm hQ J ν hν prop_fld_1940 h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_step_hyp_15642
      (h_le_hyp_4612 mvpoly_poly_eq_lem_1628 (by omega)) Z IsConvexMeasureExistsPred82 (2 + (σ' : ℝ) / sc.T ^ 2) he₀ s h_exp_le_hyp_142 h_sum_hyp_34 v h_step_hyp_37898 h_lt_hyp_592 artin_galois_eq_lem_4258 h_step_hyp_12666
      (fun u => (matrix_linear_mem_lem_2216 u).trans (h_eq_hyp_986 u)) (fun u => by rw [deriv_card_coeff_prop_lem u]; exact hDz u) h_ne_zero_hyp_698 (h_val_hyp_38.trans h_le_hyp_13904)
    rw [pow_one] at h_card_le_hyp_150
    have submodule_le_lem_172 := ConvexMeasureNs2100.convex_measure_le_lem_1440 w (h_step_hyp_12666.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1))
      ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z) (a := k * σ') (by positivity)
    have h_log_height_eq_hyp_10 := CoreArithmeticNs3672.core_arithmetic_le_lem_3366 h_eq_hyp_5802 mvpoly_poly_eq_lem_1628 (Nat.cast_nonneg _) hKP (h_step_hyp_32258 s h_exp_le_hyp_142) submodule_le_lem_172
      (wittSubspaceDef_534 := -sumDef_172 e sc.n st + lo * sumDef_504 e sc.n st) (by linarith)
    have hps : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have hfeq : norm_integral_eq_of_measurable_lem (h_step_hyp_12666.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) = norm_integral_eq_of_measurable_lem (h_step_hyp_12666.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) := by
      rw [h_step_hyp_12666.matrixLinearDef_38.convex_measure_eq_lem_5304 hps, h_step_hyp_12666.matrixLinearDef_38.convex_measure_eq_lem_5304 h_step_hyp_18944]
    rw [← hfeq, h_step_hyp_57810]; linarith
  have core_arithmetic_eq_lem_15176 : ∀ v : Fin 2, (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * sumDef_196 sc.n st) - 2 * k * ((σ' : ℝ) * sumDef_172 e sc.n st) +
      2 * k * lo * ((σ' : ℝ) * sumDef_504 e sc.n st) - err ≤ norm_integral_eq_of_measurable_lem ((CoreArithmeticNs1746 v).matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 := by
    intro v
    fin_cases v
    · exact h_eq_hyp_322 _ 1 (Or.inl rfl) (Or.inr rfl) (by decide) (CoreArithmeticNs1746 0) (h_step_hyp_15664 0) (witt_subspace_prop_lem_538 0) (hgl 0)
        (by rw [h_log_height_finrank_le_hyp 0]; exact hxd 0)
    · exact h_eq_hyp_322 _ 0 (Or.inr rfl) (Or.inl rfl) (by decide) (CoreArithmeticNs1746 1) (h_step_hyp_15664 1) (witt_subspace_prop_lem_538 1) (hgl 1)
        (by rw [h_log_height_finrank_le_hyp 1]; exact hxd 1)
  have h_step_hyp_4470 : ∀ u : Fin k, -((σ' : ℝ) * ((∑ α, IsPrimeSumIntegralNeZeroPred sc.n (st α)) + sc.T⁻¹)) -
      (2 + (σ' : ℝ) / sc.T ^ 2) * norm_integral_eq_of_measurable_lem (B₀.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) ≤ tensorLiouvilleDef_126 (D.z u) (B₀.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := by
    intro u
    have hc3 := (hC mvpoly_poly_coeff_le_lem_92 le_rfl w sc g (h_le_hyp_14146 mvpoly_poly_coeff_le_lem_92 (by omega)) (h_step_hyp_13540 mvpoly_poly_coeff_le_lem_92 (by omega)) e st m l L q₀ N Q H
      (h_step_hyp_5052 mvpoly_poly_coeff_le_lem_92 (by omega)) J (ν u) (h_step_hyp_12624 u)).2.2.1 Z IsConvexMeasureExistsPred82 B₀ hB₀ (h_step_hyp_2642.trans h_log_hyp_102)
    rw [pow_one] at hc3
    have h1 := abs_le_lem_896 (B₀.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) (D.z u)
      (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z)
    have h2 := (abs_le.1 h1).1
    have e1 : tensorLiouvilleDef_126 (B₀.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) (D.z u) = tensorLiouvilleDef_126 (D.z u) (B₀.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := convex_measure_eq_lem_500 _ _
    have e2 : tensorLiouvilleDef_126 (B₀.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) =
        (σ' : ℝ) * tensorLiouvilleDef_126 ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) (B₀.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := by
      rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_500]
    have h3 := mul_le_mul_of_nonneg_left (hDz u) (convex_measure_eq_zero_lem_728 (B₀.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210))
    have h4 := mul_le_mul_of_nonneg_left hc3 (by positivity : (0 : ℝ) ≤ σ')
    linarith
  have hsum : (k : ℝ) * (-((σ' : ℝ) * ((∑ α, IsPrimeSumIntegralNeZeroPred sc.n (st α)) + sc.T⁻¹)) -
      (2 + (σ' : ℝ) / sc.T ^ 2) * norm_integral_eq_of_measurable_lem (B₀.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)) ≤ ∑ u, tensorLiouvilleDef_126 (D.z u) (B₀.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := by
    calc (k : ℝ) * (-((σ' : ℝ) * ((∑ α, IsPrimeSumIntegralNeZeroPred sc.n (st α)) + sc.T⁻¹)) -
          (2 + (σ' : ℝ) / sc.T ^ 2) * norm_integral_eq_of_measurable_lem (B₀.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)) =
        ∑ _u : Fin k, (-((σ' : ℝ) * ((∑ α, IsPrimeSumIntegralNeZeroPred sc.n (st α)) + sc.T⁻¹)) -
          (2 + (σ' : ℝ) / sc.T ^ 2) * norm_integral_eq_of_measurable_lem (B₀.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ u, tensorLiouvilleDef_126 (D.z u) (B₀.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := Finset.sum_le_sum fun u _ => h_step_hyp_4470 u
  have hb := CoreArithmeticNs3672.core_arithmetic_le_lem_2960 h_eq_hyp_5802 h_ideal_norm_ideal_le_hyp_8 (by linarith) (convex_measure_eq_zero_lem_728 _) h_step_hyp_33072 hsum
  have hny : norm_integral_eq_of_measurable_lem (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z))) ≤
      hi * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z)) + 2 := by
    have h1 := ConvexMeasureNs2100.convex_measure_le_lem_2176 w (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z)))
      (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z))
    rw [convex_measure_eq_lem_6884, Real.coe_toNNReal _ h_lt_hyp_202] at h1
    linarith
  have h_step_hyp_18182 := CoreArithmeticNs3672.core_arithmetic_le_lem_812 h_eq_hyp_5802 (convex_measure_eq_zero_lem_728 _) hny (convex_measure_eq_zero_lem_728 _) h_step_hyp_57530
  have hxn : ∀ v : Fin 2, norm_integral_eq_of_measurable_lem (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e ((v : ℕ) : ℤ) Z))) ^ 2 ≤
      err := by
    intro v
    have h1 := ConvexMeasureNs2100.convex_measure_le_lem_2176 w (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e ((v : ℕ) : ℤ) Z)))
      (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e ((v : ℕ) : ℤ) Z))
    rw [convex_measure_eq_lem_6884, Real.coe_toNNReal _ h_le_hyp_15048.le] at h1
    have h2 := mul_le_mul_of_nonneg_right hlh (convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e ((v : ℕ) : ℤ) Z)))
    rw [h_step_hyp_57810]
    exact CoreArithmeticNs3672.core_arithmetic_le_lem_812 h_eq_hyp_5802 (convex_measure_eq_zero_lem_728 _) (by linarith [hxd v]) (convex_measure_eq_zero_lem_728 _) (h_step_hyp_31862 _)
  have h_eventually_hyp_46 : ∀ v : Fin 2, w.A.primeDef_126 ℓ (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z)) ⊞₂
      w.A.primeDef_126 ℓ (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e ((v : ℕ) : ℤ) Z)) = w.A.primeDef_126 ℓ (B₀.top w.A.toConvexMeasureNs210) := by
    intro v; rw [htop]; exact convex_measure_eq_of_prime_lem_10 e ℓ ((v : ℕ) : ℤ) Z IsConvexMeasureExistsPred82
  have h_eq_hyp_4880 : ((hi.toNNReal / lo.toNNReal : ℝ≥0) : ℝ) ≤ 19 / 10 := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ h_lt_hyp_202, Real.coe_toNNReal _ h_le_hyp_15048.le, div_le_iff₀ h_le_hyp_15048]; linarith
  have convexMeasureDef_912 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ h_lt_hyp_202
  have h_eq_hyp_3760 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_le_hyp_15048.le
  have key := core_arithmetic_prop_lem_756 ℓ (by omega) D h_step_hyp_7600 CoreArithmeticNs1746 hgi hzi h_integrable_hyp_56 h_step_hyp_15664 witt_subspace_prop_lem_538 h_supp_mem_hyp_58 (Real.toNNReal_pos.mpr h_le_hyp_15048)
    (Real.toNNReal_le_toNNReal hlh) (by simpa using h_eq_hyp_4880) (fun v : Fin 2 => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e ((v : ℕ) : ℤ) Z))
    (convex_measure_eq_zero_of_prime_lem w ℓ B₀) h_eventually_hyp_46 (le_max_right q (2 * R))
    (fun v : Fin 2 => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e ((v : ℕ) : ℤ) Z)))
    (ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _) (fun v => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _) h_step_hyp_22532 h_step_hyp_7002 h_mem_hyp_2112 hgl h_log_height_finrank_le_hyp h_step_hyp_27298 h_step_hyp_37684 hxd h_step_hyp_51018 hz hh
    (by rw [convexMeasureDef_912]; exact hinf) (by intro v; rw [h_eq_hyp_3760]; exact core_arithmetic_eq_lem_15176 v) (by rw [convexMeasureDef_912, h_step_hyp_57810]; linarith)
    (by rw [h_step_hyp_57810]; exact h_step_hyp_18182) hxn (by linarith)
  have hcc : cF + 2 + 300 * (100 * (mvpoly_poly_eq_lem_1628 + artinGaloisDef_324 + 1)) ≤ c := by linarith
  have habs := ConvexMeasureNs2100.convex_measure_le_lem_584 (K := 300 * (100 * (mvpoly_poly_eq_lem_1628 + artinGaloisDef_324 + 1))) (a := cF + 2) (c := c) hcc h_le_hyp_2356
  push_cast at habs hK
  have h_step_hyp_47926 : CoreArithmeticNs3672.matrix_linear_le_of_matrix_lem_2 k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) =
      k * hi * σ' * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
        k ^ 2 * (σ' : ℝ) ^ 2 / sc.T := rfl
  have hMb : 0 ≤ (Fintype.card σ : ℝ) * CoreArithmeticNs3672.matrix_linear_le_of_matrix_lem_2 k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996))
      ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := mul_nonneg (by linarith) h_lt_hyp_1542
  have hfin : 300 * err ≤ Θ ^ c * Fintype.card σ * CoreArithmeticNs3672.matrix_linear_le_of_matrix_lem_2 k σ' hi (Fintype.card σ) sc.T
      (√(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [h_step_hyp_57810, hK, hΦ]
    have := mul_le_mul_of_nonneg_right habs hMb
    linarith
  rw [← h_step_hyp_47926]
  calc ∑ v : ZMod ℓ, CoreArithmeticNs28 ℓ D.matrixLinearDef_38 v q ≤ ∑ v : ZMod ℓ, CoreArithmeticNs28 ℓ D.matrixLinearDef_38 v (max q (2 * R)) :=
        Finset.sum_le_sum fun v _ => mono_eq_of_zmod_lem_2 ℓ D.matrixLinearDef_38 v (le_max_left _ _)
    _ ≤ 300 * err := key
    _ ≤ _ := hfin

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs966
