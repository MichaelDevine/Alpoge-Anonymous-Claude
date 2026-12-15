module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.CoreArithmetic.PolynomialRingsNs34CoreArithmetic3260
public import Proofs.ConvexMeasure.ConvexMeasureNs440ConvexMeasureLePart7
public import Proofs.ConvexMeasure.ConvexMeasureNs440ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs440ConvexMeasureLePart6
public import Proofs.ConvexMeasure.ConvexMeasureNs440ConvexMeasureLePart5
public import Proofs.ConvexMeasure.ConvexMeasureNs440ConvexMeasureLePart4
public import Proofs.ConvexMeasure.ConvexMeasureNs1856IntegralLe142

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem convex_measure_le_lem_302 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoreArithmeticNs2996 : ℝ), 2 ≤ CoreArithmeticNs2996 → IsConvexMeasureLePred28 e N 1 CoreArithmeticNs2996 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : towerBound → Box N), MatrixLinearNs1134 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : ConvexMeasureNs2026.Data2 w.A.M k, (∀ u, D.g u = convexMeasureDef_306 (ν u)) →
      (∀ u, dist (D.z u) (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) ≤ e₀) →
      k * σ' * sumDef_196 sc.n st - sumDef_172 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := ConvexMeasureNs440.convex_measure_le_lem_2068 hS (c₁ + 1)
  obtain ⟨artinGaloisDef_92, hB⟩ := ConvexMeasureNs440.convex_measure_le_lem_2392 hS (c₁ + 1)
  obtain ⟨matrixLinearDef_836, IsConvexMeasureExistsPred82⟩ := ConvexMeasureNs440.convex_measure_le_lem_3376 hS c₁
  refine ⟨max cH (max artinGaloisDef_92 matrixLinearDef_836), ?_⟩
  intro c hc w sc g h_le_hyp_14146 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ h_le_hyp_6188 h_step_hyp_55406 J k ν hν hk h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_3880 hΛ Z h_step_hyp_21332 e₀ he₀ s h_exp_le_hyp_142 h_sum_hyp_34 D h_eq_hyp_986 hDz
  have h_le_hyp_11060 : cH ≤ c := (le_max_left _ _).trans hc
  have h_eq_hyp_5226 : artinGaloisDef_92 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have h_eq_hyp_2230 : matrixLinearDef_836 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases h_eq_hyp_6070 : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact IsConvexMeasureExistsPred82 c h_eq_hyp_2230 w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ h_le_hyp_6188 h_step_hyp_55406 J ν hν hk h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_3880
      hΛ h_eq_hyp_6070 Z h_step_hyp_21332 e₀ he₀ s h_exp_le_hyp_142 h_sum_hyp_34 D h_eq_hyp_986 hDz
  push_neg at h_eq_hyp_6070
  obtain ⟨B', hB'⟩ := ConvexMeasureNs1856.convex_measure_eq_lem_610 Q Z h_step_hyp_21332
  have val_fld_6406 : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.artin_galois_le_lem_2970]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_le_hyp_14146.2.2.2.1
  have val_fld_2938 : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with h_eq_hyp_7114
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have h_step_hyp_51218 : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have h_le_hyp_668 : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have h_le_hyp_7140 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have h_le_hyp_8894 : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have matrix_linear_eq_lem_5150 : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have h_le_hyp_2642 : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right h_le_hyp_2642 (by positivity)
    have val_fld_2790 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ val_fld_2938
    have h_le_hyp_9466 : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
    have val_fld_4290 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ val_fld_2938
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr val_fld_6406
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have h_le_hyp_4526 : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv h_le_hyp_4526
  have h_lt_hyp_202 : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                                   linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h_lt_hyp_202 (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have core_arithmetic_eq_lem_3242 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have has_deriv_eq_lem_62 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have h_poly_hyp_102 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : ConvexMeasureNs2026.Data2 w.A.M k :=
    { g := D.g, det := D.det, IsMatrixLePred24 := D.IsMatrixLePred24, z := fun u => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (σ' • (ConvexMeasureNs440.zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z)),
      R := fun _ => R, int := fun _ => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _ }
  have h1 := hH c h_le_hyp_11060 w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ h_le_hyp_6188 h_step_hyp_55406 J ν hν hk h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1
    h_le_hyp_11510 h_le_hyp_3880 hΛ R hR1 h_step_hyp_51218 h_le_hyp_668 B' Z hB' s h_exp_le_hyp_142 h_sum_hyp_34 D₁ h_eq_hyp_986 (fun _ => rfl) (fun _ => rfl)
  have h2 := hB c h_eq_hyp_5226 w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ h_le_hyp_6188 h_step_hyp_55406 J ν hν hk h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_3880 R
    hR1 h_step_hyp_51218 h_le_hyp_668 B' Z hB' e₀ he₀ s h_exp_le_hyp_142 h_sum_hyp_34 D D₁ h_eq_hyp_986 h_eq_hyp_986 hDz (fun _ => rfl) (fun _ => rfl)
  linarith


theorem convex_measure_le_lem_2336 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoreArithmeticNs2996 : ℝ), 2 ≤ CoreArithmeticNs2996 → IsConvexMeasureLePred28 e N 1 CoreArithmeticNs2996 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : towerBound → Box N), MatrixLinearNs1134 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : ConvexMeasureNs2026.Data2 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = convexMeasureDef_306 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = convexMeasureDef_306 v →
      dist (D.z (Fin.last k)) (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v Z)) ≤ e₀ →
      k * σ' * sumDef_196 sc.n st - sumDef_172 e sc.n st + lo * sumDef_504 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := ConvexMeasureNs440.convex_measure_le_lem_898 hS (c₁ + 1)
  obtain ⟨artinGaloisDef_92, hB⟩ := ConvexMeasureNs440.convex_measure_le_lem_1750 hS (c₁ + 1)
  obtain ⟨matrixLinearDef_836, IsConvexMeasureExistsPred82⟩ := ConvexMeasureNs440.convex_measure_le_lem_776 hS c₁
  refine ⟨max cH (max artinGaloisDef_92 matrixLinearDef_836), ?_⟩
  intro c hc w sc g h_le_hyp_14146 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ h_le_hyp_6188 h_step_hyp_55406 J k ν hν hk h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_3880 hΛ Z h_step_hyp_21332 e₀ he₀ s h_exp_le_hyp_142 h_sum_hyp_34 v core_arithmetic_eq_lem_15176 h_lt_hyp_592 artin_galois_eq_lem_4258 D h_eq_hyp_986 hDz h_step_hyp_17800 h_step_hyp_33960
  have h_le_hyp_11060 : cH ≤ c := (le_max_left _ _).trans hc
  have h_eq_hyp_5226 : artinGaloisDef_92 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have h_eq_hyp_2230 : matrixLinearDef_836 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases h_eq_hyp_6070 : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact IsConvexMeasureExistsPred82 c h_eq_hyp_2230 w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ h_le_hyp_6188 h_step_hyp_55406 J ν hν hk h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_3880
      hΛ h_eq_hyp_6070 Z h_step_hyp_21332 e₀ he₀ s h_exp_le_hyp_142 h_sum_hyp_34 v core_arithmetic_eq_lem_15176 h_lt_hyp_592 artin_galois_eq_lem_4258 D h_eq_hyp_986 hDz h_step_hyp_17800 h_step_hyp_33960
  push_neg at h_eq_hyp_6070
  obtain ⟨B', hB'⟩ := ConvexMeasureNs1856.convex_measure_eq_lem_610 Q Z h_step_hyp_21332
  have val_fld_6406 : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.artin_galois_le_lem_2970]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_le_hyp_14146.2.2.2.1
  have val_fld_2938 : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with h_eq_hyp_7114
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have h_step_hyp_51218 : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have h_le_hyp_668 : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have h_le_hyp_7140 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have h_le_hyp_8894 : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have matrix_linear_eq_lem_5150 : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have h_le_hyp_2642 : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right h_le_hyp_2642 (by positivity)
    have val_fld_2790 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ val_fld_2938
    have h_le_hyp_9466 : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
    have val_fld_4290 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ val_fld_2938
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr val_fld_6406
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have h_le_hyp_4526 : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv h_le_hyp_4526
  have h_lt_hyp_202 : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                                   linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h_lt_hyp_202 (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have core_arithmetic_eq_lem_3242 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have has_deriv_eq_lem_62 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have h_poly_hyp_102 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : ConvexMeasureNs2026.Data2 w.A.M (k + 1) :=
    { g := D.g, det := D.det, IsMatrixLePred24 := D.IsMatrixLePred24,
      z := fun u => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (Fin.lastCases (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v Z) ⊞₂ lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v B')) (fun u' => σ' • (ConvexMeasureNs440.zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u') N).Y (mvpoly_poly_eq_lem_28 B' Z)) u),
      R := fun _ => R, int := fun _ => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _ }
  have matrix_linear_eq_lem_13028 : ∀ u : Fin k, D₁.z u.castSucc = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (σ' • (ConvexMeasureNs440.zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z)) := fun u => by
    simp only [D₁, Fin.lastCases_castSucc]
  have hz2 : D₁.z (Fin.last k) = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v Z) ⊞₂ lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v B')) := by
    simp only [D₁, Fin.lastCases_last]
  have h1 := hH c h_le_hyp_11060 w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ h_le_hyp_6188 h_step_hyp_55406 J ν hν hk h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1
    h_le_hyp_11510 h_le_hyp_3880 hΛ R hR1 h_step_hyp_51218 h_le_hyp_668 B' Z hB' s h_exp_le_hyp_142 h_sum_hyp_34 v core_arithmetic_eq_lem_15176 h_lt_hyp_592 artin_galois_eq_lem_4258 D₁ h_eq_hyp_986 (fun _ => rfl) matrix_linear_eq_lem_13028 h_step_hyp_17800 hz2
  have h2 := hB c h_eq_hyp_5226 w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ h_le_hyp_6188 h_step_hyp_55406 J ν hν hk h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_3880 R
    hR1 h_step_hyp_51218 h_le_hyp_668 B' Z hB' e₀ he₀ s h_exp_le_hyp_142 h_sum_hyp_34 v core_arithmetic_eq_lem_15176 h_lt_hyp_592 artin_galois_eq_lem_4258 D D₁ h_eq_hyp_986 h_eq_hyp_986 h_step_hyp_17800 h_step_hyp_17800 hDz h_step_hyp_33960 (fun _ => rfl) matrix_linear_eq_lem_13028 hz2
  linarith


theorem convex_measure_le_lem_1022 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (CoreArithmeticNs2996 : ℝ), 2 ≤ CoreArithmeticNs2996 → IsConvexMeasureLePred28 e N 1 CoreArithmeticNs2996 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : towerBound → Box N), MatrixLinearNs1134 Z → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : ConvexMeasureNs2026.Data2 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = convexMeasureDef_306 (ν u)) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) ≤ e₀) →
      D.g (Fin.last k) = ConvexMeasureNs2026.matrixDef_26 OnePoint.infty →
      dist (D.z (Fin.last k)) (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z)) ≤ e₀ →
      k * σ' * sumDef_196 sc.n st + hi * sumDef_564 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) +
          k * σ' * (sc.T ^ c₁)⁻¹) ≤
        tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z) := by
  obtain ⟨cH, hH⟩ := ConvexMeasureNs440.convex_measure_le_lem_4376 hS (c₁ + 1)
  obtain ⟨artinGaloisDef_92, hB⟩ := ConvexMeasureNs440.convex_measure_le_lem_2834 hS (c₁ + 1)
  obtain ⟨matrixLinearDef_836, IsConvexMeasureExistsPred82⟩ := ConvexMeasureNs440.convex_measure_le_lem_1738 hS c₁
  refine ⟨max cH (max artinGaloisDef_92 matrixLinearDef_836), ?_⟩
  intro c hc w sc g h_le_hyp_14146 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ h_le_hyp_6188 h_step_hyp_55406 J k ν hν hk h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_3880 hΛ Z h_step_hyp_21332 e₀ he₀ s h_exp_le_hyp_142 h_sum_hyp_34 D h_eq_hyp_986 hDz h_step_hyp_17800 h_step_hyp_33960
  have h_le_hyp_11060 : cH ≤ c := (le_max_left _ _).trans hc
  have h_eq_hyp_5226 : artinGaloisDef_92 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have h_eq_hyp_2230 : matrixLinearDef_836 ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  by_cases h_eq_hyp_6070 : sc.G ^ 3 < ((σ' : ℝ) + hi) * sc.G + 3
  · exact IsConvexMeasureExistsPred82 c h_eq_hyp_2230 w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ h_le_hyp_6188 h_step_hyp_55406 J ν hν hk h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_3880
      hΛ h_eq_hyp_6070 Z h_step_hyp_21332 e₀ he₀ s h_exp_le_hyp_142 h_sum_hyp_34 D h_eq_hyp_986 hDz h_step_hyp_17800 h_step_hyp_33960
  push_neg at h_eq_hyp_6070
  obtain ⟨B', hB'⟩ := ConvexMeasureNs1856.convex_measure_eq_lem_610 Q Z h_step_hyp_21332
  have val_fld_6406 : (2 : ℝ) ≤ sc.T := by
    have h2 : (2 : ℝ) ≤ q₀ := by exact_mod_cast hC.prime.two_le
    linarith [hC.artin_galois_le_lem_2970]
  have hβ : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans h_le_hyp_14146.2.2.2.1
  have val_fld_2938 : 1 ≤ sc.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ (by linarith))).trans hG
  set R : ℕ := ⌈max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0⌉₊ with h_eq_hyp_7114
  have hR1 : ((σ' : ℝ) + hi) * sc.G + 2 ≤ (R : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have h_step_hyp_51218 : (σ' : ℝ) * sc.G ^ 5 + 2 ≤ (R : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (Nat.le_ceil _)
  have h_le_hyp_668 : (R : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one
      (le_max_right (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0)
    have h_le_hyp_7140 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
    have h_le_hyp_8894 : 0 ≤ hi * sc.G := mul_nonneg (by linarith) (by linarith)
    have matrix_linear_eq_lem_5150 : ((σ' : ℝ) + hi) * sc.G = (σ' : ℝ) * sc.G + hi * sc.G := by ring
    have h_le_hyp_2642 : (σ' : ℝ) * sc.G ≤ sc.G ^ 3 - 3 := by linarith
    have h5 : (σ' : ℝ) * sc.G * sc.G ^ 4 ≤ (sc.G ^ 3 - 3) * sc.G ^ 4 :=
      mul_le_mul_of_nonneg_right h_le_hyp_2642 (by positivity)
    have val_fld_2790 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ val_fld_2938
    have h_le_hyp_9466 : sc.G ^ 3 ≤ sc.G ^ 7 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
    have val_fld_4290 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ val_fld_2938
    have e1 : (σ' : ℝ) * sc.G ^ 5 = (σ' : ℝ) * sc.G * sc.G ^ 4 := by ring
    have e2 : (sc.G ^ 3 - 3) * sc.G ^ 4 = sc.G ^ 7 - 3 * sc.G ^ 4 := by ring
    have h4 : max (max (((σ' : ℝ) + hi) * sc.G + 2) ((σ' : ℝ) * sc.G ^ 5 + 2)) 0 ≤ sc.G ^ 7 - 1 :=
      max_le (max_le (by linarith) (by linarith)) (by linarith)
    linarith
  have hinv : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h5 : sc.T⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr val_fld_6406
    have h0 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    nlinarith
  have h_le_hyp_4526 : (0 : ℝ) ≤ k * σ' := by positivity
  have hmul : 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) ≤ (k : ℝ) * σ' * (sc.T ^ c₁)⁻¹ := by
    calc 2 * ((k : ℝ) * σ' * (sc.T ^ (c₁ + 1))⁻¹) = (k : ℝ) * σ' * (2 * (sc.T ^ (c₁ + 1))⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinv h_le_hyp_4526
  have h_lt_hyp_202 : 0 ≤ hi := by have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
                                   linarith
  have hX : 0 ≤ (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996))) :=
    mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h_lt_hyp_202 (Real.sqrt_nonneg _)))
  have hE : 0 ≤ (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) he₀) (Real.sqrt_nonneg _))
  have core_arithmetic_eq_lem_3242 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) := by ring
  have has_deriv_eq_lem_62 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) + (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  have h_poly_hyp_102 : (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996) + k) + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) =
      (c : ℝ) * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log CoreArithmeticNs2996 / CoreArithmeticNs2996))) + (c : ℝ) * Θ ^ 2 * (Fintype.card σ * k) +
        (c : ℝ) * Θ ^ 2 * ((k + 1) * e₀ * √(Fintype.card σ : ℝ)) := by ring
  let D₁ : ConvexMeasureNs2026.Data2 w.A.M (k + 1) :=
    { g := D.g, det := D.det, IsMatrixLePred24 := D.IsMatrixLePred24,
      z := fun u => ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (Fin.lastCases (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z) ⊞₂ hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B')) (fun u' => σ' • (ConvexMeasureNs440.zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u') N).Y (mvpoly_poly_eq_lem_28 B' Z)) u),
      R := fun _ => R, int := fun _ => ConvexMeasureNs2026.convex_measure_eq_lem_1544 R _ }
  have matrix_linear_eq_lem_13028 : ∀ u : Fin k, D₁.z u.castSucc = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (σ' • (ConvexMeasureNs440.zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z)) := fun u => by
    simp only [D₁, Fin.lastCases_castSucc]
  have hz2 : D₁.z (Fin.last k) = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z) ⊞₂ hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B')) := by
    simp only [D₁, Fin.lastCases_last]
  have h1 := hH c h_le_hyp_11060 w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh CoreArithmeticNs2996 h_le_hyp_9586 val_fld_2332 Θ h_le_hyp_6188 h_step_hyp_55406 J ν hν hk h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1
    h_le_hyp_11510 h_le_hyp_3880 hΛ R hR1 h_step_hyp_51218 h_le_hyp_668 B' Z hB' s h_exp_le_hyp_142 h_sum_hyp_34 D₁ h_eq_hyp_986 (fun _ => rfl) matrix_linear_eq_lem_13028 h_step_hyp_17800 hz2
  have h2 := hB c h_eq_hyp_5226 w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC lo hi hs hhi hlh Θ h_le_hyp_6188 h_step_hyp_55406 J ν hν hk h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_3880 R
    hR1 h_step_hyp_51218 h_le_hyp_668 B' Z hB' e₀ he₀ s h_exp_le_hyp_142 h_sum_hyp_34 D D₁ h_eq_hyp_986 h_eq_hyp_986 h_step_hyp_17800 h_step_hyp_17800 hDz h_step_hyp_33960 (fun _ => rfl) matrix_linear_eq_lem_13028 hz2
  linarith


end ArtinDedekindLSeries.PolynomialRingsNs34
