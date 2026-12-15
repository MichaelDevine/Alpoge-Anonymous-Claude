module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs440Zmod364
public import Proofs.CoreArithmetic.PolynomialRingsNs34CoreArithmetic3260
public import Proofs.ConvexMeasure.ConvexMeasureNs1116ConvexMeasureLe
public import Proofs.MatrixLinear.MatrixLinearNs1108MatrixLinearMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem convex_measure_le_lem_2392 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D D₁ : ConvexMeasureNs2026.Data2 w.A.M k, (∀ u, D.g u = convexMeasureDef_306 (ν u)) → (∀ u, D₁.g u = convexMeasureDef_306 (ν u)) →
      (∀ u, dist (D.z u) (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) ≤ e₀) → (∀ u, D₁.R u = R) →
      (∀ u, D₁.z u = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (σ' • (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z))) →
        tensorLiouvilleDef_126 (D₁.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z) := by
  obtain ⟨c₀, -, h_closed_hyp_32⟩ := ConvexMeasureNs196.convex_measure_le_lem_4230 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g h_le_hyp_14146 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ h_le_hyp_6188 h_step_hyp_55406 J k ν hν hk
    h_mem_hyp_2636 h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_3880 R hR1 h_le_hyp_668 h_le_hyp_13582 B' Z h_step_hyp_11636 e₀ he₀ s h_exp_le_hyp_142 hs D D₁ h_eq_hyp_986 h_step_hyp_13426 hDz h_step_hyp_15732 h_step_hyp_33490
  obtain ⟨hU, hA1, hA2, val_fld_2980, val_fld_5760, hF, h_eq_hyp_7876, h_eq_hyp_1298, h_step_hyp_10716, h_le_hyp_6354, h_le_hyp_11786, hT, hε0, prop_fld_734⟩ :=
    h_closed_hyp_32 c hc w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC lo hi hst hhi Θ h_le_hyp_6188 h_step_hyp_55406 J σ' hσ1 h_le_hyp_11510 R h_le_hyp_668 B' Z h_step_hyp_11636
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := MatrixLinearNs1134.comp h_step_hyp_11636 (PolynomialRingsNs52.matrix_linear_eq_lem_9380 (Φ := Box Q) (Γ := Box N))
  have hB : MatrixLinearNs1134 B' := MatrixLinearNs1134.comp h_step_hyp_11636 (PolynomialRingsNs52.matrix_linear_eq_lem_9628 (Γ := Box Q) (Φ := Box N))
  obtain ⟨h_lt_hyp_750, h_step_hyp_57898, h_step_hyp_20550, -⟩ := hU s h_exp_le_hyp_142
  have h_step_hyp_16530 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h_le_hyp_11494 : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : norm_integral_eq_of_measurable_lem ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) ≤
      norm_integral_eq_of_measurable_lem ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := ConvexMeasureNs1612.convex_measure_le_lem_3794 ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)))
      ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
    linarith
  have matrix_linear_eq_lem_12664 : ConvexMeasureConeNs2 B' (σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') := (closed_abs_eq_lem_2 B').1.smul σ' _ (convex_measure_eq_lem_6708 hB.1)
  have val_fld_5684 : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z ⊞₂ σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      norm_integral_eq_of_measurable_lem y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := ConvexMeasureNs1116.convex_measure_le_lem_908 y (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z ⊞₂ σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
    have e2 := ConvexMeasureNs1612.combinatorics_graph_le_lem_520 (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) (σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
    rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_6884] at e2
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left (hU u hu).2.1 h_le_hyp_11494
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left hF h_le_hyp_11494
    linarith
  have h_le_hyp_4526 : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left h_step_hyp_10716 h_le_hyp_4526
  have h1 : ∀ u, dist (D₁.z u) (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z ⊞₂ σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤
      1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ := fun u => by
    rw [h_step_hyp_33490 u]; exact (hU (ν u) (h_step_hyp_12624 u)).2.2.2
  have core := ConvexMeasureNs1394.convex_measure_prop_of_inj_lem (δ₁ := fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) hν hs h_step_hyp_11636 D D₁ h_eq_hyp_986 h_step_hyp_13426
    (fun u => σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) (fun _ => σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
    (fun u => (closed_abs_eq_lem_2 Z).1.smul σ' _ ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).fix Z IsConvexMeasureExistsPred82)) (fun _ => matrix_linear_eq_lem_12664) hDz h1
    ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z)
    ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).fix Z IsConvexMeasureExistsPred82) ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).mean Z IsConvexMeasureExistsPred82) h_lt_hyp_750
  have hsum : ∑ _u : Fin k, (1 + 3 * (σ' : ℝ) * (sc.T ^ (c₁ + 3))⁻¹) = k + 3 * k * σ' * (sc.T ^ (c₁ + 3))⁻¹ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (D₁.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ≤
      ∑ _u : Fin k, (1 + 3 * (σ' : ℝ) * (sc.T ^ (c₁ + 3))⁻¹) + 3 * k * σ' * sc.T := by
    have e1 := ConvexMeasureNs1612.sum_le_lem_100 D₁ hp0
    have e2 : ∑ u, norm_integral_eq_of_measurable_lem (D₁.z u) ≤ ∑ _u : Fin k, ((1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T) :=
      Finset.sum_le_sum fun u _ => val_fld_5684 (ν u) (h_step_hyp_12624 u) _ (h1 u)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e2 ⊢
    have matrix_linear_eq_lem_9940 : (k : ℝ) * (2 * σ' * sc.T) ≤ 3 * k * σ' * sc.T := by nlinarith [hT]
    linarith
  have matrix_linear_eq_zero_lem_1486 := ConvexMeasureNs1394.convex_measure_prop_lem_646 (k := k) (K := k) (M := Fintype.card σ) (c := c) (e₀ := e₀) (D := 3)
    schemes_curves_mem_lem_272 (Nat.cast_nonneg k) (by linarith) (convex_measure_eq_zero_lem_728 _) h_step_hyp_57898 h_step_hyp_20550 hA1 hA2 val_fld_2980 val_fld_5760 h_le_hyp_11786 hε0.le prop_fld_734 h_step_hyp_16530 hT he₀
    (by norm_num) (by norm_num) (convex_measure_eq_zero_lem_728 _) hnx (by rw [hsum]) h_ne_zero_hyp_980
  linarith

theorem convex_measure_le_lem_1750 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D D₁ : ConvexMeasureNs2026.Data2 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = convexMeasureDef_306 (ν u)) →
      (∀ u : Fin k, D₁.g u.castSucc = convexMeasureDef_306 (ν u)) → D.g (Fin.last k) = convexMeasureDef_306 v → D₁.g (Fin.last k) = convexMeasureDef_306 v →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) ≤ e₀) →
      dist (D.z (Fin.last k)) (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v Z)) ≤ e₀ → (∀ u, D₁.R u = R) →
      (∀ u : Fin k, D₁.z u.castSucc = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (σ' • (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z))) →
      D₁.z (Fin.last k) = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v Z) ⊞₂
        lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v B')) →
        tensorLiouvilleDef_126 (D₁.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z) := by
  obtain ⟨c₀, -, h_closed_hyp_32⟩ := ConvexMeasureNs196.convex_measure_le_lem_4230 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g h_le_hyp_14146 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ h_le_hyp_6188 h_step_hyp_55406 J k ν hν hk
    h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_3880 R hR1 h_le_hyp_668 h_le_hyp_13582 B' Z h_step_hyp_11636 e₀ he₀ s h_exp_le_hyp_142 hs v core_arithmetic_eq_lem_15176 h_lt_hyp_592 artin_galois_eq_lem_4258 D D₁ h_eq_hyp_986 h_step_hyp_13426 h_step_hyp_17800 h_step_hyp_36186 hDz h_step_hyp_33960
    h_step_hyp_15732 h_step_hyp_33490 h_step_hyp_5774
  obtain ⟨hU, hA1, hA2, val_fld_2980, val_fld_5760, hF, h_eq_hyp_7876, h_eq_hyp_1298, h_step_hyp_10716, h_le_hyp_6354, h_le_hyp_11786, hT, hε0, prop_fld_734⟩ :=
    h_closed_hyp_32 c hc w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC lo hi hst hhi Θ h_le_hyp_6188 h_step_hyp_55406 J σ' hσ1 h_le_hyp_11510 R h_le_hyp_668 B' Z h_step_hyp_11636
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := MatrixLinearNs1134.comp h_step_hyp_11636 (PolynomialRingsNs52.matrix_linear_eq_lem_9380 (Φ := Box Q) (Γ := Box N))
  have hB : MatrixLinearNs1134 B' := MatrixLinearNs1134.comp h_step_hyp_11636 (PolynomialRingsNs52.matrix_linear_eq_lem_9628 (Γ := Box Q) (Φ := Box N))
  obtain ⟨h_lt_hyp_750, h_step_hyp_57898, h_step_hyp_20550, -⟩ := hU s h_exp_le_hyp_142
  have h_step_hyp_16530 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h_le_hyp_11494 : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : norm_integral_eq_of_measurable_lem ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) ≤
      norm_integral_eq_of_measurable_lem ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := ConvexMeasureNs1612.convex_measure_le_lem_3794 ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)))
      ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
    linarith
  have matrix_linear_eq_lem_12664 : ConvexMeasureConeNs2 B' (σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') := (closed_abs_eq_lem_2 B').1.smul σ' _ (convex_measure_eq_lem_6708 hB.1)
  have val_fld_5684 : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z ⊞₂ σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      norm_integral_eq_of_measurable_lem y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := ConvexMeasureNs1116.convex_measure_le_lem_908 y (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z ⊞₂ σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
    have e2 := ConvexMeasureNs1612.combinatorics_graph_le_lem_520 (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) (σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
    rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_6884] at e2
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left (hU u hu).2.1 h_le_hyp_11494
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left hF h_le_hyp_11494
    linarith
  have h_le_hyp_4526 : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left h_step_hyp_10716 h_le_hyp_4526
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := by linarith
  have matrix_linear_exists_lem_1318 : 0 ≤ lo := by linarith
  have abs_exists_of_submodule_lem_2 : 4 * lo ≤ k * σ' := by linarith
  have hn1 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v Z)) ≤ sc.T := h_eq_hyp_7876 (fun (z : Box N) π => e.wittSubspaceDef_454 v z (e.up π))
  have hn2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v B')) ≤ sc.T := h_eq_hyp_1298 (fun (z : Box Q) π => e.wittSubspaceDef_454 v z (e.up π))
  have h_step_hyp_27298 : ((lo.toNNReal : ℝ≥0) : ℝ) * (2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹)))) ≤ R := by
    rw [Real.coe_toNNReal _ matrix_linear_exists_lem_1318]
    have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith [sc.polynomial_rings_le_lem_1844]
    have e1 := mul_le_mul_of_nonneg_left h_le_hyp_6354 matrix_linear_exists_lem_1318
    have e2 : lo * sc.G ≤ (σ' + hi) * sc.G := mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_1506
    linarith
  have hlast := ConvexMeasureNs196.convex_measure_le_of_log_lem_14 (ConvexMeasureNs1116.convex_measure_eq_lem_3646 IsConvexMeasureExistsPred82.1 (fun (z : Box N) π => e.wittSubspaceDef_454 v z (e.up π))) (ConvexMeasureNs1116.convex_measure_eq_lem_3646 hB.1 (fun (z : Box Q) π => e.wittSubspaceDef_454 v z (e.up π)))
    (by linarith) hε0 prop_fld_734 hn1 hn2 lo.toNNReal h_step_hyp_27298
  obtain ⟨ν', h_coeff_hyp_48, h_step_hyp_38126⟩ : ∃ ν' : Fin (k + 1) → ℤ, (∀ u : Fin k, ν' u.castSucc = ν u) ∧ ν' (Fin.last k) = v :=
    ⟨Fin.lastCases (motive := fun _ => ℤ) v ν, fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hν' : Function.Injective ν' := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast j => rw [h_step_hyp_38126, h_coeff_hyp_48] at hab; exact absurd hab.symm (h_lt_hyp_592 j)
    | cast i =>
      induction b using Fin.lastCases with
      | last => rw [h_step_hyp_38126, h_coeff_hyp_48] at hab; exact absurd hab (h_lt_hyp_592 i)
      | cast j => rw [h_coeff_hyp_48, h_coeff_hyp_48] at hab; rw [hν hab]
  have hs' : ∀ u, s ≠ ν' u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [h_step_hyp_38126]; exact artin_galois_eq_lem_4258
    | cast j => rw [h_coeff_hyp_48]; exact hs j
  have h_step_hyp_43292 : ∀ u, D.g u = convexMeasureDef_306 (ν' u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [h_step_hyp_38126]; exact h_step_hyp_17800
    | cast j => rw [h_coeff_hyp_48]; exact h_eq_hyp_986 j
  have h_step_hyp_55676 : ∀ u, D₁.g u = convexMeasureDef_306 (ν' u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [h_step_hyp_38126]; exact h_step_hyp_36186
    | cast j => rw [h_coeff_hyp_48]; exact h_step_hyp_13426 j
  obtain ⟨P, hPc, hPl⟩ : ∃ P : Fin (k + 1) → w.A.M.F,
      (∀ u : Fin k, P u.castSucc = σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) ∧
      P (Fin.last k) = lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v Z) :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v Z))
      (fun u => σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨CoreArithmeticNs2378, h_lt_hyp_1488, hQl⟩ : ∃ CoreArithmeticNs2378 : Fin (k + 1) → w.A.M.F, (∀ u : Fin k, CoreArithmeticNs2378 u.castSucc = σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ∧
      CoreArithmeticNs2378 (Fin.last k) = lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v B') :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (lo.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v B'))
      (fun _ => σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B'), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨h_step_hyp_25908, h_step_hyp_60002, h_step_hyp_62400⟩ : ∃ h_step_hyp_25908 : Fin (k + 1) → ℝ, (∀ u : Fin k, h_step_hyp_25908 u.castSucc = 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      h_step_hyp_25908 (Fin.last k) = 1 + 4 * lo * (sc.T ^ (c₁ + 3))⁻¹ :=
    ⟨Fin.lastCases (motive := fun _ => ℝ) (1 + 4 * lo * (sc.T ^ (c₁ + 3))⁻¹)
      (fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hP : ∀ u, ConvexMeasureConeNs2 Z (P u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact ConvexMeasureNs1116.convex_measure_eq_lem_6390 IsConvexMeasureExistsPred82.1 (fun (z : Box N) π => e.wittSubspaceDef_454 v z (e.up π)) _
    | cast j => rw [hPc j]; exact (closed_abs_eq_lem_2 Z).1.smul σ' _ ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν j) N).fix Z IsConvexMeasureExistsPred82)
  have hQ : ∀ u, ConvexMeasureConeNs2 B' (CoreArithmeticNs2378 u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hQl]; exact ConvexMeasureNs1116.convex_measure_eq_lem_6390 hB.1 (fun (z : Box Q) π => e.wittSubspaceDef_454 v z (e.up π)) _
    | cast j => rw [h_lt_hyp_1488 j]; exact matrix_linear_eq_lem_12664
  have h0 : ∀ u, dist (D.z u) (P u) ≤ e₀ := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact h_step_hyp_33960
    | cast j => rw [hPc j]; exact hDz j
  have h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ CoreArithmeticNs2378 u) ≤ h_step_hyp_25908 u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      rw [hPl, hQl, h_step_hyp_62400, h_step_hyp_5774]
      refine le_trans hlast ?_
      rw [Real.coe_toNNReal _ matrix_linear_exists_lem_1318]
      linarith
    | cast j => rw [hPc j, h_lt_hyp_1488 j, h_step_hyp_60002 j, h_step_hyp_33490 j]; exact (hU (ν j) (h_step_hyp_12624 j)).2.2.2
  have core := ConvexMeasureNs1394.convex_measure_prop_of_inj_lem hν' hs' h_step_hyp_11636 D D₁ h_step_hyp_43292 h_step_hyp_55676 P CoreArithmeticNs2378 hP hQ h0 h1
    ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z)
    ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).fix Z IsConvexMeasureExistsPred82) ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).mean Z IsConvexMeasureExistsPred82) h_lt_hyp_750
  have h_step_hyp_36922 : ∀ j : Fin k, norm_integral_eq_of_measurable_lem (D₁.z j.castSucc) ≤ h_step_hyp_25908 j.castSucc + 2 * σ' * sc.T := by
    intro j
    have e1 := h1 j.castSucc
    rw [hPc j, h_lt_hyp_1488 j, h_step_hyp_60002 j] at e1
    rw [h_step_hyp_60002 j]
    exact val_fld_5684 (ν j) (h_step_hyp_12624 j) _ e1
  have h_step_hyp_48514 : norm_integral_eq_of_measurable_lem (D₁.z (Fin.last k)) ≤ h_step_hyp_25908 (Fin.last k) + 2 * lo * sc.T := by
    have e1 := ConvexMeasureNs1116.convex_measure_le_lem_908 (D₁.z (Fin.last k)) (P (Fin.last k) ⊞₂ CoreArithmeticNs2378 (Fin.last k))
    have e2 := ConvexMeasureNs1612.combinatorics_graph_le_lem_520 (P (Fin.last k)) (CoreArithmeticNs2378 (Fin.last k))
    have matrix_linear_eq_lem_9940 : norm_integral_eq_of_measurable_lem (P (Fin.last k)) ≤ lo * sc.T := by
      rw [hPl, convex_measure_eq_lem_6884, Real.coe_toNNReal _ matrix_linear_exists_lem_1318]; exact mul_le_mul_of_nonneg_left hn1 matrix_linear_exists_lem_1318
    have matrix_linear_eq_lem_662 : norm_integral_eq_of_measurable_lem (CoreArithmeticNs2378 (Fin.last k)) ≤ lo * sc.T := by
      rw [hQl, convex_measure_eq_lem_6884, Real.coe_toNNReal _ matrix_linear_exists_lem_1318]; exact mul_le_mul_of_nonneg_left hn2 matrix_linear_exists_lem_1318
    linarith [h1 (Fin.last k)]
  have sums := ConvexMeasureNs1116.sum_le_lem_384 h_step_hyp_25908 (fun u => norm_integral_eq_of_measurable_lem (D₁.z u)) h_le_hyp_11494 hε0.le val_fld_2864 matrix_linear_exists_lem_1318 abs_exists_of_submodule_lem_2 h_step_hyp_60002 h_step_hyp_62400 h_step_hyp_36922 h_step_hyp_48514
  have h_ne_zero_hyp_980 := (ConvexMeasureNs1612.sum_le_lem_100 D₁ hp0).trans sums.2
  have matrix_linear_eq_zero_lem_1486 := ConvexMeasureNs1394.convex_measure_prop_lem_646 (k := k) (K := ((k + 1 : ℕ) : ℝ)) (M := Fintype.card σ) (c := c)
    (e₀ := e₀) (D := 4) schemes_curves_mem_lem_272 (Nat.cast_nonneg _) (by push_cast; exact le_refl _) (convex_measure_eq_zero_lem_728 _) h_step_hyp_57898 h_step_hyp_20550 hA1 hA2
    val_fld_2980 val_fld_5760 h_le_hyp_11786 hε0.le prop_fld_734 h_step_hyp_16530 hT he₀ (by norm_num) (by norm_num) (convex_measure_eq_zero_lem_728 _) hnx sums.1 h_ne_zero_hyp_980
  linarith

theorem convex_measure_le_lem_2834 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) → ∀ e₀ : ℝ, 0 ≤ e₀ → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D D₁ : ConvexMeasureNs2026.Data2 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = convexMeasureDef_306 (ν u)) →
      (∀ u : Fin k, D₁.g u.castSucc = convexMeasureDef_306 (ν u)) → D.g (Fin.last k) = ConvexMeasureNs2026.matrixDef_26 OnePoint.infty →
      D₁.g (Fin.last k) = ConvexMeasureNs2026.matrixDef_26 OnePoint.infty →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) ≤ e₀) →
      dist (D.z (Fin.last k)) (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z)) ≤ e₀ → (∀ u, D₁.R u = R) →
      (∀ u : Fin k, D₁.z u.castSucc = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (σ' • (zmodDef_364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y (mvpoly_poly_eq_lem_28 B' Z))) →
      D₁.z (Fin.last k) = ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z) ⊞₂
        hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B')) →
        tensorLiouvilleDef_126 (D₁.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) -
          (c * Θ ^ 2 * (Fintype.card σ * k + (k + 1) * e₀ * √(Fintype.card σ : ℝ)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤ tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((s : ℚ), 1)) ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z) := by
  obtain ⟨c₀, -, h_closed_hyp_32⟩ := ConvexMeasureNs196.convex_measure_le_lem_4230 hS c₁
  refine ⟨c₀, ?_⟩
  intro c hc w sc g h_le_hyp_14146 hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hst hhi hlh Θ h_le_hyp_6188 h_step_hyp_55406 J k ν hν hk
    h_step_hyp_12624 σ' hσ1 h_le_hyp_11510 h_le_hyp_3880 R hR1 h_le_hyp_668 h_le_hyp_13582 B' Z h_step_hyp_11636 e₀ he₀ s h_exp_le_hyp_142 hs D D₁ h_eq_hyp_986 h_step_hyp_13426 h_step_hyp_17800 h_step_hyp_36186 hDz h_step_hyp_33960
    h_step_hyp_15732 h_step_hyp_33490 h_step_hyp_5774
  obtain ⟨hU, hA1, hA2, val_fld_2980, val_fld_5760, hF, h_eq_hyp_7876, h_eq_hyp_1298, h_step_hyp_10716, h_le_hyp_6354, h_le_hyp_11786, hT, hε0, prop_fld_734⟩ :=
    h_closed_hyp_32 c hc w sc g h_le_hyp_14146 hG e st m l L q₀ N Q H hC lo hi hst hhi Θ h_le_hyp_6188 h_step_hyp_55406 J σ' hσ1 h_le_hyp_11510 R h_le_hyp_668 B' Z h_step_hyp_11636
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := MatrixLinearNs1134.comp h_step_hyp_11636 (PolynomialRingsNs52.matrix_linear_eq_lem_9380 (Φ := Box Q) (Γ := Box N))
  have hB : MatrixLinearNs1134 B' := MatrixLinearNs1134.comp h_step_hyp_11636 (PolynomialRingsNs52.matrix_linear_eq_lem_9628 (Γ := Box Q) (Φ := Box N))
  obtain ⟨h_lt_hyp_750, h_step_hyp_57898, h_step_hyp_20550, -⟩ := hU s h_exp_le_hyp_142
  have h_step_hyp_16530 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h_le_hyp_11494 : (0 : ℝ) ≤ σ' := σ'.2
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hnx : norm_integral_eq_of_measurable_lem ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) ≤
      norm_integral_eq_of_measurable_lem ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z) + (sc.T ^ (c₁ + 3))⁻¹ := by
    have := ConvexMeasureNs1612.convex_measure_le_lem_3794 ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)))
      ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
    linarith
  have matrix_linear_eq_lem_12664 : ConvexMeasureConeNs2 B' (σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') := (closed_abs_eq_lem_2 B').1.smul σ' _ (convex_measure_eq_lem_6708 hB.1)
  have val_fld_5684 : ∀ u : ℤ, (|u| : ℝ) ≤ H → ∀ y : w.A.M.F,
      dist y (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z ⊞₂ σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹ →
      norm_integral_eq_of_measurable_lem y ≤ (1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) + 2 * σ' * sc.T := by
    intro u hu y hy
    have e1 := ConvexMeasureNs1116.convex_measure_le_lem_908 y (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z ⊞₂ σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
    have e2 := ConvexMeasureNs1612.combinatorics_graph_le_lem_520 (σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z) (σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
    rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_6884] at e2
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left (hU u hu).2.1 h_le_hyp_11494
    have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left hF h_le_hyp_11494
    linarith
  have h_le_hyp_4526 : 0 ≤ (k : ℝ) * σ' := by positivity
  have hfin := mul_le_mul_of_nonneg_left h_step_hyp_10716 h_le_hyp_4526
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := by linarith
  have matrix_linear_exists_lem_1318 : 0 ≤ hi := by linarith
  have abs_exists_of_submodule_lem_2 : 4 * hi ≤ k * σ' := by linarith
  have hn1 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z)) ≤ sc.T := h_eq_hyp_7876 (fun (z : Box N) (x : Pl ⊕ h_step_hyp_49496) => z (IsZmodEqPred30 e x))
  have hn2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B')) ≤ sc.T := h_eq_hyp_1298 (fun (z : Box Q) (x : Pl ⊕ h_step_hyp_49496) => z (IsZmodEqPred30 e x))
  have h_step_hyp_27298 : ((hi.toNNReal : ℝ≥0) : ℝ) * (2 * (20 * sc.T * (1 + Real.log (sc.T / (sc.T ^ (c₁ + 3))⁻¹)))) ≤ R := by
    rw [Real.coe_toNNReal _ matrix_linear_exists_lem_1318]
    have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith [sc.polynomial_rings_le_lem_1844]
    have e1 := mul_le_mul_of_nonneg_left h_le_hyp_6354 matrix_linear_exists_lem_1318
    have e2 : hi * sc.G ≤ (σ' + hi) * sc.G := mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_1506
    linarith
  have hlast := ConvexMeasureNs196.convex_measure_le_of_log_lem_14 (ConvexMeasureNs1116.convex_measure_eq_lem_3646 IsConvexMeasureExistsPred82.1 (fun (z : Box N) (x : Pl ⊕ h_step_hyp_49496) => z (IsZmodEqPred30 e x))) (ConvexMeasureNs1116.convex_measure_eq_lem_3646 hB.1 (fun (z : Box Q) (x : Pl ⊕ h_step_hyp_49496) => z (IsZmodEqPred30 e x)))
    (by linarith) hε0 prop_fld_734 hn1 hn2 hi.toNNReal h_step_hyp_27298
  obtain ⟨P, hPc, hPl⟩ : ∃ P : Fin (k + 1) → w.A.M.F,
      (∀ u : Fin k, P u.castSucc = σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z) ∧
      P (Fin.last k) = hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z) :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z))
      (fun u => σ' • (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν u) N).Y Z), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨CoreArithmeticNs2378, h_lt_hyp_1488, hQl⟩ : ∃ CoreArithmeticNs2378 : Fin (k + 1) → w.A.M.F, (∀ u : Fin k, CoreArithmeticNs2378 u.castSucc = σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ∧
      CoreArithmeticNs2378 (Fin.last k) = hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B') :=
    ⟨Fin.lastCases (motive := fun _ => w.A.M.F) (hi.toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e B'))
      (fun _ => σ' • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B'), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  obtain ⟨h_step_hyp_25908, h_step_hyp_60002, h_step_hyp_62400⟩ : ∃ h_step_hyp_25908 : Fin (k + 1) → ℝ, (∀ u : Fin k, h_step_hyp_25908 u.castSucc = 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹) ∧
      h_step_hyp_25908 (Fin.last k) = 1 + 4 * hi * (sc.T ^ (c₁ + 3))⁻¹ :=
    ⟨Fin.lastCases (motive := fun _ => ℝ) (1 + 4 * hi * (sc.T ^ (c₁ + 3))⁻¹)
      (fun _ => 1 + 3 * σ' * (sc.T ^ (c₁ + 3))⁻¹), fun u => Fin.lastCases_castSucc u, Fin.lastCases_last⟩
  have hP : ∀ u, ConvexMeasureConeNs2 Z (P u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact ConvexMeasureNs1116.convex_measure_eq_lem_6390 IsConvexMeasureExistsPred82.1 (fun (z : Box N) (x : Pl ⊕ h_step_hyp_49496) => z (IsZmodEqPred30 e x)) _
    | cast j => rw [hPc j]; exact (closed_abs_eq_lem_2 Z).1.smul σ' _ ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν j) N).fix Z IsConvexMeasureExistsPred82)
  have hQ : ∀ u, ConvexMeasureConeNs2 B' (CoreArithmeticNs2378 u) := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hQl]; exact ConvexMeasureNs1116.convex_measure_eq_lem_6390 hB.1 (fun (z : Box Q) (x : Pl ⊕ h_step_hyp_49496) => z (IsZmodEqPred30 e x)) _
    | cast j => rw [h_lt_hyp_1488 j]; exact matrix_linear_eq_lem_12664
  have h0 : ∀ u, dist (D.z u) (P u) ≤ e₀ := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [hPl]; exact h_step_hyp_33960
    | cast j => rw [hPc j]; exact hDz j
  have h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ CoreArithmeticNs2378 u) ≤ h_step_hyp_25908 u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      rw [hPl, hQl, h_step_hyp_62400, h_step_hyp_5774]
      refine le_trans hlast ?_
      rw [Real.coe_toNNReal _ matrix_linear_exists_lem_1318]
      linarith
    | cast j => rw [hPc j, h_lt_hyp_1488 j, h_step_hyp_60002 j, h_step_hyp_33490 j]; exact (hU (ν j) (h_step_hyp_12624 j)).2.2.2
  have core := MatrixLinearNs1108.matrix_linear_prop_of_inj_lem_28 hν hs h_step_hyp_11636 D D₁ h_eq_hyp_986 h_step_hyp_13426 h_step_hyp_17800 h_step_hyp_36186 P CoreArithmeticNs2378 hP hQ h0 h1
    ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o))) ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).Y Z)
    ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).fix Z IsConvexMeasureExistsPred82) ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) s N).mean Z IsConvexMeasureExistsPred82) h_lt_hyp_750
  have h_step_hyp_36922 : ∀ j : Fin k, norm_integral_eq_of_measurable_lem (D₁.z j.castSucc) ≤ h_step_hyp_25908 j.castSucc + 2 * σ' * sc.T := by
    intro j
    have e1 := h1 j.castSucc
    rw [hPc j, h_lt_hyp_1488 j, h_step_hyp_60002 j] at e1
    rw [h_step_hyp_60002 j]
    exact val_fld_5684 (ν j) (h_step_hyp_12624 j) _ e1
  have h_step_hyp_48514 : norm_integral_eq_of_measurable_lem (D₁.z (Fin.last k)) ≤ h_step_hyp_25908 (Fin.last k) + 2 * hi * sc.T := by
    have e1 := ConvexMeasureNs1116.convex_measure_le_lem_908 (D₁.z (Fin.last k)) (P (Fin.last k) ⊞₂ CoreArithmeticNs2378 (Fin.last k))
    have e2 := ConvexMeasureNs1612.combinatorics_graph_le_lem_520 (P (Fin.last k)) (CoreArithmeticNs2378 (Fin.last k))
    have matrix_linear_eq_lem_9940 : norm_integral_eq_of_measurable_lem (P (Fin.last k)) ≤ hi * sc.T := by
      rw [hPl, convex_measure_eq_lem_6884, Real.coe_toNNReal _ matrix_linear_exists_lem_1318]; exact mul_le_mul_of_nonneg_left hn1 matrix_linear_exists_lem_1318
    have matrix_linear_eq_lem_662 : norm_integral_eq_of_measurable_lem (CoreArithmeticNs2378 (Fin.last k)) ≤ hi * sc.T := by
      rw [hQl, convex_measure_eq_lem_6884, Real.coe_toNNReal _ matrix_linear_exists_lem_1318]; exact mul_le_mul_of_nonneg_left hn2 matrix_linear_exists_lem_1318
    linarith [h1 (Fin.last k)]
  have sums := ConvexMeasureNs1116.sum_le_lem_384 h_step_hyp_25908 (fun u => norm_integral_eq_of_measurable_lem (D₁.z u)) h_le_hyp_11494 hε0.le val_fld_2864 matrix_linear_exists_lem_1318 abs_exists_of_submodule_lem_2 h_step_hyp_60002 h_step_hyp_62400 h_step_hyp_36922 h_step_hyp_48514
  have h_ne_zero_hyp_980 := (ConvexMeasureNs1612.sum_le_lem_100 D₁ hp0).trans sums.2
  have matrix_linear_eq_zero_lem_1486 := ConvexMeasureNs1394.convex_measure_prop_lem_646 (k := k) (K := ((k + 1 : ℕ) : ℝ)) (M := Fintype.card σ) (c := c)
    (e₀ := e₀) (D := 4) schemes_curves_mem_lem_272 (Nat.cast_nonneg _) (by push_cast; exact le_refl _) (convex_measure_eq_zero_lem_728 _) h_step_hyp_57898 h_step_hyp_20550 hA1 hA2
    val_fld_2980 val_fld_5760 h_le_hyp_11786 hε0.le prop_fld_734 h_step_hyp_16530 hT he₀ (by norm_num) (by norm_num) (convex_measure_eq_zero_lem_728 _) hnx sums.1 h_ne_zero_hyp_980
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440
