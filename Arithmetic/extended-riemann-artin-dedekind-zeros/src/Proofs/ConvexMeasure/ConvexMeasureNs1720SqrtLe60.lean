module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776
public import Proofs.ConvexMeasure.ConvexMeasureNs334ZmodEqPrime
public import Proofs.ConvexMeasure.ConvexMeasureNs334ConvexMeasureLe
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasure86
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureExists
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem sqrt_le_lem_60 {t P s : ℝ} (ht : 100 ≤ t) (hP : 1 ≤ P) (hs0 : 0 ≤ s) (hs : s ≤ t) :
    2 * ((P ^ 2 * t ^ 4)⁻¹ + Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s)) ≤ P⁻¹ := by
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have hP0 : 0 < P := by linarith
  set a : ℝ := (P * t)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have h_step_hyp_29500 : 1 ≤ P * t := by nlinarith
  have polynomial_rings_lt_lem_106 : a ≤ 1 := by rw [ha]; exact inv_le_one_of_one_le₀ h_step_hyp_29500
  have hE : (P ^ 2 * t ^ 4)⁻¹ = a ^ 2 * (t ^ 2)⁻¹ := by rw [ha]; ring
  have polynomial_rings_eq_lem_2624 : 0 < t ^ 2 := by positivity
  have hb1 : (t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hb : (t ^ 2)⁻¹ * (1 + s) ≤ 1 := by
    rw [inv_mul_le_iff₀ polynomial_rings_eq_lem_2624]
    nlinarith
  have core_arithmetic_prop_lem_2620 : 2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s ≤ (2 * a) ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
    rw [hE]
    nlinarith [h3, sq_nonneg a]
  have hsq : Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s) ≤ 2 * a :=
    calc Real.sqrt (2 * (P ^ 2 * t ^ 4)⁻¹ + 2 * (P ^ 2 * t ^ 4)⁻¹ * s) ≤ Real.sqrt ((2 * a) ^ 2) :=
          Real.sqrt_le_sqrt core_arithmetic_prop_lem_2620
      _ = 2 * a := Real.sqrt_sq (by positivity)
  have he : (P ^ 2 * t ^ 4)⁻¹ ≤ a := by
    rw [hE]
    calc a ^ 2 * (t ^ 2)⁻¹ ≤ a ^ 2 * 1 := mul_le_mul_of_nonneg_left hb1 (sq_nonneg a)
      _ = a * a := by ring
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left polynomial_rings_lt_lem_106 ha0.le
      _ = a := mul_one a
  have hti : 6 * t⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one matrix_linear_exists_lem_1318]
    linarith
  have core_arithmetic_eq_lem_23628 : 6 * a ≤ P⁻¹ := by
    rw [ha, mul_inv]
    calc 6 * (P⁻¹ * t⁻¹) = P⁻¹ * (6 * t⁻¹) := by ring
      _ ≤ P⁻¹ * 1 := mul_le_mul_of_nonneg_left hti (inv_nonneg.2 hP0.le)
      _ = P⁻¹ := mul_one _
  linarith

theorem convex_measure_le_lem_2392 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
        dist ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂
            IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
          ((matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₂, hIp⟩ := ConvexMeasureNs334.convex_measure_le_lem_1348 hS (2 * c₁ + 4)
  obtain ⟨c₃, h_eq_hyp_5880⟩ := ConvexMeasureNs334.convex_measure_le_lem_4024 hS (2 * c₁ + 4)
  refine ⟨max c₂ c₃, ?_⟩
  intro c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B' Z h_step_hyp_11636
  have hip := hIp c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z h_step_hyp_11636
  obtain ⟨Q₂, _, D, a₂, hU, ha₂, h_eq_hyp_2346, hd⟩ :=
    h_eq_hyp_5880 c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z h_step_hyp_11636
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have hB' : MatrixLinearNs1134 B' := (convex_measure_iff_lem_102.1 h_step_hyp_11636).1
  have hV : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (B' o) (Z o) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (convex_measure_eq_lem_6780 (Q := Q) (N := N)) _ h_step_hyp_11636
  set a := (IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) with h_step_hyp_1200
  have ha : a.integrable_integral_eq_of_tendsto_lem = 0 := (IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).mean _ hV
  have matrix_eq_lem_2288 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B' Z) a := by
    refine ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).fix _ hV).mono ?_
    intro ω ω' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    show IsZmodZmodEqPred20 (B' ω) (Z ω) = IsZmodZmodEqPred20 (B' ω') (Z ω')
    rw [h.1, h.2]
  have hcell : (matrixLinearDef_1364 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u N).Y Z = absDef_484 Z (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') := by
    unfold matrixLinearDef_1364
    rw [ConvexMeasureNs1988.convex_measure_eq_lem_4878 _ B' Z h_step_hyp_11636]
    show absDef_484 Z (a ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') = _
    rw [one_smul]
  have h_step_hyp_15028 := (ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_prop_lem_86 w.A hU
    (fun b : Box Q => ((fun α => ((b α).val : ZMod (Q₂ α))) : Box Q₂)) ha matrix_eq_lem_2288 ha₂ h_eq_hyp_2346 hd hip).2.2
  have hK : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hH : PlacedTensorLiouville.MatrixLinearNs370.H B' ≤ sc.T ^ 2 := by
    rw [log_card_eq_lem_12 hB', Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_fld_2 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  have h_exp_le_hyp_142 : Real.sqrt (PlacedTensorLiouville.MatrixLinearNs370.H B') ≤ sc.T :=
    calc Real.sqrt (PlacedTensorLiouville.MatrixLinearNs370.H B') ≤ Real.sqrt (sc.T ^ 2) := Real.sqrt_le_sqrt hH
      _ = sc.T := Real.sqrt_sq (by linarith)
  rw [hcell]
  refine h_step_hyp_15028.trans ?_
  have deriv_coeff_nat_deg_le_lem_6 : sc.T ^ (2 * c₁ + 4) = (sc.T ^ c₁) ^ 2 * sc.T ^ 4 := by ring
  rw [deriv_coeff_nat_deg_le_lem_6]
  exact sqrt_le_lem_60 hT (one_le_pow₀ val_fld_5822) (Real.sqrt_nonneg _) h_exp_le_hyp_142

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720
