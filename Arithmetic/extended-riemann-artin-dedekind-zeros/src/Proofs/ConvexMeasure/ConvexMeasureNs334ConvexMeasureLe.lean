module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureNs1776
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureExists
public import Proofs.ConvexMeasure.ConvexMeasureNs2162ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs334

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem convex_measure_le_lem_4024 (hS : IsExpGaloisExistsPred) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      ConvexMeasureNs1776 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ (B' : towerBound → Box Q) (Z : towerBound → Box N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' Z) →
        ∃ (Q₂ : σ → ℕ) (_ : ∀ α, NeZero (Q₂ α)) (D : towerBound → Box Q₂) (a₂ : w.A.M.F),
          MatrixLinearNs1134 (fun o => (B' o, Z o, D o)) ∧ a₂.integrable_integral_eq_of_tendsto_lem = 0 ∧
          ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (fun o => D o + (fun α => ((B' o α).val : ZMod (Q₂ α)))) Z) a₂ ∧
          dist ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂
              IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) (a₂ ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨cS, hN⟩ := ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs2162.convex_measure_le_lem_758 hS c₁
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := ArtinDedekindLSeries.PolynomialRingsNs34.convex_measure_exists_lem_182 hS (max cS 1) (le_max_right _ _)
  refine ⟨max cS mvpoly_poly_coeff_le_lem_92, fun c hc w sc g hR hG Pl h_step_hyp_49496 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_closed_hyp_32 J u hu B' Z h_step_hyp_11636 => ?_⟩
  obtain ⟨sc₂, Q₂, hQ₂, J₂, hω, hn, hlo, hY, hT, he, hG₂, hτ, hR₂, matrix_linear_eq_lem_5150, diff_on_diff_exists_lem_8, val_fld_2332⟩ :=
    hC c (le_of_max_le_right hc) w sc g hR hG e st m l L q₀ N Q H h_closed_hyp_32
  have hle : ∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α := by
    intro α
    have hpos : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have h_abs_le_hyp_186 : (Q α : ℝ) ≤ Real.exp (sc.T / 100) := by
      rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr (h_closed_hyp_32.log_fld_2 α)
    have val_fld_2864 : (0 : ℝ) ≤ sc.T ^ c := pow_nonneg (by linarith [sc.artin_galois_le_lem_1846]) c
    exact (mul_le_mul_of_nonneg_right h_abs_le_hyp_186 val_fld_2864).trans (matrix_linear_eq_lem_5150 α)
  obtain ⟨D, hD, h_le_hyp_12454⟩ := sum_eq_zero_of_submodule_card_lem (Box Q₂) h_step_hyp_11636.1
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 D (mvpoly_poly_eq_lem_28 B' Z)) := convex_measure_iff_lem_102.2 ⟨hD, h_step_hyp_11636, h_le_hyp_12454⟩
  have hU : MatrixLinearNs1134 (fun o => (B' o, Z o, D o)) :=
    hP.comp (convex_measure_eq_lem_4216 ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)))
  have h_coeff_eq_hyp_48 := Indep.wittSubspaceDef_454 hD h_le_hyp_12454
    (fun combinatoricsGraphDef_40 : Box Q × Box N => Equiv.addRight (fun α => ((combinatoricsGraphDef_40.1 α).val : ZMod (Q₂ α))))
  have hV : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => D o + fun α => ((B' o α).val : ZMod (Q₂ α))) Z) :=
    convex_measure_iff_lem_102.2 ⟨h_coeff_eq_hyp_48.1, CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_step_hyp_11636,
      Indep.mono h_coeff_eq_hyp_48.2 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 B' Z) (fun combinatoricsGraphDef_40 : Box Q × Box N => combinatoricsGraphDef_40.2))⟩
  have hW : MatrixLinearNs1134 (fun o => IsZmodZmodEqPred20 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) :=
    hV.comp convex_measure_eq_lem_6780
  refine ⟨Q₂, hQ₂, D, (IsZmodZmodEqPred6 e (fun α => (J₂ α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y
    (fun o => IsZmodZmodEqPred20 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)), hU,
    (IsZmodZmodEqPred6 e (fun α => (J₂ α).toArtinGaloisNs814.toConvexMeasureNs1988) u).mean _ hW, ?_, ?_⟩
  · exact ConvexMeasureConeNs2.mono ((IsZmodZmodEqPred6 e (fun α => (J₂ α).toArtinGaloisNs814.toConvexMeasureNs1988) u).fix _ hW)
      (fun o o' h => congrArg (fun p : Box Q₂ × Box N => IsZmodZmodEqPred20 p.1 p.2) h)
  · exact hN c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H h_closed_hyp_32 J u hu sc₂ Q₂ J₂
      hω hn hlo hY hT he hG₂ hτ (max cS 1) (le_max_left _ _) hR₂ hle diff_on_diff_exists_lem_8 val_fld_2332 B' Z D hU

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs334
