module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs154ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1156ConvexMeasureEqPart2
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs878ProdConvexMeasure624Part2
import Proofs.CombinatoricsGraph.AnalyticZeroFreeConvexMeasureEq
import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1156

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries

variable {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' CoreArithmeticNs3504 : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (CoreArithmeticNs3504 α)]

theorem convex_measure_prop_of_zmod_lem_96 {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α))
    (ζ' : ∀ α, α ∈ ch → ZmodLogZmodStruct w sc (q' α) (a α))
    (X₁ : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) (E : ∀ k : σ × Fin N, towerBound → ZMod (CoreArithmeticNs3504 k.1))
    (X' : ∀ k : σ × Fin N, towerBound → ZMod (q' k.1)) (hU : MatrixLinearNs1134 (fun ω k => (X₁ k ω, E k ω, X' k ω)))
    (ρ : ℝ≥0) {δ : ℝ} (prop_fld_1244 : 0 ≤ δ)
    (hδ : ∀ (k : σ × Fin N) (hk : k.1 ∈ ch),
      dist ((J k.1).Y (zmodZmodDef_180 ch X₁ E X' k) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (X₁ k) (E k)))
        ((ζ' k.1 hk).Y (X' k) ⊞₂ ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (X₁ k) (E k))) ^ 2 ≤ δ) :
    dist (w.zmodDef_132 N J (zmodZmodDef_180 ch X₁ E X') ⊞₂ ρ • w.zmodDef_34 ch X₁ E)
        ((core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N =>
      if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂ ρ • w.zmodDef_34 ch X₁ E) ^ 2 ≤
      ((Fintype.card σ * N : ℕ) : ℝ) * δ := by
  obtain ⟨h_le_hyp_6386, h_step_hyp_58730⟩ := convex_measure_iff_lem_316.mp hU
  have h_step_hyp_34198 : ∀ k, MatrixLinearNs1134 (X₁ k) := fun k => (ConvexMeasureNs878.convex_measure_prop_lem_866 (h_le_hyp_6386 k)).1
  have h_step_hyp_15522 : ∀ k, MatrixLinearNs1134 (X' k) := fun k => (ConvexMeasureNs878.convex_measure_prop_lem_866 (ConvexMeasureNs878.convex_measure_prop_lem_866 (h_le_hyp_6386 k)).2.1).2.1
  have h_val_hyp_196 : ∀ k, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X₁ k) (E k)) := fun k =>
    PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9628 _
      (PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.prodAssoc _ _ _).symm) _ (h_le_hyp_6386 k))
  have h_eq_hyp_6392 : MatrixLinearNs1134 (fun ω k => (X₁ k ω, E k ω)) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (convex_measure_eq_lem_1394 fun _ => PolynomialRingsNs52.matrix_linear_eq_lem_9628) _
      (PolynomialRingsNs52.convex_measure_eq_lem_5558 (convex_measure_eq_lem_1394 fun _ => PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.prodAssoc _ _ _).symm) _ hU)
  have h_step_hyp_18228 : ∀ k, MatrixLinearNs1134 (zmodZmodDef_180 ch X₁ E X' k) :=
    (convex_measure_iff_lem_316.mp (convex_measure_eq_of_zmod_lem_274 (ch := ch) X₁ E X' hU)).1
  have hA : ∀ k, ConvexMeasureConeNs2 (fun ω => (X₁ k ω, E k ω, X' k ω)) ((J k.1).Y (zmodZmodDef_180 ch X₁ E X' k)) ∧
      ((J k.1).Y (zmodZmodDef_180 ch X₁ E X' k)).integrable_integral_eq_of_tendsto_lem = 0 := fun k =>
    ⟨ConvexMeasureConeNs2.mono ((J k.1).fix _ (h_step_hyp_18228 k)) fun ω ω' h => by
        simp only [Prod.mk.injEq] at h
        simp only [zmodZmodDef_180, h.1, h.2.1, h.2.2],
      (J k.1).mean _ (h_step_hyp_18228 k)⟩
  have hB : ∀ k, ConvexMeasureConeNs2 (fun ω => (X₁ k ω, E k ω, X' k ω))
      (if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ∧
      (if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)).integrable_integral_eq_of_tendsto_lem = 0 := by
    intro k
    split_ifs with h
    · exact ⟨ConvexMeasureConeNs2.mono ((ζ' k.1 h).fix _ (h_step_hyp_15522 k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          exact e.2.2,
        (ζ' k.1 h).mean _ (h_step_hyp_15522 k)⟩
    · exact ⟨ConvexMeasureConeNs2.mono ((J k.1).fix _ (h_step_hyp_34198 k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          exact e.1,
        (J k.1).mean _ (h_step_hyp_34198 k)⟩
  have hC : ∀ k, ConvexMeasureConeNs2 (fun ω => (X₁ k ω, E k ω, X' k ω))
      (if k.1 ∈ ch then ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (X₁ k) (E k)) else (0 : w.A.M.F)) ∧
      (if k.1 ∈ ch then ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (X₁ k) (E k)) else (0 : w.A.M.F)).integrable_integral_eq_of_tendsto_lem = 0 := by
    intro k
    split_ifs with h
    · exact ⟨ConvexMeasureConeNs2.mono ((ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) ρ).fix _ (h_val_hyp_196 k)) fun ω ω' e => by
          simp only [Prod.mk.injEq] at e
          simp only [mvpoly_poly_eq_lem_28, e.1, e.2.1],
        (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) ρ).mean _ (h_val_hyp_196 k)⟩
    · exact ⟨PolynomialRingsNs52.convex_measure_eq_lem_4236 _, PolynomialRingsNs52.convex_measure_eq_zero_lem_180⟩
  have hAC : ∀ k, ConvexMeasureConeNs2 (fun ω => (X₁ k ω, E k ω, X' k ω))
      ((J k.1).Y (zmodZmodDef_180 ch X₁ E X' k) ⊞₂
        (if k.1 ∈ ch then ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (X₁ k) (E k)) else (0 : w.A.M.F))) ∧
      ((J k.1).Y (zmodZmodDef_180 ch X₁ E X' k) ⊞₂
        (if k.1 ∈ ch then ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (X₁ k) (E k)) else (0 : w.A.M.F))).integrable_integral_eq_of_tendsto_lem = 0 :=
    fun k => ⟨ConvexMeasureNs1908.convex_measure_eq_lem_178 (hA k).1 (hC k).1, by rw [FilteredRingGrading.convex_measure_eq_lem_1062, (hA k).2, (hC k).2, add_zero]⟩
  have hBC : ∀ k, ConvexMeasureConeNs2 (fun ω => (X₁ k ω, E k ω, X' k ω))
      ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
        (if k.1 ∈ ch then ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (X₁ k) (E k)) else (0 : w.A.M.F))) ∧
      ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
        (if k.1 ∈ ch then ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (X₁ k) (E k)) else (0 : w.A.M.F))).integrable_integral_eq_of_tendsto_lem = 0 :=
    fun k => ⟨ConvexMeasureNs1908.convex_measure_eq_lem_178 (hB k).1 (hC k).1, by rw [FilteredRingGrading.convex_measure_eq_lem_1062, (hB k).2, (hC k).2, add_zero]⟩
  have hcell := convex_measure_mem_of_zmod_lem_4 (w := w) (ch := ch) X₁ E h_eq_hyp_6392 ρ
  have h_eq_hyp_3608 : w.zmodDef_132 N J (zmodZmodDef_180 ch X₁ E X') =
      core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N => (J k.1).Y (zmodZmodDef_180 ch X₁ E X' k) := rfl
  have submoduleDef_132 := (IsMvpolyPolyEqPred34 h_step_hyp_58730 (fun k => ⟨(hA k).2, (hA k).1⟩) (fun k => ⟨(hC k).2, (hC k).1⟩)).1
  have polynomialRingsDef_984 := (IsMvpolyPolyEqPred34 h_step_hyp_58730 (fun k => ⟨(hB k).2, (hB k).1⟩) (fun k => ⟨(hC k).2, (hC k).1⟩)).1
  rw [hcell, h_eq_hyp_3608, submoduleDef_132, polynomialRingsDef_984, sum_eq_lem_2044 w.A h_step_hyp_58730 _ _ hAC hBC]
  calc ∑ k : σ × Fin N, dist ((J k.1).Y (zmodZmodDef_180 ch X₁ E X' k) ⊞₂
          (if k.1 ∈ ch then ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (X₁ k) (E k)) else (0 : w.A.M.F)))
        ((if h : k.1 ∈ ch then (ζ' k.1 h).Y (X' k) else (J k.1).Y (X₁ k)) ⊞₂
          (if k.1 ∈ ch then ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (X₁ k) (E k)) else (0 : w.A.M.F))) ^ 2
        ≤ ∑ _k : σ × Fin N, δ := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hk : k.1 ∈ ch
          · simp only [hk, ↓reduceIte, ↓reduceDIte]
            exact hδ k hk
          · have hr : zmodZmodDef_180 ch X₁ E X' k = X₁ k := by
              funext ω
              simp only [zmodZmodDef_180, hk, ↓reduceIte]
            simp only [hk, ↓reduceIte, ↓reduceDIte, hr, dist_self]
            norm_num
            exact prop_fld_1244
      _ = ((Fintype.card σ * N : ℕ) : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]

end ArtinDedekindLSeries.ConvexMeasureNs1156
