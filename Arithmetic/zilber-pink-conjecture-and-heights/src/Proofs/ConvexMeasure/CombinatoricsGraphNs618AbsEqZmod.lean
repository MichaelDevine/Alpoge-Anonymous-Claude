module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618AbsLePred164
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CombinatoricsGraphNs282
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixLinearLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1870
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureFrameNs

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] (D : ConvexMeasureNs90 W)

theorem abs_eq_of_zmod_lem (v : OnePoint (ZMod p)) : IsSuppSubsetPred2 p 2 (absZmodDef_34 v) := by
  intro i hi
  cases v with
  | infty =>
    have := Finsupp.support_single_subset hi
    simp_all
  | coe c =>
    have h := Finsupp.support_add hi
    rcases Finset.mem_union.1 h with h | h
    · have := Finsupp.support_single_subset h
      simp_all
    · have := Finsupp.support_single_subset (Finsupp.support_smul h)
      simp_all

theorem log_zmod_eq_lem {e₁ e₂ : towerBound → ZMod p} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂)) :
    ∃ B : ConvexMeasureNs198 p W.M, B.m.real Set.univ = Real.log p ∧
      ∀ γ, ConvexMeasureNs1140 p γ → (∀ c : ZMod p, ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ c = D.zmod_eq_of_measurable_lem_2 γ fun ω => e₁ ω + c * e₂ ω) ∧
        ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B γ OnePoint.infty = D.zmod_eq_of_measurable_lem_2 γ e₂ := by
  set E : Fin 2 → towerBound → ZMod p := ![e₁, e₂] with h_step_hyp_46612
  have hE : MatrixLinearNs1134 fun ω α => E α ω := by
    have h := he.comp (convex_measure_eq_lem_4216 (finTwoArrowEquiv (ZMod p)).symm)
    convert h using 1
    funext ω α
    fin_cases α <;> simp [h_step_hyp_46612, finTwoArrowEquiv]
  obtain ⟨IsCoreArithmeticEqPred2670, h_coeff_nat_deg_eq_hyp_2⟩ := MatrixLinearNs1134.matrix_linear_eq_lem_10900 hE
  obtain ⟨B, val_fld_3706, hF, -, -⟩ := D.sum_zmod_ne_zero_lem_4 hE h_coeff_nat_deg_eq_hyp_2
  refine ⟨B, by rw [val_fld_3706]; exact D.log_eq_zero_lem_28.2.2, fun γ hγ => ⟨fun c => ?_, ?_⟩⟩
  · rw [ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16, hF γ _ hγ (matrix_linear_ne_zero_of_zmod_lem_20 _) (abs_eq_of_zmod_lem _)]
    congr 1
    funext ω
    simp [Fin.sum_univ_two, absZmodDef_34, e, h_step_hyp_46612, Finsupp.single_apply]
  · rw [ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16, hF γ _ hγ (matrix_linear_ne_zero_of_zmod_lem_20 _) (abs_eq_of_zmod_lem _)]
    congr 1
    funext ω
    simp [Fin.sum_univ_two, absZmodDef_34, e, h_step_hyp_46612, Finsupp.single_apply]

theorem zmod_eq_lem_378 {k : ℕ} (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : ConvexMeasureNs1140 p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (h_mem_hyp_2180 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) {e₁ e₂ : towerBound → ZMod p} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂))
    (s : ℤ) :
    dist (IsConvexMeasureExistsPred82 p (ConvexMeasureNs64.coreArithmeticDef_22 k) (fun v => D.zmod_eq_of_measurable_lem_2 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s)
        ((k : ℝ≥0) • (D.zmod_eq_of_measurable_lem_2 (convex_measure_eq_lem_5644 k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.zmod_eq_of_measurable_lem_2 (f - convex_measure_eq_lem_5644 k f) e₂)) ≤
      2 * k * hi * √(Real.log p) / p := by
  obtain ⟨B, hm, hl⟩ := log_zmod_eq_lem D he
  have hc : Function.Injective fun i : Fin k => ((ConvexMeasureNs64.coreArithmeticDef_22 k i : ℤ) : ZMod p) :=
    ConvexMeasureNs64.inj_eq_lem_146 (ZMod p) p hkp
  have hN : (CoreArithmeticNs2200.convexMeasureDef_14 p (ConvexMeasureNs64.coreArithmeticDef_22 k)).card = k := CoreArithmeticNs2200.card_zmod_eq_lem_24 hc
  have h_step_hyp_27358 : IsConvexMeasureExistsPred82 p (ConvexMeasureNs64.coreArithmeticDef_22 k) (fun v => D.zmod_eq_of_measurable_lem_2 f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s =
      zmodDef_6 p (CoreArithmeticNs2200.convexMeasureDef_14 p (ConvexMeasureNs64.coreArithmeticDef_22 k)) (ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B f) (CoreArithmeticNs2200.coreArithmeticDef_22 p s) := by
    apply CoreArithmeticNs2200.combinatorics_graph_eq_of_zmod_lem_4
    intro i
    show ConvexMeasureFrameNs.matrix_linear_prop_of_mvpoly_poly_lem_16 B f ((((ConvexMeasureNs64.coreArithmeticDef_22 k i : ℤ) : ZMod p)) : OnePoint (ZMod p)) = _
    rw [(hl f hf).1]
    congr 1
    funext ω
    simp only [ConvexMeasureNs64.coreArithmeticDef_22]
    push_cast
    ring
  rw [h_step_hyp_27358, ← (hl _ (convex_measure_eq_lem_2158 k hf)).1, ← (hl _ (convex_measure_lt_lem_112 k hf)).2]
  have h := log_card_le_lem_76 B (CoreArithmeticNs2200.convexMeasureDef_14 p (ConvexMeasureNs64.coreArithmeticDef_22 k)) (by omega) (s : ZMod p) hm hf hfμ hhi h_mem_hyp_2180
  rw [hN] at h
  exact h

end AnalyticZeroFree.ConvexMeasureNs1870
