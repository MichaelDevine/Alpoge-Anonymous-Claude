module
public import Proofs.MatrixLinear.CombinatoricsGraphNs618MatrixAbs6
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart58
public import Proofs.ConvexMeasure.WittSubspaceNs122ConvexMeasureEqPart4
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs218
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}

def zmodDef_182 (D : ConvexMeasureNs90 W) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : towerBound → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.range n) (fun i => D.zmod_eq_of_measurable_lem_2 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) (absZmodDef_14 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v)) ⊞₂
    core_arithmetic_prop_lem_1546 (Finset.range n) fun i => D.zmod_eq_of_measurable_lem_2 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i)) (absZmodDef_26 (zmodZmodDef_58 p i ∘ E₁) (zmodZmodDef_58 p i ∘ E₂) v)

theorem convex_measure_eq_lem_7328 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (i : ℕ) : ConvexMeasureNs1140 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
  by_cases h : μ ∈ matrix_linear_eq_lem_80 p
  · rw [Set.indicator_of_mem h]; exact hB i μ
  · rw [Set.indicator_of_notMem h]; exact zero_le

variable [W.IsDense] (S : WittSubspaceNs1120 D)

theorem zmod_le_lem_66 {n : ℕ} (E : towerBound → ZMod (p ^ n)) : zmodZmodDef p n ∘ E = E := by
  funext ω
  simp [zmodZmodDef, ZMod.natCast_zmod_val]

theorem convex_measure_prop_of_zmod_lem_258 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    ConvexMeasureConeNs2 E (primeZmodDef_20 S n a E) := by
  have h := (convex_measure_eq_lem_5850 S ha le_rfl hE).1
  rwa [zmod_le_lem_66] at h

theorem convex_measure_prop_of_zmod_lem_306 {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 (n + 1) a) (hc : ConvexMeasureNs1910 (n + 1) c)
    {E₁ E₂ : towerBound → ZMod (p ^ (n + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) :
    MatrixLinearNs370.MatrixLinearExpansionNs (zmodDef_30 W (n + 1) ![E₁, E₂]) (zmodDef_164 S (n + 1) a c E₁ E₂ v) (zmodDef_182 D (n + 1) a c E₁ E₂ v) := by
  have h_step_hyp_57612 : MatrixLinearNs1134 fun ω α => ![E₁, E₂] α ω := MatrixLinearNs1134.matrix_linear_exists_lem_356 hE
  have hl := (matrix_linear_prop_of_zmod_lem_22 (p := p) hE v).1
  have hp : 3 ≤ p := le_trans (by norm_num) S.val_fld_5902
  let γ : Fin 2 → ℕ → ℝ → ℝ≥0 := ![fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i), fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i)]
  let x : Fin 2 → W.M.F := ![primeZmodDef_20 S (n + 1) a (absZmodDef_14 E₁ E₂ v), primeZmodDef_20 S (n + 1) c (absZmodDef_26 E₁ E₂ v)]
  have hγ : ∀ α i, ConvexMeasureNs1140 p (γ α i) := by
    intro α i
    fin_cases α
    · exact convex_measure_eq_lem_7328 ha i
    · exact convex_measure_eq_lem_7328 hc i
  have hx : ∀ α, ConvexMeasureConeNs2 (matrix_linear_prop_of_mvpoly_poly_lem_16 (matrixAbsDef_6 (n + 1) v α) ![E₁, E₂]) (x α) := by
    intro α
    fin_cases α
    · simpa [x, matrix_linear_eq_of_zmod_lem_186] using convex_measure_prop_of_zmod_lem_258 S ha hl.computable_eq_lem_10
    · simpa [x, matrix_linear_eq_of_zmod_lem_66] using convex_measure_prop_of_zmod_lem_258 S hc hl.snd
  have h_step_hyp_47996 : ∀ α, MatrixLinearNs370.MatrixLinearExpansionNs (matrixDerivDef_4 W (n + 1) (matrix_linear_prop_of_mvpoly_poly_lem_16 (matrixAbsDef_6 (n + 1) v α) ![E₁, E₂])) (x α)
      (convexMeasureDef_818 D (n + 1) (γ α) (matrix_linear_prop_of_mvpoly_poly_lem_16 (matrixAbsDef_6 (n + 1) v α) ![E₁, E₂])) := by
    intro α
    fin_cases α
    · simpa [x, γ, matrix_linear_eq_of_zmod_lem_186] using convex_measure_eq_lem_6038 S ha hl.computable_eq_lem_10
    · simpa [x, γ, matrix_linear_eq_of_zmod_lem_66] using convex_measure_eq_lem_6038 S hc hl.snd
  have key := artin_galois_eq_lem_7100 h_step_hyp_57612 (matrixAbsDef_6 (n + 1) v) (matrix_det_eq_of_zmod_lem_2 _ v) γ hγ x hx h_step_hyp_47996 hp
  rw [ConvexMeasureNs878.convex_measure_eq_lem_4176, ConvexMeasureNs878.convex_measure_eq_lem_4176] at key
  simpa [x, γ, zmodDef_164, convexMeasureDef_462, zmodDef_182, matrix_linear_eq_of_zmod_lem_74 (Nat.succ_pos n),
    matrix_linear_eq_of_zmod_lem_100 (Nat.succ_pos n)] using key

end AnalyticZeroFree.Cone.ConvexMeasureNs218
