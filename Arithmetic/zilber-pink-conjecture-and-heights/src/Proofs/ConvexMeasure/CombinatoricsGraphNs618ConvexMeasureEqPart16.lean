module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart26
public import Proofs.ConvexMeasure.ConvexMeasureConeNs2ConvexMeasureEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureExistsPart5
public import Proofs.ConvexMeasure.MatrixLinearNs370SurjZmodLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart56

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime]

theorem convex_measure_eq_of_zmod_lem_410 {n j : ℕ} (hj : j ≤ n) (E₁ E₂ : towerBound → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    zmodZmodDef p j ∘ absZmodDef_14 E₁ E₂ v = absZmodDef_14 (zmodZmodDef p j ∘ E₁) (zmodZmodDef p j ∘ E₂) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s =>
    funext ω
    simp only [Function.comp, absZmodDef_14]
    rw [zmod_le_lem_42 hj, zmod_le_lem_74 hj]
    congr 2
    unfold zmodZmodDef
    rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)]

theorem convex_measure_eq_of_zmod_lem_36 {n j : ℕ} (E₁ E₂ : towerBound → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    zmodZmodDef p j ∘ absZmodDef_26 E₁ E₂ v = absZmodDef_26 (p := p) (zmodZmodDef p j ∘ E₁) (zmodZmodDef p j ∘ E₂) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => rfl

theorem measurable_eq_zero_lem_2 {η l : ℝ} (h_le_hyp_860 : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) :
    Measurable ((lo η l).toNNReal • convexMeasureDef_566 η l) ∧ (∀ μ, ((lo η l).toNNReal • convexMeasureDef_566 η l) μ ≤ (lo η l).toNNReal) ∧
      ∀ μ ∉ matrix_linear_eq_lem_80 p, ((lo η l).toNNReal • convexMeasureDef_566 η l) μ = 0 := by
  refine ⟨(measurable_const.indicator measurableSet_Ioo).const_smul _, fun μ => ?_, fun μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, convexMeasureDef_566]
    by_cases h : μ ∈ coreArithmeticDef_804 η l
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  · have : μ ∉ coreArithmeticDef_804 η l := fun h => hμ (h_le_hyp_860 h)
    simp [convexMeasureDef_566, Set.indicator_of_notMem this]

variable {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ} {N : Finset (OnePoint (ZMod p))}
  {E₁ E₂ : towerBound → ZMod (p ^ n)}

theorem convex_measure_eq_of_zmod_lem_10 {η l : ℝ} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (h_le_hyp_860 : coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p) (L : WittSubspaceNs138 D η l) {m : ℕ}
    (hm : m < n) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) :
    zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) ((lo η l).toNNReal • convexMeasureDef_566 η l)) (IsPrimeZmodLtPred4 m ((lo η l).toNNReal • convexMeasureDef_566 η l)) E₁ E₂ v =
      (lo η l).toNNReal • convexMeasureDef_462 (L.G (m + 1)) ((L.G m).up (m + 1)) (zmodZmodDef p (m + 1) ∘ E₁) (zmodZmodDef p (m + 1) ∘ E₂) v := by
  obtain ⟨hmeas, supp_coeff_le_of_mvpoly_poly_lem_80, h_mem_hyp_1406⟩ := measurable_eq_zero_lem_2 h_le_hyp_860
  have hU := (matrix_linear_prop_of_zmod_lem_22 (p := p) hE v).1
  have h1 : MatrixLinearNs1134 (absZmodDef_14 E₁ E₂ v) := MatrixLinearNs1134.computable_eq_lem_10 hU
  have h2 : MatrixLinearNs1134 (absZmodDef_26 E₁ E₂ v) := MatrixLinearNs1134.snd hU
  unfold zmodDef_164 convexMeasureDef_462
  rw [convex_measure_eq_of_measurable_lem_34 S hmeas ⟨_, supp_coeff_le_of_mvpoly_poly_lem_80⟩ hm h1, convex_measure_eq_of_measurable_lem_34 S hmeas ⟨_, supp_coeff_le_of_mvpoly_poly_lem_80⟩ hm.le h2, convex_measure_eq_zero_lem_654 h_mem_hyp_1406,
    S.matrix_linear_eq_lem_7334 (measurable_subset_lem h_le_hyp_860) _ hm h1, S.matrix_linear_eq_lem_7334 (measurable_subset_lem h_le_hyp_860) _ hm.le h2, convex_measure_eq_lem_5054]
  congr 2
  · show S.Z (convexMeasureDef_566 η l) (m + 1) (zmodZmodDef p (m + 1) ∘ absZmodDef_14 E₁ E₂ v) = _
    rw [convex_measure_eq_of_zmod_lem_410 hm, S.link η l h h_le_hyp_860 L (m + 1) _ (by rw [← convex_measure_eq_of_zmod_lem_410 hm]; exact ConvexMeasureNs1282.convex_measure_le_lem_882 hm h1)]
  · show S.Z (convexMeasureDef_566 η l) m (zmodZmodDef p m ∘ absZmodDef_26 E₁ E₂ v) = L.G m (zmodZmodDef p m ∘ absZmodDef_26 (zmodZmodDef p (m + 1) ∘ E₁) (zmodZmodDef p (m + 1) ∘ E₂) v)
    rw [S.link η l h h_le_hyp_860 L m _ (ConvexMeasureNs1282.convex_measure_le_lem_882 hm.le h2)]
    congr 1
    induction v using OnePoint.rec with
    | infty => funext ω; exact (zmod_iff_lem_56 (Nat.le_succ m) hm _).symm
    | coe s => funext ω; exact (zmod_iff_lem_56 (Nat.le_succ m) hm _).symm

end AnalyticZeroFree.Cone
