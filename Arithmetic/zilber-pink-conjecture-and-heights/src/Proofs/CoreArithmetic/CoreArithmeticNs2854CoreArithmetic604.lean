import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart36

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176
open PlacedTensorLiouville.MatrixLinearNs370 (mvpoly_poly_eq_lem_28 ConvexMeasureNs752)

namespace CoreArithmeticNs1316
variable {Γ : Type}
theorem core_arithmetic_prop_lem_604 {E₁ E₂ E₃ E₄ : towerBound → Γ} (h : Indep (mvpoly_poly_eq_lem_28 E₄ E₃) (mvpoly_poly_eq_lem_28 E₂ E₁)) (h_step_hyp_11176 : Indep E₄ E₃) (h₂₁ : Indep E₂ E₁)
    (l : ConvexMeasureNs752 E₃ E₁) : ConvexMeasureNs752 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₄ E₃) (mvpoly_poly_eq_lem_28 E₂ E₁)) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₄ E₁) (mvpoly_poly_eq_lem_28 E₂ E₃)) := by
  have all : ∀ a b c d : Γ, card_abs_prod_le_lem (fun ω => (E₄ ω = a ∧ E₃ ω = b) ∧ E₂ ω = c ∧ E₁ ω = d) =
      card_abs_prod_le_lem (fun ω => E₄ ω = a) * card_abs_prod_le_lem (fun ω => E₁ ω = b) * (card_abs_prod_le_lem (fun ω => E₂ ω = c) * card_abs_prod_le_lem fun ω => E₁ ω = d) := fun a b c d => by
    have e := h.2.2 (a, b) (c, d)
    simp only [Prod.mk.injEq] at e
    rw [e, h_step_hyp_11176.2.2, h₂₁.2.2, l b]
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Prod.mk.injEq]
  refine (all a b c d).trans (Eq.trans ?_ ((all a d c b).symm.trans (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_zero_lem_322 fun ω => by tauto)))
  ring

theorem core_arithmetic_eq_lem_12090 (g : SchemesCurvesNs400) (E : towerBound → Γ) : convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 g E) = E :=
  funext fun ω => congrArg E (g.1.symm_apply_apply ω)
end CoreArithmeticNs1316
open CoreArithmeticNs1316

theorem core_arithmetic_eq_lem_18372 : IsCoreArithmeticEqPred244 := by
  intro K _ W Γ E x δ loc fix MatrixLinearNs2798
  have statement_type_bridge : ∀ a b : SchemesCurvesNs400, convex_measure_eq_lem_1760 a E = convex_measure_eq_lem_1760 b E → a • x = b • x := fun a b e => by
    have := fix (b⁻¹ * a) ((congrArg (convex_measure_eq_lem_1760 b⁻¹) e).trans (core_arithmetic_eq_lem_12090 b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have IsMatrixLePred24 : ∀ a b : SchemesCurvesNs400, Indep (convex_measure_eq_lem_1760 a E) (convex_measure_eq_lem_1760 b E) → dist (b • x) (a • x) ≤ δ := fun a b h => by
    have h' := h.convex_measure_eq_lem_1760 b⁻¹
    rw [core_arithmetic_eq_lem_12090] at h'
    have := MatrixLinearNs2798 (b⁻¹ * a) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h => ?_, fun g g' h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_prop_lem_604 loc (loc.convex_measure_eq_lem_1760 h)
    obtain ⟨g, I', lin_indep_submodule_disjoint_exists_lem, convex_measure_eq_lem_6174⟩ := MatrixLinearNs370.disjoint_exists_lem_6 I ∅
    rw [Finset.union_empty] at lin_indep_submodule_disjoint_exists_lem
    have hg := convex_measure_eq_lem_6174.combinatorics_graph_prop_of_disjoint_lem (Finset.disjoint_empty_left _) (Z := E) (by rwa [Finset.empty_union])
    rw [Finset.empty_union] at hg
    have d₁ := MatrixLinearNs2798 g (MatrixLinearNs370.convex_measure_prop_of_disjoint_lem_2 hg hE lin_indep_submodule_disjoint_exists_lem)
    have d₂ := IsMatrixLePred24 g h (MatrixLinearNs370.convex_measure_prop_of_disjoint_lem_2 hg hh lin_indep_submodule_disjoint_exists_lem)
    linarith [dist_triangle_right x (h • x) (g • x)]
  · have h' : Indep (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 (g' * g) E) (convex_measure_eq_lem_1760 g' E)) (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) E) := h
    have h_step_hyp_1726 : dist x (g' • x) ≤ δ :=
      MatrixLinearNs2798 g' (h'.mono (MatrixLinearNs370.CombinatoricsGraphNs104.inj_eq_lem_156 _ _) (MatrixLinearNs370.CombinatoricsGraphNs104.inj_eq_lem_156 _ _))
    have h_step_hyp_46000 : dist (g • x) ((g' * g) • x) ≤ δ :=
      IsMatrixLePred24 _ g (h'.mono (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _) (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _))
    obtain ⟨γ, hγ⟩ := MatrixLinearNs370.conj' (h'.1.mvpoly_poly_eq_lem_28 h'.2.1) (((loc.convex_measure_eq_lem_1760 (g' * g)).mvpoly_poly_eq_lem_28 loc).mvpoly_poly_eq_lem_28 ((loc.convex_measure_eq_lem_1760 g).mvpoly_poly_eq_lem_28 (loc.convex_measure_eq_lem_1760 g')))
      (core_arithmetic_prop_lem_604 h' (h₂₁.convex_measure_eq_lem_1760 g') h₂₁ (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6550 loc g'))
    have e₄ : γ • (g' * g) • x = (g' * g) • x :=
      (mul_smul γ _ x).symm.trans (statement_type_bridge _ _ (funext fun ω => congrArg (·.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (funext fun ω => congrArg (·.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x := (mul_smul γ _ x).symm.trans (statement_type_bridge _ _ (funext fun ω => congrArg (·.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := statement_type_bridge _ _ (funext fun ω => congrArg (·.2.2) (congrFun hγ ω))
    have box : ∀ (a : SchemesCurvesNs400) (y z : W.M.F), a • (y ⊞₂ z) = a • y ⊞₂ a • z := W.convex_measure_eq_lem_4974
    have diag : dist (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) = dist (x ⊞₂ g • x) (g' • x ⊞₂ (g' * g) • x) := by
      rw [← _root_.dist_smul γ (x ⊞₂ g • x), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist (x ⊞₂ z) (g' • x ⊞₂ z) ≤ δ := fun z =>
      (convex_measure_eq_lem_7224 _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist (y ⊞₂ g • x) (y ⊞₂ (g' * g) • x) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((convex_measure_eq_lem_7224 _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans h_step_hyp_1726
    have q := convexMeasureDef_116 (x ⊞₂ g • x) (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) (g' • x ⊞₂ (g' * g) • x)
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
