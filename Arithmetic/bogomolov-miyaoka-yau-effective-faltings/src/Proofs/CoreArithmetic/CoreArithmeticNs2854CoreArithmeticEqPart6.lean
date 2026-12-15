import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmetic604
import Proofs.CoreArithmetic.CoreArithmeticNs2854CombinatoricsGraphEqPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs1316
open PlacedTensorLiouville.MatrixLinearNs370 (mvpoly_poly_eq_lem_28 IsPrimeLePred116)
open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 (convex_measure_eq_lem_7102 inj_eq_lem_156 core_arithmetic_eq_lem_17244)

theorem core_arithmetic_eq_lem_10760 : IsCoreArithmeticEqPred1256 := by
  intro exchange K _ W Γ E I₀ x δ ind fix MatrixLinearNs2798
  classical
  have loc := ind.1
  have statement_type_bridge : ∀ a b : SchemesCurvesNs400, WittSubspacePointsNs4 I₀ a → WittSubspacePointsNs4 I₀ b → convex_measure_eq_lem_1760 a E = convex_measure_eq_lem_1760 b E → a • x = b • x := fun a b matrixLinearDef_800 coreArithmeticDef_352 e => by
    have := fix (b⁻¹ * a) (coreArithmeticDef_352.core_arithmetic_eq_lem_90.mul matrixLinearDef_800) ((congrArg (convex_measure_eq_lem_1760 b⁻¹) e).trans (core_arithmetic_eq_lem_12090 b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have IsMatrixLePred24 : ∀ a b : SchemesCurvesNs400, WittSubspacePointsNs4 I₀ a → WittSubspacePointsNs4 I₀ b → Indep (convex_measure_eq_lem_1760 a E) (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 b E) (IsPrimeLePred116 I₀)) →
      dist (b • x) (a • x) ≤ δ := fun a b matrixLinearDef_800 coreArithmeticDef_352 h => by
    have h' : Indep (convex_measure_eq_lem_1760 (b⁻¹ * a) E) (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 b⁻¹ (convex_measure_eq_lem_1760 b E)) (convex_measure_eq_lem_1760 b⁻¹ (IsPrimeLePred116 I₀))) := h.convex_measure_eq_lem_1760 b⁻¹
    rw [core_arithmetic_eq_lem_12090, coreArithmeticDef_352.core_arithmetic_eq_lem_90] at h'
    have := MatrixLinearNs2798 (b⁻¹ * a) (coreArithmeticDef_352.core_arithmetic_eq_lem_90.mul matrixLinearDef_800) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h val_fld_1420 => ?_, fun g g' convex_measure_eq_lem_6468 h_step_hyp_49424 h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_prop_lem_604 loc (loc.convex_measure_eq_lem_1760 h)
    obtain ⟨g, I', lin_indep_submodule_disjoint_exists_lem, convex_measure_eq_lem_6174⟩ := MatrixLinearNs370.disjoint_exists_lem_6 (I \ I₀) I₀
    rw [Finset.disjoint_union_right] at lin_indep_submodule_disjoint_exists_lem
    have sub : (I : Set CombinatoricsGraphNs16) ⊆ (I₀ ∪ I \ I₀ : Finset CombinatoricsGraphNs16) :=
      Finset.coe_subset.2 fun n hn => by
        rw [Finset.union_sdiff_self_eq_union]
        exact Finset.mem_union_right _ hn
    obtain ⟨convex_measure_eq_lem_6468, free⟩ := exchange E I₀ _ I' g (Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, lin_indep_submodule_disjoint_exists_lem.2.symm⟩) lin_indep_submodule_disjoint_exists_lem.1
      (hE.mono sub) convex_measure_eq_lem_6174 ind
    have copy : ∀ E' : towerBound → Γ, DependsOn E' (I : Set CombinatoricsGraphNs16) → Indep (convex_measure_eq_lem_1760 g E) (mvpoly_poly_eq_lem_28 E' (IsPrimeLePred116 I₀)) := fun E' d =>
      free.mono (core_arithmetic_eq_lem_17244 _) fun _ _ e => Prod.ext (combinatorics_graph_eq_lem_6060 (d.mono sub) _ _ e) (combinatorics_graph_eq_lem_6060
        ((MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I₀).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)
    exact (dist_triangle_right _ _ _).trans
      ((add_le_add (MatrixLinearNs2798 g convex_measure_eq_lem_6468 (copy E hE)) (IsMatrixLePred24 g h convex_measure_eq_lem_6468 val_fld_1420 (copy _ hh))).trans_eq (two_mul δ).symm)
  · have h' : Indep (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 (g' * g) E) (convex_measure_eq_lem_1760 g' E)) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) E) (IsPrimeLePred116 I₀)) := h
    have h_step_hyp_1726 : dist x (g' • x) ≤ δ := MatrixLinearNs2798 g' h_step_hyp_49424 (h'.mono (inj_eq_lem_156 _ _) fun _ _ e =>
      Prod.ext (congrArg (·.1.2) e :) (congrArg (·.2) e :))
    have h_step_hyp_46000 : dist (g • x) ((g' * g) • x) ≤ δ := IsMatrixLePred24 _ g (h_step_hyp_49424.mul convex_measure_eq_lem_6468) convex_measure_eq_lem_6468 (h'.mono (convex_measure_eq_lem_7102 _ _) fun _ _ e =>
      Prod.ext (congrArg (·.1.1) e :) (congrArg (·.2) e :))
    have two : Indep (convex_measure_eq_lem_1760 g E) E := h₂₁.mono (core_arithmetic_eq_lem_17244 _) (convex_measure_eq_lem_7102 _ _)
    have four := (h'.convex_measure_eq_lem_18 (h₂₁.convex_measure_eq_lem_18 ind).1).1
    have matrix_linear_eq_lem_13988 : Indep (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 (g' * g) E) E) (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) (convex_measure_eq_lem_1760 g' E))) (IsPrimeLePred116 I₀) :=
      four.mono (fun _ _ e => Prod.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.2) e))
        (Prod.ext (congrArg (·.2.1) e) (congrArg (·.1.2) e))) (core_arithmetic_eq_lem_17244 _)
    obtain ⟨γ, hγ⟩ := MatrixLinearNs370.conj' (four.1.mvpoly_poly_eq_lem_28 four.2.1) (matrix_linear_eq_lem_13988.1.mvpoly_poly_eq_lem_28 matrix_linear_eq_lem_13988.2.1)
      (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_prop_lem_172 four matrix_linear_eq_lem_13988 (core_arithmetic_prop_lem_604 (h'.mono (core_arithmetic_eq_lem_17244 _) (convex_measure_eq_lem_7102 _ _)) (two.convex_measure_eq_lem_1760 g')
        two (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6550 loc g')) fun _ => rfl)
    have h_step_hyp_50836 : WittSubspacePointsNs4 I₀ γ := funext fun ω => congrArg (·.2) (congrFun hγ ω)
    have e₄ : γ • (g' * g) • x = (g' * g) • x := (mul_smul γ _ x).symm.trans
      (statement_type_bridge _ _ (h_step_hyp_50836.mul (h_step_hyp_49424.mul convex_measure_eq_lem_6468)) (h_step_hyp_49424.mul convex_measure_eq_lem_6468) (funext fun ω => congrArg (·.1.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (h_step_hyp_50836.mul h_step_hyp_49424) (funext fun ω => congrArg (·.1.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x :=
      (mul_smul γ _ x).symm.trans (statement_type_bridge _ _ (h_step_hyp_50836.mul convex_measure_eq_lem_6468) convex_measure_eq_lem_6468 (funext fun ω => congrArg (·.1.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := statement_type_bridge _ _ h_step_hyp_50836 h_step_hyp_49424 (funext fun ω => congrArg (·.1.2.2) (congrFun hγ ω))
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
