import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart3
import Proofs.CoreArithmetic.IndepMatrixLinearMem
import Proofs.CombinatoricsGraph.ConvexMeasureNs64CombinatoricsGraphSubset

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

namespace CoreArithmeticNs3594

theorem core_arithmetic_prop_lem_188 {A : ConvexMeasureReductionNs} {n : ℕ} (S : CoreArithmeticNs106 A n) {y : A.M.F} (hy : S.AbelianHeightsNs112 y) (g : SchemesCurvesNs400) :
    S.AbelianHeightsNs112 (g • y) :=
  ⟨hy.1.matrix_linear_eq_lem_120 g, CoreArithmeticNs1618.convex_measure_le_lem_210 hy.2.1 g, (A.convex_measure_eq_lem_2552 g hy.1).trans_le hy.2.2⟩

end CoreArithmeticNs3594

open CoreArithmeticNs3594 in
theorem core_arithmetic_eq_lem_14188 : IsCoreArithmeticEqPred2920 := by
  classical
  intro hM hT h_step_hyp_56438 A n S I y δ e m h_le_hyp_4390 h_step_hyp_22306
  have hK := hM S
  have h_cont_hyp_126 : ∀ (P : A.CoreArithmeticInjNs2) (k : SchemesCurvesNs400), A.primeDef_126 P (k • y) = k • A.primeDef_126 P y := fun P k => A.convex_measure_eq_lem_7158 P k y
  refine ⟨?_, fun h_card_lt_hyp h => ?_⟩
  · obtain ⟨WittSubspaceNs1172, hB1, h1⟩ := h_step_hyp_22306
    obtain ⟨N₀, hN₀⟩ := Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.ConvexMeasureNs64.SchemesCurvesNs32 S.W (fun P J => P ∉ WittSubspaceNs1172 →
        ∃ (Γ : Type) (V : towerBound → Γ) (w : (A.tensor_liouville_le_lem_2 P).M.F), DependsOn V (J : Set CombinatoricsGraphNs16) ∧
        Indep V (MatrixLinearNs370.IsPrimeLePred116 I) ∧
        (∀ h : SchemesCurvesNs400, convex_measure_eq_lem_1760 h V = V → h • w = w) ∧ (∀ g : SchemesCurvesNs400, Indep (convex_measure_eq_lem_1760 g V) V → dist w (g • w) ≤ δ) ∧
        dist (A.primeDef_126 P y) w ≤ e)
      (fun P J J' matrix_eq_zero_lem_168 hq hP => by
        obtain ⟨Γ, V, w, hE, h_prod_mem_hyp_4⟩ := hq hP
        exact ⟨Γ, V, w, Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.ConvexMeasureNs64.combinatorics_graph_prop_lem_912 hE matrix_eq_zero_lem_168, h_prod_mem_hyp_4⟩)
      (fun P hP => by
        by_cases h_le_hyp_15198 : P ∈ WittSubspaceNs1172
        · exact ⟨∅, fun h => absurd h_le_hyp_15198 h⟩
        · obtain ⟨Γ, V, w, h_step_hyp_26658, h_prod_mem_hyp_4⟩ := h1 P hP h_le_hyp_15198
          obtain ⟨J, matrix_eq_zero_lem_168⟩ := h_step_hyp_26658.1
          exact ⟨J, fun _ => ⟨Γ, V, w, matrix_eq_zero_lem_168, h_step_hyp_26658, h_prod_mem_hyp_4⟩⟩)
    obtain ⟨g, K', hK', h_step_hyp_10822⟩ := MatrixLinearNs370.disjoint_exists_lem_6 ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have core_arithmetic_eq_lem_3242 : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have has_deriv_eq_lem_62 : Disjoint K' ((I ∪ N₀) \ I) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have zmodZmodDef_144 : Arithmetic2.E.CoreArithmeticNs48.IsDisjointExistsPred12 I g := ⟨(I ∪ N₀) \ I ∪ K', core_arithmetic_eq_lem_3242, (MatrixLinearNs370.CombinatoricsGraphNs702.renaming h_step_hyp_10822).1⟩
    refine ⟨g, zmodZmodDef_144, ?_⟩
    obtain ⟨-, -, h_le_hyp_5486⟩ := hT S y (g • y) h_le_hyp_4390 (core_arithmetic_prop_lem_188 S h_le_hyp_4390 g)
    have h_step_hyp_34042 : S.ConvexMeasureNs2124 m fun P => ∃ (Γ : Type) (V : towerBound → Γ) (w : (A.tensor_liouville_le_lem_2 P).M.F),
        DependsOn V (N₀ : Set CombinatoricsGraphNs16) ∧ Indep V (MatrixLinearNs370.IsPrimeLePred116 I) ∧
        (∀ h : SchemesCurvesNs400, convex_measure_eq_lem_1760 h V = V → h • w = w) ∧
        (∀ g : SchemesCurvesNs400, Indep (convex_measure_eq_lem_1760 g V) V → dist w (g • w) ≤ δ) ∧ dist (A.primeDef_126 P y) w ≤ e :=
      ⟨WittSubspaceNs1172, hB1, fun P hP h_le_hyp_15198 => hN₀ P hP h_le_hyp_15198⟩
    refine hK.mono (hK.and h_step_hyp_34042 h_le_hyp_5486) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, h_le_hyp_8370, h_step_hyp_26658, hfix, matrix_linear_mem_of_ideal_lem_42, hdist⟩, -, h2b, -⟩ := hQ
    rw [h_cont_hyp_126 Q g] at h2b
    have h_step_hyp_62644 : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
      Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.ConvexMeasureNs64.combinatorics_graph_prop_lem_912 h_le_hyp_8370 (Finset.subset_union_right.trans hsub)
    have h_eq_hyp_3916 := Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.Indep.disjoint_eq_lem_28 V I ((I ∪ N₀) \ I) K' g core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62 h_step_hyp_62644 h_step_hyp_10822 h_step_hyp_26658
    refine ⟨Γ × Γ, MatrixLinearNs370.mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g V) V, w ⊞₂ g • w, h_eq_hyp_3916.2, fun h hh => ?_,
      fun g' => (h_step_hyp_56438 (A.tensor_liouville_le_lem_2 Q) V w δ h_step_hyp_26658.1 hfix matrix_linear_mem_of_ideal_lem_42).2 g g' h_eq_hyp_3916.1, ?_⟩
    · have hA : convex_measure_eq_lem_1760 h (convex_measure_eq_lem_1760 g V) = convex_measure_eq_lem_1760 g V := congrArg (fun F : towerBound → Γ × Γ => fun ω => (F ω).1) hh
      have hB : convex_measure_eq_lem_1760 h V = V := congrArg (fun F : towerBound → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have h_step_hyp_46626 : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          change convex_measure_eq_lem_1760 g⁻¹ (convex_measure_eq_lem_1760 h (convex_measure_eq_lem_1760 g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := ConvexMeasureNs210.convex_measure_eq_lem_4974 (A.tensor_liouville_le_lem_2 Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, h_step_hyp_46626]
    · have prod_prop_lem := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (A.primeDef_126 Q y) (g • A.primeDef_126 Q y) w (g • w)
      have mvpoly_poly_eq_lem_1986 := _root_.dist_smul g (A.primeDef_126 Q y) w
      have det_eq_lem_342 := dist_triangle (A.primeDef_126 Q (y ⊞₂ g • y)) (A.primeDef_126 Q y ⊞₂ g • A.primeDef_126 Q y) (w ⊞₂ g • w)
      linarith
  ·
    obtain ⟨-, -, h_le_hyp_5486⟩ := hT S y (h • y) h_le_hyp_4390 (core_arithmetic_prop_lem_188 S h_le_hyp_4390 h)
    obtain ⟨P, h_step_hyp_48220, ⟨Γ, V, x, h_step_hyp_26658, hfix, matrix_linear_mem_of_ideal_lem_42, hdist⟩, -, -, h_step_hyp_37684, -⟩ :=
      hK.card_exists_fld (hK.and h_step_hyp_22306 h_le_hyp_5486) h_card_lt_hyp
    rw [h_cont_hyp_126 P h] at h_step_hyp_37684
    have hx := (h_step_hyp_56438 (A.tensor_liouville_le_lem_2 P) V x δ h_step_hyp_26658.1 hfix matrix_linear_mem_of_ideal_lem_42).1 h
    have a1 := dist_triangle4 (A.primeDef_126 P y) x (h • x) (h • A.primeDef_126 P y)
    have mvpoly_poly_eq_lem_1986 := _root_.dist_smul h x (A.primeDef_126 P y)
    have polynomial_rings_eq_lem_4406 := dist_comm x (A.primeDef_126 P y)
    linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
