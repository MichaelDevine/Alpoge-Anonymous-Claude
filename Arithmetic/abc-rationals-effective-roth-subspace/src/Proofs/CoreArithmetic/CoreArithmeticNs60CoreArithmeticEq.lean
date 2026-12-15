import Proofs.CoreArithmetic.CoreArithmeticNs60DisjointExistsPred2
import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIff
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticEq
import Proofs.CoreArithmetic.ExplicitBoundsCoreArithmeticEqPart2

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs60
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

theorem core_arithmetic_eq_lem_4856 (hV : IsCoreArithmeticEqPred3036) : DisjointZmodStruct6 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_41474, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p h_step_hyp_58730 h_step_hyp_432 h_step_hyp_40588
  obtain ⟨⟨J, matrix_eq_zero_lem_168⟩, -⟩ := h_step_hyp_40588.1
  obtain ⟨g, K, hK, hex⟩ := MatrixLinearNs370.disjoint_exists_lem_6 (J \ I') (I ∪ I')
  obtain ⟨-, hKI, h_mem_hyp_1480⟩ : Disjoint K (J \ I') ∧ Disjoint K I ∧ Disjoint K I' := by
    simpa [Finset.disjoint_union_right] using hK
  have hfix : convexMeasureDef_894 g V = V := funext fun α =>
    MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 (MatrixLinearNs370.CombinatoricsGraphNs702.renaming hex).1
      (Finset.disjoint_union_left.2 ⟨Finset.sdiff_disjoint, h_mem_hyp_1480⟩) (h_step_hyp_58730 α)
  have h_eq_hyp_4374 := h_step_hyp_41474 q V E₀ p h_step_hyp_40588 (fun α => ⟨I', h_step_hyp_58730 α⟩) g
  rw [hfix] at h_eq_hyp_4374
  refine ⟨fun α => convex_measure_eq_lem_1760 g (E₀ α), h_eq_hyp_4374, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) ((J ∩ I' ∪ J \ I' : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
    rwa [Finset.union_comm, Finset.sdiff_union_inter]
  have h_disjoint_hyp_26 : Disjoint (J ∩ I') (J \ I' ∪ K) :=
    Finset.disjoint_union_right.2
      ⟨(Finset.disjoint_sdiff_inter J I').symm, (h_mem_hyp_1480.mono_right Finset.inter_subset_right).symm⟩
  refine MatrixLinearNs370.convex_measure_prop_of_disjoint_lem_2 (MatrixLinearNs370.CombinatoricsGraphNs702.combinatorics_graph_prop_of_disjoint_lem hex h_disjoint_hyp_26 hJ')
    (MatrixLinearNs370.ConvexMeasureNs182.convex_measure_eq_lem_6710 I) ?_
  exact Finset.disjoint_union_left.2
    ⟨h_step_hyp_432.symm.mono_left Finset.inter_subset_right, hKI⟩

theorem core_arithmetic_eq_lem_3822 (hW : IsCoreArithmeticEqPred2008) : IsCoreArithmeticEqPred916 := by
  obtain ⟨-, -, -, -, -, -, -, h_step_hyp_34918, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine h_step_hyp_34918 S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => convex_measure_eq_lem_1760 g⁻¹ (E α) ω, g⁻¹ • w, hind, fun h hh => ?_, ?_⟩
  · have hT : convex_measure_eq_lem_1760 (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc convex_measure_eq_lem_1760 (g * h * g⁻¹) (fun ω α => E α ω)
          = convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 h (convex_measure_eq_lem_1760 g⁻¹ (fun ω α => E α ω))) := rfl
        _ = convex_measure_eq_lem_1760 (g * g⁻¹) (fun ω α => E α ω) := congrArg (convex_measure_eq_lem_1760 g) hh
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α]
  · have hr : A.primeDef_126 P (g⁻¹ • y) = g⁻¹ • A.primeDef_126 P y := MatrixLinearNs110.convex_measure_eq_lem_7158 P g⁻¹ y
    rw [hr, _root_.dist_smul]
    exact hd

theorem core_arithmetic_eq_lem_9356 (hW : IsCoreArithmeticEqPred2008) : IsCoreArithmeticLePred270 := by
  obtain ⟨-, -, -, -, -, -, -, h_step_hyp_34918, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine h_step_hyp_34918 S m m' _ _ hS hm fun P _ hq E hE => ?_
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩

end ExplicitBounds.CoreArithmeticNs60
