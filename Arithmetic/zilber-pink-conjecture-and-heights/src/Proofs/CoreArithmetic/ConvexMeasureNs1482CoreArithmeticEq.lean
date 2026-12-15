import Proofs.CoreArithmetic.CoreArithmeticNs48CoreArithmeticEqPart2
import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIffPart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.ConvexMeasureNs1482
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.CoreArithmeticNs48

theorem core_arithmetic_eq_lem_3708 (hV : IsConvexMeasureEqPred252) : DisjointZmodStruct4 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_41474, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p h_step_hyp_58730 h_step_hyp_432 h_step_hyp_40588
  obtain ⟨⟨J, matrix_eq_zero_lem_168⟩, -⟩ := h_step_hyp_40588.1
  obtain ⟨g, K, hK, hex⟩ := MatrixLinearNs370.disjoint_exists_lem_6 (J \ I') (I ∪ I')
  have h_eq_hyp_9790 := (MatrixLinearNs370.CombinatoricsGraphNs702.renaming hex).1
  have hdisj : Disjoint (J \ I' ∪ K) I' := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).2 hx'
    · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
  have hfix : convexMeasureDef_90 g V = V := funext fun α => MatrixLinearNs370.Renaming.combinatorics_graph_eq_of_disjoint_lem_20 h_eq_hyp_9790 hdisj (h_step_hyp_58730 α)
  have h_eq_hyp_4374 := h_step_hyp_41474 q V E₀ p h_step_hyp_40588 (fun α => ⟨I', h_step_hyp_58730 α⟩) g
  rw [hfix] at h_eq_hyp_4374
  refine ⟨fun α => convex_measure_eq_lem_1760 g (E₀ α), h_eq_hyp_4374, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) (((J ∩ I' ∪ J \ I' : Finset CombinatoricsGraphNs16)) : Set CombinatoricsGraphNs16) := by
    have e : J ∩ I' ∪ J \ I' = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [e]; exact matrix_eq_zero_lem_168
  have h_disjoint_hyp_26 : Disjoint (J ∩ I') (J \ I' ∪ K) := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    have h_eq_hyp_5142 := (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx' with hx' | hx'
    · exact (Finset.mem_sdiff.1 hx').2 h_eq_hyp_5142
    · exact hK hx' (Finset.mem_union_right _ (Finset.mem_union_right _ h_eq_hyp_5142))
  have h_lin_indep_not_hyp : DependsOn (fun ω α => convex_measure_eq_lem_1760 g (E₀ α) ω) (((J ∩ I' ∪ K : Finset CombinatoricsGraphNs16)) : Set CombinatoricsGraphNs16) :=
    MatrixLinearNs370.CombinatoricsGraphNs702.combinatorics_graph_prop_of_disjoint_lem hex h_disjoint_hyp_26 hJ'
  refine MatrixLinearNs370.convex_measure_prop_of_disjoint_lem_2 h_lin_indep_not_hyp (MatrixLinearNs370.ConvexMeasureNs182.convex_measure_eq_lem_6710 I) ?_
  rw [Finset.disjoint_left] at hK h_step_hyp_432 ⊢
  intro x hx hxI
  rcases Finset.mem_union.1 hx with hx | hx
  · exact h_step_hyp_432 hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))

theorem core_arithmetic_eq_lem_9794 (hW : IsCoreArithmeticEqPred1778) : IsCoreArithmeticEqPred1156 := by
  obtain ⟨-, -, -, -, -, -, -, h_step_hyp_34918, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine h_step_hyp_34918 S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => convex_measure_eq_lem_1760 g⁻¹ (E α) ω, g⁻¹ • w, hind, ?_, ?_⟩
  · intro h hh
    have hT : convex_measure_eq_lem_1760 (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc convex_measure_eq_lem_1760 (g * h * g⁻¹) (fun ω α => E α ω) = convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 h (convex_measure_eq_lem_1760 g⁻¹ (fun ω α => E α ω))) := rfl
        _ = convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 g⁻¹ (fun ω α => E α ω)) := congrArg (convex_measure_eq_lem_1760 g) hh
        _ = convex_measure_eq_lem_1760 (g * g⁻¹) (fun ω α => E α ω) := rfl
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    have hfix : (g * h * g⁻¹) • w = w := hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hfix]
  · have hr : A.primeDef_126 P (g⁻¹ • y) = g⁻¹ • A.primeDef_126 P y := MatrixLinearNs110.convex_measure_eq_lem_7158 P g⁻¹ y
    rw [hr, _root_.dist_smul]
    exact hd

theorem core_arithmetic_eq_lem_9356 (hW : IsCoreArithmeticEqPred1778) : IsCoreArithmeticLePred270 := by
  obtain ⟨-, -, -, -, -, -, -, h_step_hyp_34918, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine h_step_hyp_34918 S m m' _ _ hS hm ?_
  intro P _ hq E hE
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩

theorem core_arithmetic_eq_lem_11946 : IsCoreArithmeticEqPred2058 := fun hV _ => core_arithmetic_eq_lem_3708 hV
theorem core_arithmetic_eq_lem_3296 : IsCoreArithmeticEqPred1754 := fun _ hW => core_arithmetic_eq_lem_9794 hW
theorem core_arithmetic_eq_lem_1504 : IsCoreArithmeticEqPred2942 := fun _ hW => core_arithmetic_eq_lem_9356 hW

end Arithmetic2.E.CoreArithmeticNs48.CombinatoricsGraphNs812.ConvexMeasureNs1482
