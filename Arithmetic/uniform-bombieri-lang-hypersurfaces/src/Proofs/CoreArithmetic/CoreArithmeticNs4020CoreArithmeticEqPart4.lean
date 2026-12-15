import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem core_arithmetic_eq_lem_5528 : CoreArithmeticStruct290 := by
  intro Γ Δ Θ T Z E h hE
  obtain ⟨I, hI⟩ := (h.1.mvpoly_poly_eq_lem_28 h.2.1).mvpoly_poly_eq_lem_28 hE
  have deriv_coeff_nat_deg_le_lem_2 : DependsOn T (I : Set CombinatoricsGraphNs16) := fun _ _ e => congrArg (fun x => x.1.1) (hI e)
  have derivDef_74 : DependsOn Z (I : Set CombinatoricsGraphNs16) := fun _ _ e => congrArg (fun x => x.1.2) (hI e)
  have h_step_hyp_4704 : DependsOn (mvpoly_poly_eq_lem_28 E T) (I : Set CombinatoricsGraphNs16) := fun _ _ e =>
    Prod.ext (congrArg Prod.snd (hI e)) (congrArg (fun x => x.1.1) (hI e))
  obtain ⟨σ, I', core_arithmetic_eq_lem_5888, hσ⟩ := disjoint_exists_lem_6 I ∅
  have h_step_hyp_35600 : DependsOn (convex_measure_eq_lem_1760 σ Z) (I' : Set CombinatoricsGraphNs16) := by
    simpa using hσ.combinatorics_graph_prop_of_disjoint_lem (Finset.disjoint_empty_left _) (Z := Z) (by simpa using derivDef_74)
  have lin_indep_submodule_disjoint_exists_lem : Disjoint I I' := (core_arithmetic_eq_lem_5888.mono_right Finset.subset_union_left).symm
  have law : ConvexMeasureNs752 (mvpoly_poly_eq_lem_28 T (convex_measure_eq_lem_1760 σ Z)) (mvpoly_poly_eq_lem_28 T Z) :=
    CombinatoricsGraphNs104.convex_measure_prop_lem_172 (convex_measure_prop_of_disjoint_lem_2 deriv_coeff_nat_deg_le_lem_2 h_step_hyp_35600 lin_indep_submodule_disjoint_exists_lem) h (fun _ => rfl)
      (CombinatoricsGraphNs104.convex_measure_eq_lem_6550 h.2.1 σ)
  obtain ⟨g, hg⟩ := conj' (h.1.mvpoly_poly_eq_lem_28 (h.2.1.convex_measure_eq_lem_1760 σ)) (h.1.mvpoly_poly_eq_lem_28 h.2.1) law
  have hT : convex_measure_eq_lem_1760 g T = T := congrArg (fun W ω => (W ω).1) hg
  have IsConvexMeasureExistsPred82 : convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 σ Z) = Z := congrArg (fun W ω => (W ω).2) hg
  refine ⟨g, hT, ?_⟩
  have key := (convex_measure_prop_of_disjoint_lem_2 h_step_hyp_4704 h_step_hyp_35600 lin_indep_submodule_disjoint_exists_lem).convex_measure_eq_lem_1760 g
  rwa [show convex_measure_eq_lem_1760 g (mvpoly_poly_eq_lem_28 E T) = mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g E) (convex_measure_eq_lem_1760 g T) from rfl, hT, IsConvexMeasureExistsPred82] at key

end Arithmetic2.E.CoreArithmeticNs4020
