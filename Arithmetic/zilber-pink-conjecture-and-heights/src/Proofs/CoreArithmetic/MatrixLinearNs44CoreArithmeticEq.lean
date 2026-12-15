import Proofs.CoreArithmetic.MatrixLinearNs44SchemesCurvesNs522
import Proofs.CombinatoricsGraph.CoreArithmeticNs2084CardLeMvpoly

set_option autoImplicit false
namespace PureShimura.MatrixLinearNs44
open Set MatrixLinearNs2372.F CoreArithmeticNs192.PolynomialRingsNs1144 CoreArithmeticNs2084

theorem core_arithmetic_eq_lem_14654 : IsCoreArithmeticEqPred2460 := fun n1 A G _ a Λ X 𝓕 𝓕' PolynomialRingsNs272 h_step_hyp_12926 c n s1 s2 witt_subspace_eq_lem_2272 => by
  have polynomial_rings_prop_lem_664 := fun {W} (w : MatrixLinearNs2372.F.Subvariety X 𝓕 W) => core_arithmetic_eq_lem_14884 c.cl n1 n c.act c.polynomial_rings_eq_lem_4466 (fun S u γ _ => s1 S u γ) s2 witt_subspace_eq_lem_2272 w
  have := c.fin
  have m : ∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, (∀ γ, a γ '' V ∈ 𝒦) ∧ ∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) → ∀ V ∈ 𝒦, ∀ s : Set (G ⧸ Λ),
      convexMeasureDef_660 a V s ∈ 𝒦 := fun 𝒦 k V v s => by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => rwa [convexMeasureDef_660, biInter_empty, inter_univ]
    | insert _ _ ih => rw [convexMeasureDef_660, biInter_insert, inter_left_comm]; exact (k _ ((k V v).1 _)).2 _ ih
  have matrixLinearDef_1370 := fun {W} (w : MatrixLinearNs2372.F.Subvariety X 𝓕 W) => core_arithmetic_subset_lem_70 c.act (core_arithmetic_subset_lem_24 w.1)
  refine ⟨fun V W => deriv_norm_integral_le_lem_2 c n1 n polynomial_rings_prop_lem_664, fun 𝒦 k V v W w => have i := m 𝒦 (fun V v => (k V v).2) V v _
    ⟨_, i, up c n1 n polynomial_rings_prop_lem_664 (k V v).1 (k _ i).1 w⟩, fun Z W z w h => ⟨⟨w, (matrixLinearDef_1370 w).trans h.1.2⟩, fun Y y l => c.strict n.wf w.1 y.1 l
      ((matrixLinearDef_1370 y.1).trans (h.2 ⟨c.core_arithmetic_prop_lem_12 y.1, (core_arithmetic_subset_lem_8 y.2).trans ((c.cl Z).1 z).2.subset⟩ (core_arithmetic_subset_lem_8 l)))⟩, fun Z W z h =>
    ⟨{q | W ⊆ IsMatrixLinearExistsPred212 a Z q}, ⟨c.core_arithmetic_prop_lem_12 h.1.1, core_arithmetic_subset_lem_8 (subset_inter h.1.2 (subset_iInter₂ fun _ u => u))⟩, fun Y' y l => ?_⟩⟩
  obtain ⟨Y, core_arithmetic_le_lem_1694, y2, rfl⟩ := core_arithmetic_exists_lem_46 c.cl n1 n c.act c.polynomial_rings_eq_lem_4466 y.1
    (m {V | MatrixLinearNs2372.F.Closed2 X 𝓕 V} (fun V v => ⟨c.mv V v, fun V' => (n1 A X 𝓕 n).1 V V' v⟩) Z z _) y.2
  obtain ⟨γ, t, b⟩ := core_arithmetic_exists_lem_74 n1 n c.polynomial_rings_eq_lem_4466 h.1.1 core_arithmetic_le_lem_1694.1 ((matrixLinearDef_1370 h.1.1).trans l)
  exact (core_arithmetic_eq_lem_1602 c.act t (core_arithmetic_subset_lem_24 core_arithmetic_le_lem_1694.1)).superset.trans
    (core_arithmetic_subset_lem_8 (h.2 ⟨core_arithmetic_prop_lem_1472 c.act c.polynomial_rings_eq_lem_4466 t core_arithmetic_le_lem_1694, abs_le_of_sum_lem c z h.1.2 b y2⟩ b))

end PureShimura.MatrixLinearNs44
