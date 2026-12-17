module

public import Proofs.LinearMap.FinrankLinearMapSubgroupEq
public import Proofs.Complex.SubgroupComplexFinsetEq5
public import Proofs.Complex.SubgroupComplexFinset3

@[expose] public section

namespace aux_sym_10207

open scoped Classical

open Module


theorem aux_lem_7159 : subgroupComplexSumDef := by
  intro G _ _ V _ _ _ ρ
  obtain ⟨ι, _, H, a, hq, h1⟩ := subgroup_complex_eq_lem_3 G
  have key : ∀ g, ρ.character g =
      ∑ i ∈ Finset.univ, (a i : ℂ) * subgroup_complex_aux (H i) (fun h => ρ.character (h : G)) g := by
    intro g
    calc ρ.character g = ρ.character g * ∑ i, (a i : ℂ) * subgroupComplexDef_12 (H i) 1 g := by
          rw [h1 g, mul_one]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← eq_of_subgroup_complex_lem]
          ring
  have hc : AuxNs6687 ρ.character := by
    have : AuxNs6687 (fun g =>
        ∑ i ∈ Finset.univ, (a i : ℂ) * subgroup_complex_aux (H i) (fun h => ρ.character (h : G)) g) := by
      refine AuxNs6687.sum_mem_of_complex_finset_lem_17 _ _ fun i _ => AuxNs6687.aux_lem_1546 _ (AuxNs6687.subgroup_complex_aux (H i) ?_)
      exact of_complex_lem_10 (hq i) (ρ.comp (H i).subtype)
    convert this using 1
    funext g
    exact key g
  exact hc

end aux_sym_10207
