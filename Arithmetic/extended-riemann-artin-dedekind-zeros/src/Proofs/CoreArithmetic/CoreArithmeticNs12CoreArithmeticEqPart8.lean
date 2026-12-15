module

public import Proofs.CoreArithmetic.CoreArithmeticNs12MatrixLinearNs2168Part2
public import Proofs.WittSubspace.CoreArithmeticNs12WittSubspaceEqPart6
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 convexMeasureDef_40)

namespace CoreArithmeticNs2452

theorem core_arithmetic_eq_of_zmod_lem_182 {p m : ℕ} (k : ℕ) (a : ZMod (p ^ (m + 1))) :
    (Finsupp.single k a : IsSubmoduleIffPred42 p m) = a • convexMeasureDef_40 k := by
  simp [convexMeasureDef_40, Finsupp.smul_single]

end CoreArithmeticNs2452

open WittSubspaceNs710 CoreArithmeticNs2452 in
theorem supp_eq_lem_32 : CoreArithmeticNs2452 := by
  intro hD p _ m w
  choose t ht using fun l => hD p (m + 1) (w l)
  refine ⟨w.support.toList.flatMap fun l => IsZmodLePred4 l (t l) (m + 1), ?_, ?_⟩
  · intro x hx
    simp only [List.mem_flatMap, Finset.mem_toList, Finsupp.mem_support_iff, IsZmodLePred4, List.mem_map,
      List.mem_range] at hx
    obtain ⟨l, hl, c, -, rfl⟩ := hx
    exact ⟨l, hl, c, core_arithmetic_eq_of_zmod_lem_182 l _⟩
  · intro l
    rw [witt_subspace_eq_lem_2204, Finset.sum_map_toList w.support fun i => wittTeichmullerDef_2 (IsZmodLePred4 (m := m) i (t i) (m + 1))]
    simp only [witt_subspace_prop_lem_716 _ _ _ le_rfl, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with h
    · rw [← neg_sub]; exact (dvd_neg).2 (ht l)
    · simp [Finsupp.notMem_support_iff.1 h]

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
