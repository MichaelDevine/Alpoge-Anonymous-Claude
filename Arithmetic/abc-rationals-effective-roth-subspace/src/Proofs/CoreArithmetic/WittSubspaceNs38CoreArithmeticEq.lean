import Proofs.CoreArithmetic.WittSubspaceNs38CoreArithmetic1748
import Proofs.CombinatoricsGraph.WittSubspaceNs38DiscrFinrankPrime
import Proofs.ArtinGalois.ArtinGaloisNs152ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs2216ArtinGaloisEq
import Proofs.ArtinGalois.ArtinGaloisNs1128ArtinGaloisEq

section

namespace ExplicitBounds.CountingFieldsBounds.WittSubspaceNs38
open CountingFields

theorem core_arithmetic_eq_lem_2052 {C : ℕ → ℕ} (core : IsDiscrFinrankPrimeLePred C) :
    UnramifiedOutsideWith (coreArithmeticDef_922 C) ∧ DiscriminantMultiplicityWith (coreArithmeticDef_922 C) ∧
      NearlyLinearWith (coreArithmeticDef_922 C) ∧ MalleUpperWith (coreArithmeticDef_922 C) ∧
      ClassGroupTorsionWith (torsionBound (coreArithmeticDef_922 C)) :=
  have h := core_arithmetic_prop_lem_3418 core
  ⟨h, core_arithmetic_prop_lem_1984 h, core_arithmetic_lt_lem_148 h, core_arithmetic_prop_lem_94
      (ArtinGaloisNs1054.ArtinGaloisNs48.artin_galois_eq_lem_2912 ArtinGaloisNs1054.ArtinGaloisNs48.artin_galois_eq_lem_3342
          ArtinGaloisNs1054.ArtinGaloisNs48.artin_galois_eq_lem_3626) h,
    combinatorics_graph_eq_lem_218 (combinatorics_graph_prop_lem_1032 h)⟩

end ExplicitBounds.CountingFieldsBounds.WittSubspaceNs38
