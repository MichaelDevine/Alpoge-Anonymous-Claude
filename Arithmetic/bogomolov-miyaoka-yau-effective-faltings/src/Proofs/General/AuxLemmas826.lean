import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.Submodule.FinrankSubmoduleNorm

namespace aux_sym_5167.AuxNs6291.Pair

theorem aux_lem_23683 : auxDef_8370 := by
  intro hA
  unfold AuxNs200
  intro L Ω _ _ _ t hB V _ _ ν W hν
  have := FinrankSubmoduleNs3.of_submodule_nnreal_lem_5 hν
  exact ⟨fun a ε hε ha hW => FinrankSubmoduleNs3.aux_lem_28127 hε ha hW,
    fun ν' a hν' hle hN => FinrankSubmoduleNs3.of_submodule_nnreal_lem_7 hA hB hν hν' hle hN,
    fun a h => FinrankSubmoduleNs3.aux_le_lem_8812 hA hB hν h, FinrankSubmoduleNs3.submodule_eq_zero_of_nnreal_lem hA hB ν⟩

end aux_sym_5167.AuxNs6291.Pair
