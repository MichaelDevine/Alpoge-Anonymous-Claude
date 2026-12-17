import Proofs.Scheme.SchemeNumberFieldFinrank
import Proofs.Scheme.SchemeDerivationMvpolyEqZero
import Proofs.Scheme.SchemeNumberFieldIdeal
import Proofs.Scheme.SchemeIdealAlgHom

namespace aux_sym_5167.AuxNs6225.aux_sym_956

open AuxNs2461 in
theorem AuxNs2461 (k : AuxStruct41) (hN : auxDef_11711) (h_step_21272 : schemeAlgHomDef_16) : schemeNumberFieldAlgHomDef := fun E A _ _ _ _ _ _ C 𝒳 f i =>
  ⟨fun h => ⟨h.fibre, h.proper, h.flat, forward hN E A C 𝒳 f i h⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, aux_decl_201 f h4, aux_sym_10633 k h1 h4⟩⟩

end aux_sym_5167.AuxNs6225.aux_sym_956
