import Proofs.Scheme.SchemeSubmoduleFinset2
import Proofs.Scheme.SchemeNumberFieldMvpoly9

set_option autoImplicit false

namespace AuxNs893.G
open aux_sym_2832

theorem aux_lem_29455 (al : schemeFinrankDef_2 9) (sz : ∀ g M r 𝔲 (D : AuxNs462 g r M 𝔲) R, AuxNs34 9 g M → aux_sym_9622 g r M R →
    D.AuxStruct232 (aux_sym_10858 g r) (aux_sym_3620.E 9 R)) : auxDef_12418 := fun g M l =>
  ⟨l.aux_decl_868, l.mono (by norm_num) le_rfl, fun r 𝔲 D => ⟨(al g M l r 𝔲 D).1, fun R h => sz g M r 𝔲 D R l h⟩⟩

end AuxNs893.G
