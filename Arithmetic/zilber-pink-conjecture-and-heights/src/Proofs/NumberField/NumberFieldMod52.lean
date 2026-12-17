import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Galois.GaloisNumberFieldFinrank11
import Proofs.Galois.GaloisNumberFieldFinrank8
import Proofs.Integration.IntegralGaloisNumberFieldLe8

namespace AuxNs288

open NumberField IsDedekindDomain

theorem aux_lem_3469 (H : AuxNs327) : AuxNs5096 2 := by
  have h := AuxNs1312.aux_lem_7795 (le_refl (3 / 2 : ℝ))
    (AuxNs1312.aux_lem_9041 H.aux_sym_8944 H.fld_1644 H.aux_sym_6318 H.order H.fld_158)
  norm_num at h
  exact h

end AuxNs288
