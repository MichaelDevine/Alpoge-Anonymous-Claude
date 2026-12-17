import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace22
import Proofs.Galois.GaloisNumberFieldPlaceMem6
import Proofs.NumberField.NumberFieldPlaceFinrankNe5
import Proofs.Galois.GaloisNumberFieldPlaceLe8

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

theorem aux_lem_10972 (hH : numberFieldComplexDerivDef_4) : galoisNumberFieldPlaceDef :=
  of_galois_number_field_lem_4 fun K M _ _ _ _ _ _ ψ hψ =>
    of_galois_number_field_lem_16 hH aux_lem_9672 (aux_lem_9049 hH) K M ψ hψ

end AuxNs3766

end AuxNs288
