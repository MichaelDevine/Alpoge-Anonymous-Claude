import Proofs.General.AuxLemmas1126
import Proofs.General.AuxLemmas1141
import Proofs.Prime.PrimeExpFinsetEq

namespace aux_sym_5167.AuxNs288.AuxNs2543

theorem noRatPairing : NoRatPairingInternal := aux_lem_3569 aux_lem_33288 aux_lem_32314 aux_sym_2536

theorem ratInjective_of_eq_termsConst : ∀ A : ℕ, A = termsConstInternal → RatInjectiveInternal (24 + 2 * A) :=
  fun A h => aux_lem_15889 A (h ▸ aux_sym_10853)

end aux_sym_5167.AuxNs288.AuxNs2543
