import Proofs.Galois.GaloisIntermediateFieldNumberField53
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.IntermediateField.IntermediateFieldPolyRingHomEq10
import Proofs.General.AuxLeLemmas198
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5964
open Polynomial IntermediateField NumberField
open aux_sym_7836 (AuxNs5604 aux_sym_3308)
open AuxNs2424 (aux_sym_7783)
open Top (aux_sym_6424)
open Top.AuxNs6648
variable {k E : aux_sym_6424} {σ τ : aux_sym_5908} {p : ℕ} {v : AuxNs5604 p}
theorem aux_lt_lem_455 (E : aux_sym_6424) [FiniteDimensional ℚ E] : aux_sym_4729.Y.aux_sym_2678 (aux_sym_4729.Y.aux_sym_10453 E) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun N => 0 < N ∧ ∀ σ : aux_sym_5908, aux_sym_34 E (σ ^ N) :=
  aux_sym_4729.AuxNs5718.aux_sym_68 1 (aux_lem_995 E) fun R b ⟨r, l, z, a, e⟩ => ⟨_, aux_sym_4729.AuxNs4961.aux_sym_3081 (j := 0) b l, r.factorial_pos, e ▸ aux_sym_4729.AuxNs5718.AuxStruct4.aux_lem_10292 r z a⟩
end aux_sym_6671.AuxNs5964
