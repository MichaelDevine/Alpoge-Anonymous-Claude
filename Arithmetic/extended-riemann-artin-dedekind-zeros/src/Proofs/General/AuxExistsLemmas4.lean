module

public import Proofs.Topology.PrimeTendstoEventuallyLe3
public import Proofs.WittVector.WittMatrixDet31
public import Proofs.WittVector.WittMatrixDetEq4
public import Proofs.WittVector.WittLinearMapRingHom
public import Proofs.Topology.RingHomPrimeEventuallyEq2
public import Proofs.WittVector.WittSubmoduleLinearMapEqZero
public import Proofs.General.AuxLemmas1443
public import Proofs.General.AuxLemmas1428
public import Proofs.General.AuxLemmas1426
public import Proofs.General.AuxLemmas1419
public import Proofs.General.AuxLemmas1437

@[expose] public section

namespace aux_sym_10207.AuxNs2450
open aux_sym_10207.AuxNs2450 aux_sym_10207.AuxNs2450.AuxNs4129

theorem aux_exists_lem_139 : primeNnrealDef_2 fun S U lam m => ∃ ξ, auxDef_1628 S U lam m ξ := by
  intro p _ _ W _ D S U lam m hU hI ok
  have odd : p ≠ 2 := by have := S.aux_sym_9678; omega
  have lines : primeDef_58 fun X => Nonempty (WittStruct X) := fun p _ m Ω κ X h =>
    aux_lem_12447 aux_lem_12912 aux_lem_10460 aux_lem_20725 p m Ω κ X h
      (aux_lem_17540 aux_lem_12912 p m Ω κ X h (aux_lem_14153 p m Ω κ X h) (aux_lem_9103 p m Ω κ X h))
  obtain ⟨ξ, hξ⟩ := aux_lem_657 aux_lem_12912 aux_lem_10742 lines p W D S U lam m hU hI ok
  have ex := S.exact hU hI ok (m + 1)
  exact ⟨ξ, hξ, aux_lem_17150 aux_lem_12912 p _ _ _ ξ _ m.succ_pos odd ex hξ.1
    (aux_lem_6627 aux_lem_10460 aux_lem_20725 p _ _ _ ξ _ m.succ_pos odd ex hξ.1)⟩

end aux_sym_10207.AuxNs2450
