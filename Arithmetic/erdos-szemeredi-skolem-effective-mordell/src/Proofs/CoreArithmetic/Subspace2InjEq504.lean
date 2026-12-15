module
public import Proofs.WittSubspace.Subspace2WittSubspaceStruct306

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

theorem inj_eq_lem_504 : WittSubspaceStruct118 := by
  intro K _ _ n q L hn hnq hL j
  have hs : Function.Injective fun i : Fin n =>
      Equiv.swap (Fin.castLE hnq ⟨0, hn⟩) j (Fin.castLE hnq i) :=
    (Equiv.injective _).comp (Fin.castLE_injective hnq)
  have h := (hL _ hs).ne_zero ⟨0, hn⟩
  simpa using h

end Arithmetic2.Roth.Subspace2
