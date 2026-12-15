module
public import Proofs.WittSubspace.ArtinGaloisNs60Frames2

@[expose] public section

noncomputable section
namespace Arithmetic2.V.ArtinGaloisNs60
open NumberField Height

theorem abelian_heights_eq_lem_1784 : WittSubspaceNs512 := by
  intro F _ _ M y hy i
  have e : (![y i, 1] : Fin 2 → F) = y ∘ ![i, 0] := by
    funext k
    fin_cases k <;> simp [hy]
  rw [logHeight₁_eq_logHeight, e]
  exact logHeight_comp_le _ y

end Arithmetic2.V.ArtinGaloisNs60
