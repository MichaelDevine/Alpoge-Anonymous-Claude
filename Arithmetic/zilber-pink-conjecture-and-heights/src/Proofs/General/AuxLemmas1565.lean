import Proofs.Galois.GaloisIntermediateFieldMvpoly2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix20
import Proofs.General.AuxLemmas1470

set_option autoImplicit false
namespace aux_sym_4729.aux_sym_7103
open aux_sym_6671 AuxNs4961
def auxDef_13899 (F : ℕ → ℕ) (S : aux_sym_10109) : Prop := ∀ D R, aux_sym_2788 D R → auxDef_1764 F (S.C D) (F R)
def auxDef_2659 : Prop := ∀ F S, AuxStruct114 F → AuxNs3439 F S → aux_sym_3388.aux_sym_3590 F → AuxNs3530.auxDef_8850 F → AuxNs3530.auxDef_663 F S → AuxNs3530.auxDef_1840 F S → auxDef_13899 (aux_sym_8270^[3] F) S
variable {F : ℕ → ℕ} {S : aux_sym_10109}
theorem aux_sym_8712 (aux_sym_10448 : aux_sym_5618) (g : AuxStruct114 F) (i : auxDef_13899 F S) : X.auxDef_1514 (aux_sym_8270 (aux_sym_8270 F)) S := fun D R s => by
  obtain ⟨ζ, a, z, m, l, c, l', h⟩ := aux_sym_10448 F g D _ _ (i D R s)
  have e : aux_sym_8270 F (F R) ≤ aux_sym_8270 (aux_sym_8270 F) R := ((J.aux_lem_10807 g).mono (J.aux_le_lem_7285 g R)).trans (J.aux_lem_28344 (J.aux_lem_10807 g) (a := 2) (b := 99) (by decide) R)
  exact ⟨ζ, aux_sym_7446 a e, z, m, l.trans e, c, l'.trans e, h⟩
theorem aux_lem_994 (aux_sym_10648 : AuxNs6120) (g : AuxStruct114 F) (i : auxDef_13899 F S) : X.AuxNs6120 (aux_sym_8270 F) S := fun D R k s f =>
  (aux_sym_10648 F D _ _ k (i D R s) f).imp fun _ h => ⟨aux_sym_7446 h.1 (aux_le_lem_6760 g (by decide)), h.2⟩
end aux_sym_4729.aux_sym_7103
