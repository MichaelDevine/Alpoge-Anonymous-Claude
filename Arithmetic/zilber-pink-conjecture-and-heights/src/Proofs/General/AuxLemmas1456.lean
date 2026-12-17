import Proofs.Complex.ComplexMod23
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix20
import Proofs.Matrix.MatrixFinrankComplex5
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly147

set_option autoImplicit false
namespace aux_sym_4729.J
open aux_sym_6671
variable {F : Sc} {S : aux_sym_10109}
def auxDef_11512 : Prop := ∀ (S : aux_sym_10109) D, H.auxDef_2716 (S.C D)
theorem aux_decl_53 {D : AuxStruct54} {R : ℕ} (s : aux_sym_2788 D R) : AuxNs4961.aux_sym_1601 D R := ⟨s.2.1.1, fun i j k => by have := s.2.1.2 i j k; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
theorem aux_sym_7472 (g : AuxStruct114 F) (n : AuxNs3439 F S) (a : aux_sym_3388.auxDef_3535 F) (b : aux_sym_3388.auxDef_10560 F) (c : aux_sym_3388.auxDef_8825 F) (d : aux_sym_3388.aux_sym_9774 F S) (e : AuxNs4685.aux_sym_5538 F S) (f : aux_sym_4729.auxDef_37 F S)
    (z : Z.auxDef_7254 F S) (m : X.auxDef_1514 F S) : X.auxDef_8703 (aux_sym_8270 F) S := fun D R s => by
  have t := aux_lem_3922 g s 97
  rw [aux_eq_lem_6029]
  generalize F^[97] R = Q at t
  have u := aux_lem_26632 t (aux_le_lem_12 g Q)
  have v := aux_lem_26632 u (aux_le_lem_12 g _)
  exact ⟨⟨v.1, aux_decl_53 v, (a D _ _ u le_rfl).2.1, fun y h => ((b D _ _ u le_rfl).1 y h).2.2, _, le_rfl, c D _ _ u le_rfl⟩,
    (Nat.add_le_add_right (n.nm D 3 Q t (aux_sym_862 t.1)).r 2).trans (aux_sym_10139 g _), e D _ u, ⟨_, le_rfl, d D _ _ u le_rfl⟩, ⟨_, le_rfl, f D _ u⟩,
    ⟨_, le_rfl, z D _ u⟩, m D _ u⟩
theorem ht (h : H.auxDef_9219) (g : AuxStruct114 F) (i : X.auxDef_8703 F S) : aux_sym_4729.aux_sym_6091 (aux_sym_8270 F) S := fun D R s => aux_sym_6671.aux_sym_4730.aux_sym_5800.aux_lem_11014 (h S D _ (i D R s)) (aux_le_lem_9636 g)
end aux_sym_4729.J
