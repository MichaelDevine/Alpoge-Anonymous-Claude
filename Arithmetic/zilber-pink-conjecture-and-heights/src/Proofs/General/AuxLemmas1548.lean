import Proofs.Polynomial.PolyMatrixTraceDefs2
import Proofs.MvPolynomial.MvpolyMatrixFinrankLe7

set_option autoImplicit false
namespace AuxNs5875.AuxNs4860
theorem aux_lem_173 (a : AuxNs1671.AuxStruct182) : auxDef_12415 := fun _ _ _ => aux_sym_2832.B.aux_sym_190.finset_card_le_lem_61
  ⟨a.G.f.fld_1768, a.G.f.fld_1605, a.G.f.fld_268, a.l.aux_sym_1008, a.l.fld_164, a.l.fld_558, a.l.aux_sym_8447, a.b.aux_sym_5275, a.b.hB1, a.b.fld_2458⟩
theorem aux_lem_6724 (a : AuxNs1671.AuxStruct182) (x : AuxNs1671.AuxStruct44) (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) (go : aux_sym_2832.auxDef_13305 9) (F : ℕ → ℕ) (f : aux_sym_4729.AuxStruct114 F) : auxDef_13947 F :=
  aux_lem_6652 a x aux_sym_1298 go (aux_lem_173 a) F f
end AuxNs5875.AuxNs4860
