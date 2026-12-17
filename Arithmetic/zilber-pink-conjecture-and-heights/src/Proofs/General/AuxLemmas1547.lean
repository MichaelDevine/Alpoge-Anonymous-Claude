import Proofs.MvPolynomial.MvpolyComplexDist2
import Proofs.Matrix.MatrixComplexExp17
import Proofs.Complex.ComplexLe4

set_option autoImplicit false
namespace AuxNs5875.AuxNs4969
open AuxNs893.C aux_sym_3620 aux_sym_3620.P

theorem aux_sym_8130 (aux_sym_7527 : convexComplexExpDef) (aux_sym_1193 : auxDef_3595) (aux_sym_4847 : auxDef_13114) (adj : auxDef_3765) (h_step_3116 : mvpolyComplexNormDef_13) (aux_sym_1485 : derivCardListDef) (ch : aux_sym_8136) (aux_sym_7063 : AuxNs3713) (nz : aux_sym_1148) (coe : AuxNs2224)
    (aux_sym_1215 : AuxNs6113) (aux_sym_7138 : AuxNs3054) (lim : AuxNs5132) : AuxNs5875.C.cardListDef_3 := fun g r a M b R aux_sym_1573 hb hr => by
  have aux_sym_7579 : 65536 ≤ R := aux_sym_1573.aux_sym_7269.mono hb
  obtain ⟨I, aux_sym_7635, aux_sym_4725, L, Y, z, s, h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := card_list_ne_zero_lem aux_sym_7527 aux_sym_1193 aux_sym_4847 adj h_step_3116 aux_sym_1485 ch aux_sym_7063 nz coe aux_sym_1215 aux_sym_7138 lim aux_sym_1573 hb hr
    (B := aux_sym_4729.A 9 R) ((AuxNs5875.aux_le_lem_10503 (by omega) (by omega)).trans (AuxNs5875.aux_le_lem_6523 (m := 1) (by norm_num) R))
  exact ⟨I, aux_sym_7635, aux_sym_4725, L, Y, z, s, h1, aux_sym_4729.AuxNs475.AuxNs4441.aux_lem_15865 h2 (by norm_num), h3, h4, h5,
    fun p hp => aux_sym_10106 p ⟨hp.1, p, hp, fun i j => by simp⟩, h7⟩

end AuxNs5875.AuxNs4969
