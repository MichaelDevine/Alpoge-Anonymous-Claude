module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
variable {G : ℕ → ℕ}

namespace AuxNs263
variable (h : AuxNs263 G)
include h

theorem aux_sym_5779 : AuxNs32.AuxNs2804 G := h.1

theorem aux_sym_1762 : AuxNs32.aux_sym_309 G := h.2.1

theorem dependent : AuxNs32.auxDef_230 G := h.2.2.1

theorem aux_decl_81 : AuxNs32.derivationDef_3 G := h.2.2.2.2.2.2.2.1

theorem norm : AuxNs32.auxDef_13 G := h.2.2.2.2.2.2.2.2.1

theorem aux_lem_316 : AuxNs32.AuxNs454 G := h.2.2.2.2.2.2.2.2.2.1

theorem aux_decl_440 : AuxNs32.Integral G := h.2.2.2.2.2.2.2.2.2.2.1

end AuxNs263

namespace AuxNs2804
variable (h : AuxNs32.AuxNs2804 G) {E : AuxNs1828} {g : ℕ} {a : E.K}
include h

theorem aux_decl_130 (ha : aux_sym_9536 g E.y a) : aux_sym_9536 (G g) E.y a⁻¹ :=
  (h E g a a ha ha).2.2.2.1

theorem aux_lem_279 (ha : aux_sym_9536 g E.y a) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    aux_sym_9536 (G g) E.y (m : E.K) :=
  (h E g a a ha ha).2.2.2.2.2 m hm

end AuxNs2804

end aux_sym_5167.V.aux_sym_7037.AuxNs32
