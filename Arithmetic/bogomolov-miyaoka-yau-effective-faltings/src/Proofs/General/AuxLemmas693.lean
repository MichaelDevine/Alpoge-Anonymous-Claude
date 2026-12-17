import Proofs.MvPolynomial.MvpolyPolyLaurent5
import Proofs.Calculus.DetComplexDeriv

namespace aux_sym_5167.aux_sym_7962.AuxNs3697

theorem AuxNs4165.aux_lem_15173 (s : AuxNs5282.AuxNs5867) (e : aux_sym_3661.AuxStruct306) (b : AuxNs3968.ringHomDef_49) (p : aux_decl_999) : AuxNs4165.AuxStruct306 :=
  ⟨e.fld_1119, e.aux_sym_4016, e.fld_1465, e.aux_sym_7593,
    s.aux_sym_6295 e.fld_1119 e.aux_sym_4016 e.fld_1465 e.aux_sym_7593 e.lattice (s.leading e.fld_1465 e.aux_sym_7593),
    e.aux_sym_6335, s.aux_sym_930, e.aux_sym_1088, s.aux_sym_2261 e.aux_sym_4016 e.aux_sym_7593 e.aux_sym_1088, s.avoid,
    s.aux_sym_7074 e.fld_1119 e.aux_sym_4016 e.fld_1465 s.avoid s.degenerate,
    s.aux_sym_554 e.fld_1119 e.aux_sym_4016 e.aux_sym_7593 e.aux_sym_1088 s.fld_729
      (s.frames e.fld_1119 e.aux_sym_4016 e.fld_1465 e.aux_sym_7593 e.aux_sym_9313 e.family), b, p⟩

theorem AuxNs32.aux_lem_15173 (s : aux_sym_3661.AuxNs5867) (l : AuxNs263) (x : AuxNs447) (e : aux_sym_3661.AuxStruct306) (b : AuxNs3968.ringHomDef_49)
    (p : aux_decl_999) : AuxNs32.AuxStruct306 := by
  have form := s.aux_sym_6879 e
  have dual := s.aux_sym_982 e (s.aux_sym_6808 e)
  have finite := s.aux_sym_5925 l e dual (s.aux_sym_1741 e)
  exact ⟨e, form, s.aux_sym_3381 l e form dual finite (s.aux_sym_1397 l e), s.aux_sym_9698 l e form dual, s.aux_sym_10641 e form,
    s.aux_sym_1575 l (s.aux_sym_4178 l x) (s.aux_sym_4524 l) (s.aux_sym_9644 l (s.tensor l)), s.positive l,
    s.aux_sym_9999 l e form dual (s.aux_sym_4524 l) (s.aux_sym_975 l e form finite) (s.aux_sym_3534 l), b, p⟩

end aux_sym_5167.aux_sym_7962.AuxNs3697
