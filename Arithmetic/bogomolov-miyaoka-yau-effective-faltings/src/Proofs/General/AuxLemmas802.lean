import Proofs.Measure.MeasureIntegralMvpoly7
import Proofs.Measure.MeasureIntermediateFieldMvpoly8
import Proofs.General.AuxDefs43

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661

theorem aux_lem_15173 (s : AuxNs5282.AuxNs5867) (l : AuxNs263) (e : AuxNs5282.AuxStruct306) (b : mvpolyComplexEventuallyDef_5) (c : AuxNs3968.AuxNs204.AuxNs66)
    (v : Core.AuxStruct306) (a : continuousDef_12) : AuxStruct306 := by
  have aux_sym_10411 := s.aux_sym_4016 s.fld_1119
  have discr := s.aux_sym_7593 aux_sym_10411 s.fld_1465
  have lattice := s.lattice s.fld_1119
  have leading := s.leading s.fld_1465 discr
  have family := s.family s.fld_1119
  have aux_sym_10183 := s.aux_sym_10183 l s.fld_1465
  exact ⟨s.fld_1119, aux_sym_10411, s.fld_1465, discr, lattice, s.aux_sym_9313 s.fld_1119 aux_sym_10411 s.fld_1465 discr lattice leading,
    family, s.aux_sym_6335 s.fld_1119 aux_sym_10411 s.fld_1465 discr
      (s.aux_sym_6295 s.fld_1119 aux_sym_10411 s.fld_1465 discr lattice leading) family, aux_sym_10183,
    s.aux_sym_1088 l e b s.fld_1465 discr aux_sym_10183, c.aux_sym_10313.aux_sym_7914, c.aux_sym_10313.root, c.aux_sym_10313.aux_sym_9134,
    c.normalForm, c.aux_sym_8896, e.aux_sym_614, v.aux_sym_1299, v.aux_sym_8654, v.dual, a⟩

end aux_sym_5167.aux_sym_7962.aux_sym_3661
