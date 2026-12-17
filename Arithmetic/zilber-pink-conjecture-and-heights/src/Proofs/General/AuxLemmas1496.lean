import Proofs.Matrix.MatrixFinrankSubmoduleEq9
import Proofs.Matrix.MatrixComplexFilterDefs3
import Proofs.Polynomial.PolyMatrixSubmoduleEq2
set_option autoImplicit false

namespace aux_sym_2832.G
open aux_sym_9078
theorem aux_sym_11023 (G : AuxStruct184) : complexDef_571 := aux_decl_3 G.f.fld_267 G.f.fld_1768
theorem aux_sym_10415 (G : AuxStruct184) (F : aux_sym_3875) (h : auxDef_11671) (b : aux_sym_10729) : auxDef_5661 := aux_lem_6866 G.f.fld_267 F.fld_558 h b
theorem aux_sym_7355 (G : AuxStruct184) (F : aux_sym_3875) (b : aux_sym_10729) : matrixRingHomComplexDef_8 := aux_lem_29338 G.f.fld_267 G.f.fld_1768 F.fld_164 F.fld_558 F.fld_172 b
theorem aux_sym_1761 (G : AuxStruct184) (F : aux_sym_3875) (h : auxDef_11671) (b : aux_sym_10729) : auxDef_7251 := aux_lem_6043 G.f.fld_267 G.f.fld_1768 F.fld_164 F.fld_558 h b
theorem aux_sym_9556 (G : AuxStruct184) (F : aux_sym_3875) (h : auxDef_11671) (b : aux_sym_10729) : auxDef_2911 :=
  aux_lem_10681 G.f.fld_267 G.f.fld_1768 G.f.fld_1852 G.f.fld_1230 G.f.fld_2676 G.aux_sym_4574
    (aux_sym_7320.T.aux_sym_421 G.f.fld_267 G.f.fld_2292 G.f.fld_1852 G.f.fld_547 G.f.fld_700 G.f.fld_1230 G.f.fld_2942) G.conj F.aux_sym_1008 F.fld_164 F.fld_558 F.aux_sym_8447 F.fld_1691 F.fld_664 F.fld_2166
    h b (aux_sym_10415 G F h b) (aux_sym_1761 G F h b) (aux_sym_7355 G F b)
theorem aux_sym_4754 (G : AuxStruct184) (F : aux_sym_3875) (h : auxDef_11671) (b : aux_sym_10729) : aux_sym_5553 := aux_lem_162 G.f.fld_267 b (aux_sym_10415 G F h b)
end aux_sym_2832.G
