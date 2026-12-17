import Proofs.General.AuxLemmas1688
import Proofs.Matrix.MatrixLinearMapRingHomEq12
import Proofs.Convex.ConvexMatrixLinearMapEq3
import Proofs.Matrix.MatrixDetSubmodule68
import Proofs.Matrix.MatrixFinrankSubmoduleEqZero7
import Proofs.General.AuxLemmas1526
import Proofs.Matrix.MatrixLinearMapRingHom18
import Proofs.Matrix.MatrixComplexFinset23
import Proofs.Matrix.MatrixDetSubmoduleEq38
import Proofs.Matrix.MatrixTraceLinearMap5
import Proofs.Matrix.MatrixDetSubmoduleEq52
import Proofs.Matrix.MatrixSubmoduleLinearMapMem10
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq44
import Proofs.MvPolynomial.MvpolyMatrixSubgroup29

set_option autoImplicit false
namespace AuxNs1671.AuxNs31

theorem aux_lem_23072 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) : auxDef_13342 :=
  have pt := AuxNs31.aux_sym_8060 a
  have b := aux_sym_10091 a.l.aux_sym_1008
  have t := aux_sym_3069 a b pt
  have f := aux_sym_7649 b a.l.aux_sym_1008 a.l.aux_sym_8447 pt aux_sym_9860.aux_sym_8523
  aux_sym_7086 a (aux_sym_9090.aux_sym_10990 a y) b pt (aux_sym_6599.aux_sym_4329 a pt t) f
    (aux_sym_173 ⟨a.G.f.fld_1768, a.G.f.fld_1605, a.l.aux_sym_1008, a.l.fld_164, a.l.fld_558, a.l.aux_sym_8447⟩ a.l.fld_1691 a.G.f.fld_245 a.b.hB1 a.b.aux_sym_9596 a.a.aux_sym_10447 b t f)
    (aux_sym_2428.aux_decl_363 a b pt t f aux_sym_9860.aux_sym_9136 S.aux_decl_416) (Eq.aux_sym_2835 a b pt) (AuxNs30.aux_lem_17009 x.cone S.AuxNs6655.aux_sym_3015 S.aux_decl_416)
theorem aux_lem_16619 (a : AuxStruct182) (d : auxDef_13342) : auxDef_1454 := aux_lem_22704
  (aux_sym_2832.aux_sym_220.aux_sym_7770 a.G.f a.l.aux_sym_1008 a.l.fld_164 a.l.fld_558 a.l.aux_sym_8447 a.l.fld_1691 a.l.fld_664 a.l.fld_2226 a.k.fld_2122 a.b.hB1 a.b.fld_134 a.b.aux_sym_9596 a.b.aux_sym_4840
    a.b.fld_2600 a.b.aux_sym_10487 a.b.fld_2453 a.a.aux_sym_10447)
  (aux_sym_2832.aux_sym_220.aux_sym_1525 a.G.f a.l.aux_sym_1008 a.l.fld_164 a.l.fld_558 a.l.aux_sym_8447 a.l.fld_1691 a.l.fld_664 a.l.fld_2166 a.l.fld_1393 a.l.fld_2917 a.k.fld_2122 a.b.hB1 a.b.fld_134
    a.b.aux_sym_9596 a.b.fld_2600 a.b.aux_sym_10487 a.b.fld_2453 a.a.aux_sym_10447) d
theorem aux_lem_3394 (a : AuxStruct182) (x : AuxStruct44) (y : AuxStruct119) : auxDef_1454 := aux_lem_16619 a (aux_lem_23072 a x y)

end AuxNs1671.AuxNs31
