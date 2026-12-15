import Proofs.ArtinGalois.MatrixLinearNs748ArtinGaloisCard
import Proofs.ArtinGalois.MatrixLinearNs748CardLe158
import Proofs.MatrixLinear.MatrixLinearNs748CoreArithmeticNs1732

set_option autoImplicit false
namespace OptimalSubvarieties.MatrixLinearNs748
open OptimalSubvarieties.MatrixLinearNs1842

structure CoreArithmeticNs706 : Prop where
  h0 : CardStruct
  h1 : AbelianHeightsNs24
  n1 : WittSubspaceWeightNs10
  polynomial_rings_not_lem_24 : ArtinGaloisNs32
  nz : MatrixStruct54
  p1 : PolynomialRingsNs244
  matrix_linear_le_lem_512 : CoreArithmeticNs1156
  rel : MvpolyPolyStruct108
  witt_subspace_eq_lem_336 : CoreArithmeticNs1878
  matrix_linear_ne_zero_lem_334 : CoreArithmeticNs3668
  val_fld_1940 : IsFinrankMatrixExistsPred4
  matrix_linear_eventually_of_submodule_lem_4 : IsMatrixMemPred2
  core_arithmetic_eq_lem_17920 : MatrixLinearNs1632
  pt : ArtinGaloisNs26
  dg : IsFinrankExistsPred132
  c1 : SchemesCurvesNs34
  c2 : ArtinGaloisNs674
  val_fld_2020 : IsSubmoduleAbsIffPred18
  beta : MatrixLinearNs748.IsAbsExistsPred278

theorem core_arithmetic_eq_lem_2542 (x : Ext) (h : CoreArithmeticNs706) : IsFinrankExistsPred20 :=
  artin_galois_eq_lem_6544 x h.h0 h.h1 h.val_fld_1940 h.beta h.c2 (matrix_linear_exists_of_zmod_lem x) (matrix_linear_eq_lem_1078 x) h.val_fld_2020 (artin_galois_eq_lem_1266 x h.h0 h.h1 h.n1 h.matrix_linear_eventually_of_submodule_lem_4 h.core_arithmetic_eq_lem_17920 h.pt h.dg
    (matrix_linear_iff_lem_120 h.h0 h.h1 h.n1 h.polynomial_rings_not_lem_24 h.nz h.matrix_linear_le_lem_512 (core_arithmetic_exists_lem_182 h.h1 h.p1 h.witt_subspace_eq_lem_336) h.matrix_linear_ne_zero_lem_334 h.rel) (matrix_linear_eq_lem_9176 x) (submodule_mem_lem_292 x) h.c1)

theorem core_arithmetic_eq_lem_19930 (x : Ext) : IsFinrankLtPred2 := matrix_linear_eq_lem_6456 x (matrix_linear_eq_lem_1078 x)

end OptimalSubvarieties.MatrixLinearNs748
