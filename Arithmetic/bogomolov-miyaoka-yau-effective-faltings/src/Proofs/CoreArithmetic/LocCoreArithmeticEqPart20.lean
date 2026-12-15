import Proofs.CoreArithmetic.Local2Done
import Proofs.CoreArithmetic.MatrixLinearNs2608Done
import Proofs.CoreArithmetic.CombinatoricsGraphNs342Done
import Proofs.MatrixLinear.LocPolynomialRingsNs54

namespace Arithmetic2.Parshin.Loc

open CoreArithmeticNs3662

theorem core_arithmetic_eq_lem_14920 (k : ArtinGaloisNs206) (l : MatrixLinearStruct228) (v : Val.CoreArithmeticNs134) : PolynomialRingsNs54 :=
  have G : Ground := ⟨k.polynomial_rings_mem_of_has_deriv_deriv_lem, k.val_fld_1726, k.matrix_linear_dvd_of_ideal_prime_lem⟩
  have K := k.loc
  have W := k.form
  have polynomial_rings_eq_lem := CombinatoricsGraphNs342.core_arithmetic_eq_lem_4238 G K (CombinatoricsGraphNs342.artin_galois_eq_lem_7600 G K W)
  have st := CombinatoricsGraphNs342.core_arithmetic_eq_lem_23620 G K
  have ta := CombinatoricsGraphNs342.core_arithmetic_eq_lem_18894 G K W
  ⟨k, K, Local2.core_arithmetic_eq_lem_2968 G K.gaussSum K.val_fld_4610 K.coord K.factor, MatrixLinearNs2608.ArtinGaloisNs690, polynomial_rings_eq_lem,
    CombinatoricsGraphNs342.artin_galois_eq_lem_7952 G K (CombinatoricsGraphNs342.core_arithmetic_eq_lem_13672 k.polynomial_rings_mem_of_has_deriv_deriv_lem) polynomial_rings_eq_lem, CombinatoricsGraphNs342.inj_eq_lem_420, CombinatoricsGraphNs342.inj_eq_lem_386,
    CombinatoricsGraphNs342.core_arithmetic_eq_lem_16932 G K polynomial_rings_eq_lem (CombinatoricsGraphNs342.core_arithmetic_eq_lem_22900 G K (CombinatoricsGraphNs342.core_arithmetic_eq_lem_5960 G K)),
    CombinatoricsGraphNs342.core_arithmetic_ne_zero_lem_22 G K (CombinatoricsGraphNs342.core_arithmetic_eq_lem_9082 G K polynomial_rings_eq_lem), CombinatoricsGraphNs342.core_arithmetic_eq_lem_20814 G K,
    CombinatoricsGraphNs342.core_arithmetic_eq_lem_1358 G K (CombinatoricsGraphNs342.combinatorics_graph_eq_lem_6264 G K ta (CombinatoricsGraphNs342.core_arithmetic_eq_lem_15850 G K W st (CombinatoricsGraphNs342.core_arithmetic_eq_lem_19268 G K ta)))
      (CombinatoricsGraphNs342.combinatorics_graph_eq_lem_1452 K.skel) (CombinatoricsGraphNs342.core_arithmetic_eq_lem_8288 G K st (CombinatoricsGraphNs342.combinatorics_graph_eq_lem_1010 G K)),
    l.rings, l.one, l.deg, l.mul, l.val_fld_6154, l.artin_galois_exists_of_abs_lem_6, v⟩

end Arithmetic2.Parshin.Loc
