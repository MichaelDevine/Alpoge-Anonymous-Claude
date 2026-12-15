import Proofs.CoreArithmetic.JCardLeMvpoly
import Proofs.CoreArithmetic.JAbelianHeightsFinrank
import Proofs.CoreArithmetic.JPolynomialRingsEqPart4
import Proofs.CoreArithmetic.JArtinGaloisEq
import Proofs.CoreArithmetic.JSumMemIdeal
import Proofs.CoreArithmetic.JCoreArithmeticEqPart7
import Proofs.CoreArithmetic.JMvpolyPolyEq
import Proofs.CoreArithmetic.J
import Proofs.ArtinGalois.KExistsPoly

set_option autoImplicit false

namespace ArtinGaloisNs298.J
open MatrixLinearNs2372 CoreArithmeticNs1846

theorem core_arithmetic_eq_lem_11684 (e : IsMvpolyPolyExistsPred112) (t : IsMvpolyPolyExistsPred220) (s : IsSubmoduleExistsPred24) (n : OptimalSubvarieties.MatrixLinearNs1842.IsSubmoduleExistsPred20) : CoreArithmeticNs706 :=
  ⟨K.prime_spectrum_ideal_norm_ideal_le_lem_2, e, card_le_of_mvpoly_poly_lem_20, core_arithmetic_eq_lem_18220 card_le_of_mvpoly_poly_lem_20, hb e, sum_mem_of_ideal_lem_10 n e, abelian_heights_prop_of_finrank_lem_2, s, mvpoly_poly_eq_lem_28 t, artin_galois_eq_lem_3910, polynomial_rings_eq_lem_5784, size⟩

end ArtinGaloisNs298.J
