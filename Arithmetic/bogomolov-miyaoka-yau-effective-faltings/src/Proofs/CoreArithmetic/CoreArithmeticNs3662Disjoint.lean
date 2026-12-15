import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNs168
import Proofs.ArtinGalois.CoreArithmeticNs3662ArtinGaloisEqPart12
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticEqPart11
import Proofs.CoreArithmetic.ArtinGaloisNs3152CoreArithmetic2590
import Proofs.CoreArithmetic.Local2Done
import Proofs.CoreArithmetic.MatrixLinearNs2608Done
import Proofs.CoreArithmetic.CombinatoricsGraphNs342Done
import Proofs.CoreArithmetic.MatrixLinearNs86Done
import Proofs.CoreArithmetic.HeightDone
import Proofs.CoreArithmetic.PolynomialRingsNs106Done
import Proofs.CoreArithmetic.CoreArithmeticNs2264Done
import Proofs.CoreArithmetic.PairDone
import Proofs.CoreArithmetic.ArtinGaloisNs2148Done
import Proofs.CoreArithmetic.PointBoundsDone
import Proofs.CoreArithmetic.VariantsDone

namespace Arithmetic2.CoreArithmeticNs3662

theorem disjointDef : CoreArithmeticNs168 :=
  ⟨artin_galois_eq_lem_6278, core_arithmetic_eq_lem_7558, fun c a => (ArtinGaloisNs3152.done c a).2.2, Local2.done, MatrixLinearNs2608.done, CombinatoricsGraphNs342.done,
    fun G _ _ _ => ⟨(ArtinGaloisNs3152.done G.polynomial_rings_mem_of_has_deriv_deriv_lem G.val_fld_1726).2.1, (ArtinGaloisNs3152.done G.polynomial_rings_mem_of_has_deriv_deriv_lem G.val_fld_1726).1⟩, MatrixLinearNs86.done, Height.done,
    PolynomialRingsNs106.done, CoreArithmeticNs2264.done, Pair.done, ArtinGaloisNs2148.done⟩

theorem core_arithmetic_prop_lem_22 : IsArtinGaloisEqPred696 := disjointDef.core_arithmetic_prop_lem_22

open ArtinGaloisNs2148 in
theorem matrix_linear_eq_lem_7804 : PointBounds.ArtinGaloisNs206 :=
  have c := artin_galois_eq_lem_6278
  have p := core_arithmetic_prop_lem_22.pairing
  have a := matrix_linear_eq_lem_10750 c
  have e : IsPolynomialRingsEqPred920 := ⟨a, core_arithmetic_eq_lem_17304 c a, artin_galois_eq_lem_8584 c a (core_arithmetic_eq_lem_17304 c a), matrix_linear_eq_lem_2886 c schemes_curves_eq_lem_3916 a⟩
  ⟨c, p, schemes_curves_eq_lem_3916, inf_place_fin_place_norm_eq_lem c, e, artin_galois_eq_lem_534 c, artin_galois_eq_lem_3430 e, matrix_linear_eq_lem_738 c core_arithmetic_eq_lem_4614, core_arithmetic_eq_lem_17532 c p, artin_galois_ne_zero_lem_850 c p,
    artin_galois_eq_lem_7586 (matrix_linear_mem_lem_706 c schemes_curves_eq_lem_3916 e) (artin_galois_eq_lem_534 c), artin_galois_eq_lem_5008⟩

theorem schemes_curves_prop_of_fin_place_lem : PointBounds.FinrankStruct68 ∧ PointBounds.IsFinrankExistsPred168 ∧ PointBounds.IsFinrankExistsPred14 ∧ IsArtinGaloisIffPred38 := PointBounds.done matrix_linear_eq_lem_7804 core_arithmetic_prop_lem_22.bound

end Arithmetic2.CoreArithmeticNs3662
