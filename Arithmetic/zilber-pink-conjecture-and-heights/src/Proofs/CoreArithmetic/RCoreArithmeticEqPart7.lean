import Proofs.CoreArithmetic.RCoreArithmetic3646
import Proofs.MatrixLinear.MatrixLinearNs2530FinrankSubmoduleIff
import Proofs.PolynomialRings.EPolynomialRings570
import Proofs.ArtinGalois.CArtinGaloisLePart3
import Proofs.ArtinGalois.ArtinGaloisNs1126Exists188
import Proofs.PolynomialRings.ArtinGaloisNs1126LogHeightCard
import Proofs.CoreArithmetic.GSumEq26
import Proofs.ArtinGalois.HArtinGaloisEqPart3
import Proofs.CoreArithmetic.PolynomialRingsNs768NcardSuppEq
import Proofs.CoreArithmetic.CoreArithmeticNs1418CoreArithmeticEqPart3
import Proofs.CoreArithmetic.MatrixLinearNs1428CoreArithmeticEqPart5

set_option autoImplicit false
namespace MixedShimuraBounds.R
open PureShimura MixedShimura CoreArithmeticNs432
theorem core_arithmetic_eq_lem_4824 : IsCoreArithmeticExistsPred168 :=
  have rel := MatrixLinearNs2372.ComplexAnalyticNs108.I.combinatorics_graph_eq_lem_3470 (core_arithmetic_eq_lem_15466 ⟨⟩) (core_arithmetic_eq_lem_24112 ⟨⟩)
  have fr := PureShimuraBounds.PolynomialRingsNs768.ncard_supp_eq_zero_of_lin_indep_lem (core_arithmetic_eq_lem_17686 ⟨⟩) (core_arithmetic_eq_lem_18402 ⟨⟩)
  have polynomial_rings_eq_lem_2166 := MatrixLinearNs1216.MatrixLinearNs494.matrix_linear_prop_lem_1296 core_arithmetic_eq_lem_4802.lv core_arithmetic_eq_lem_4802.core_arithmetic_le_lem_6338 core_arithmetic_eq_lem_4802.val_fld_3436 core_arithmetic_eq_lem_4802.val_fld_3346 (core_arithmetic_eq_lem_9980 ⟨⟩)
    (MatrixLinearNs2372.ComplexAnalyticNs108.complex_analytic_eq_lem_424 (core_arithmetic_eq_lem_24362 ⟨⟩) (core_arithmetic_eq_lem_16444 ⟨⟩) (core_arithmetic_eq_lem_19864 ⟨⟩) (core_arithmetic_eq_lem_15666 ⟨⟩)) (MatrixLinearNs2372.ComplexAnalyticNs108.complex_analytic_le_lem_64 MatrixLinearNs2372.ComplexAnalyticNs108.polynomial_rings_eq_lem_4878)
    (core_arithmetic_eq_lem_9996 ⟨⟩) (core_arithmetic_eq_lem_12152 ⟨⟩) (PureShimuraBounds.H.G.sum_eq_lem_26 core_arithmetic_eq_lem_4802.ch core_arithmetic_eq_lem_4802.aut core_arithmetic_eq_lem_4802.lv core_arithmetic_eq_lem_4802.core_arithmetic_le_lem_6338 core_arithmetic_eq_lem_4802.val_fld_3436 core_arithmetic_eq_lem_4802.val_fld_3346 (core_arithmetic_eq_lem_4346 ⟨⟩) MatrixLinearNs2372.ComplexAnalyticNs108.card_eq_lem_206)
  have lv := H.E.polynomial_rings_prop_lem_570 core_arithmetic_eq_lem_4802.norm_exists_lem_134 core_arithmetic_eq_lem_4802.ub (core_arithmetic_eq_lem_8092 ⟨⟩) (core_arithmetic_eq_lem_15420 ⟨⟩) (core_arithmetic_eq_lem_6876 ⟨⟩) (core_arithmetic_eq_lem_9980 ⟨⟩) (core_arithmetic_eq_lem_15466 ⟨⟩) (core_arithmetic_eq_lem_16020 ⟨⟩)
    (core_arithmetic_eq_lem_21344 ⟨⟩) (core_arithmetic_eq_lem_10478 ⟨⟩) rel (MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsNs1186.combinatorics_graph_eq_lem_6124 (core_arithmetic_eq_lem_750 ⟨⟩) (core_arithmetic_eq_lem_16020 ⟨⟩) (core_arithmetic_eq_lem_7686 ⟨⟩)) (core_arithmetic_eq_lem_8134 ⟨⟩)
    (core_arithmetic_eq_lem_11998 ⟨⟩) (core_arithmetic_eq_lem_5894 ⟨⟩) (core_arithmetic_eq_lem_21680 ⟨⟩) (core_arithmetic_eq_lem_10984 ⟨⟩) (core_arithmetic_eq_lem_25004 ⟨⟩) (core_arithmetic_eq_lem_14264 ⟨⟩) (core_arithmetic_eq_lem_21390 ⟨⟩)
    (core_arithmetic_eq_lem_16338 ⟨⟩) (core_arithmetic_eq_lem_3078 ⟨⟩) (core_arithmetic_eq_lem_15640 ⟨⟩) polynomial_rings_eq_lem_2166
  MixedShimura.R.C.artin_galois_eq_lem_8760 core_arithmetic_eq_lem_3384.wt (MixedShimura.R.C.artin_galois_eq_lem_6644 CoreArithmeticNs1418.core_arithmetic_eq_lem_11272 CoreArithmeticNs1418.core_arithmetic_eq_lem_13504 (core_arithmetic_eq_lem_24112 ⟨⟩) rel (core_arithmetic_eq_lem_8718 ⟨⟩) (core_arithmetic_eq_lem_18344 ⟨⟩) (core_arithmetic_eq_lem_16266 ⟨⟩)
      (core_arithmetic_eq_lem_21572 ⟨⟩) (core_arithmetic_eq_lem_3994 ⟨⟩) core_arithmetic_eq_lem_4802.core_arithmetic_le_lem_6338 core_arithmetic_eq_lem_3384.wt o.core_arithmetic_eq_lem_4800 (MatrixLinearNs2530.matrix_linear_eq_lem_9284 core_arithmetic_eq_lem_14936.m0 core_arithmetic_eq_lem_14936.k core_arithmetic_eq_lem_14936.matrix_linear_eq_lem_11420) lv)
    (H.U.ArtinGaloisNs1126.artin_galois_eq_lem_8962 core_arithmetic_eq_lem_3384.wt core_arithmetic_eq_lem_3384.h0 PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs16.linear_recurrence_eq_lem_668 fr (core_arithmetic_eq_lem_21572 ⟨⟩) (core_arithmetic_eq_lem_25798 ⟨⟩))
    (H.U.ArtinGaloisNs1126.polynomial_rings_prop_lem_1080 core_arithmetic_eq_lem_3384.wt core_arithmetic_eq_lem_3384.h0 PureShimuraBounds.PolynomialRingsNs768.abelian_heights_eq_lem_3072 PureShimuraBounds.PolynomialRingsNs768.mono PureShimuraBounds.PolynomialRingsNs768.CoreArithmeticNs16.linear_recurrence_eq_lem_668 fr
      (H.PolynomialRingsNs1790.PolynomialRingsNs1764.matrix_linear_eq_of_inj_lem_16 (core_arithmetic_eq_lem_21572 ⟨⟩) (core_arithmetic_eq_lem_18402 ⟨⟩) (core_arithmetic_eq_lem_10224 ⟨⟩) (core_arithmetic_eq_lem_21276 ⟨⟩) (core_arithmetic_eq_lem_10554 ⟨⟩)))
theorem core_arithmetic_prop_lem_3310 {F : ℕ → ℕ} (g : PureShimuraBounds.PolynomialRingsNs712 F) {S : WittSubspaceNs1120} (h : ∀ D R, PureShimuraBounds.ArtinGaloisNs818 D R → PureShimuraBounds.H.ArtinGaloisNs846 S D (F R)) : IsWittSubspaceExistsPred94 (PureShimuraBounds.IsCombinatoricsGraphLePred60 F) S :=
  core_arithmetic_prop_lem_3646 o.matrix_linear_le_lem_378 PureShimuraBounds.H.artin_galois_eq_lem_9418 core_arithmetic_eq_lem_4824 g h
end MixedShimuraBounds.R
