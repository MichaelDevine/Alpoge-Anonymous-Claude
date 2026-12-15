import Proofs.WittSubspace.SearchHeightsProdLe32
import Proofs.PolynomialRings.PolynomialRingsNs836MvpolyPolyIdeal
import Proofs.LinearRecurrence.SearchHeightsLinearRecurrenceEqPart3
import Proofs.PolynomialRings.PolynomialRingsNs1872PolynomialRingsEq
import Proofs.LinearRecurrence.SearchHeightsLinearRecurrenceEqPart2
import Proofs.PolynomialRings.SearchHeightsMatrixLinearExists
import Proofs.LinearRecurrence.SearchHeightsMvpolyPolyEq
import Proofs.LinearRecurrence.SearchHeightsLinearRecurrenceComputable
import Proofs.MatrixLinear.SearchHeightsMatrixLinearMem
import Proofs.PolynomialRings.PolynomialRingsNs616PolynomialRingsNe
import Proofs.CombinatoricsGraph.SearchHeightsCombinatoricsGraphEq
import Proofs.ArtinGalois.SearchHeightsSumEq32
import Proofs.PolynomialRings.SearchHeightsPolynomialRingsEqPart5
import Proofs.PolynomialRings.SearchHeightsMatrixLinearEq
import Proofs.LinearRecurrence.SearchHeightsMatrixLinearEq
import Proofs.PolynomialRings.SearchHeightsPolynomialRingsEqPart4
import Proofs.PolynomialRings.SearchHeightsPolynomialRingsEqPart2
import Proofs.CoreArithmetic.SearchHeightsCoreArithmeticEq
import Proofs.PolynomialRings.SearchHeightsPolynomialRingsEqPart3
import Proofs.AbelianHeights.SearchHeightsMvpolyPolyEq
import Proofs.PolynomialRings.SchemeSettingPolynomialRingsEqPart3
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

namespace Arithmetic2.SearchHeights

open V.SchemeSetting V.EffectiveForm

theorem core_arithmetic_eq_lem_9330 : MvpolyPolyStruct146 := linear_recurrence_eq_lem_190 polynomial_rings_eq_lem_4126 linear_recurrence_prop_lem_14

theorem core_arithmetic_eq_lem_15592 : ComputableStruct8 := linear_recurrence_eq_lem_932 polynomial_rings_eq_lem_4126 core_arithmetic_eq_lem_9330

theorem schemes_curves_eq_lem_1492 : ComputableComputableStruct := polynomial_rings_eq_lem_6710 polynomial_rings_eq_lem_4126 core_arithmetic_eq_lem_9330 core_arithmetic_eq_lem_15592

theorem CoreArithmeticNs3118.mono {G G' : ℕ → ℕ} (h : CoreArithmeticNs3118 G) (le : ∀ g, G g ≤ G' g) : CoreArithmeticNs3118 G' :=
  fun g P T m f a b c d e i j k l F _ _ y s => (h g P T m f a b c d e i j k l F y s).imp
    (Exists.imp fun H p => ⟨p.1, (combinatorics_graph_eq_lem_6106 _ Unit _ _ H H).1 (le g) p.2.1, p.2.2⟩) fun p =>
      p.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le _))
        (add_nonneg zero_le_one ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)))

theorem core_arithmetic_prop_lem_160 {k : ℕ} (bound : CoreArithmeticNs3118 fun g => ack k (g + 5)) (log : IsMatrixDetSumExistsPred8)
    (basis : SchemesCurvesStruct112) (forms : MatrixDetInjStruct2) (model : PrimeStruct158) : ArtinGaloisNs50 :=
  have dual := core_arithmetic_eq_lem_4984 polynomial_rings_eq_lem_4126 basis
  have clear := mvpoly_poly_ideal_eq_lem_44 polynomial_rings_eq_lem_4126
  linear_recurrence_eq_lem_58 ⟨_, computable₂_ack.comp (.const k) (Primrec.nat_add.comp .id (.const 5)).to_comp,
      fun _ _ h => ack_mono_right k (Nat.add_le_add_right h 5), bound⟩ combinatorics_graph_eq_lem_6106 linear_recurrence_prop_lem_14
    (polynomial_rings_eq_lem_7150 polynomial_rings_eq_lem_4126 combinatorics_graph_eq_lem_6106 core_arithmetic_eq_lem_9330 linear_recurrence_prop_lem_14) log_height_finrank_log_le_lem_38
    (polynomial_rings_eq_lem_1456 polynomial_rings_eq_lem_4126 combinatorics_graph_eq_lem_6106 core_arithmetic_eq_lem_9330 linear_recurrence_prop_lem_14 core_arithmetic_eq_lem_15592 schemes_curves_eq_lem_1492 clear
      (linear_recurrence_eq_lem_928 polynomial_rings_eq_lem_4126 core_arithmetic_eq_lem_9330 linear_recurrence_prop_lem_14 core_arithmetic_eq_lem_15592 schemes_curves_eq_lem_1492 clear)
      (core_arithmetic_eq_lem_7602 core_arithmetic_eq_lem_9330 core_arithmetic_eq_lem_15592 schemes_curves_eq_lem_1492)
      (abelian_heights_le_lem_166 polynomial_rings_eq_lem_4126 combinatorics_graph_eq_lem_6106 core_arithmetic_eq_lem_9330 log dual)
      (polynomial_rings_eq_lem_5040 polynomial_rings_eq_lem_4126 dual (artin_galois_eq_lem_3998 forms model))
      (polynomial_rings_eq_lem_7192 polynomial_rings_eq_lem_4126) (polynomial_rings_exists_lem_62 polynomial_rings_eq_lem_4126))

end Arithmetic2.SearchHeights
