import Proofs.CoreArithmetic.CoreArithmeticNs1846SchemesCurvesNs36
import Proofs.CoreArithmetic.CoreArithmeticNs1418CoreArithmeticEq
import Proofs.CoreArithmetic.GCoreArithmeticLePart2
import Proofs.CoreArithmetic.GCoreArithmeticEqPart10
import Proofs.CoreArithmetic.GPolynomialRingsEqPart2
import Proofs.AbelianHeights.ANcardLe102
import Proofs.PolynomialRings.KCoreArithmeticNs1748
import Proofs.AbelianHeights.LAbelianHeightsEq
import Proofs.CoreArithmetic.SAbsLe1282
import Proofs.PolynomialRings.PolynomialRingsNs58CoreArithmeticEq
import Proofs.MatrixLinear.ArtinGaloisNs1838CoreArithmeticNs226

set_option autoImplicit false

namespace ArtinGaloisNs298.J
open MatrixLinearNs2372 CoreArithmeticNs1846

theorem core_arithmetic_eq_lem_19134 : G.IsPolynomialRingsEqPred708 :=
  G.polynomial_rings_prop_lem_112 (CoreArithmeticNs2720.core_arithmetic_eq_lem_24544 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_3062 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_4004 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_1724 ⟨⟩)
    (CoreArithmeticNs2720.core_arithmetic_eq_lem_9672 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_10824 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_20032 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_15466 ⟨⟩)

theorem core_arithmetic_le_lem_4776 : IsWittSubspaceEqPred1046 :=
  G.polynomial_rings_prop_lem_1222 (CoreArithmeticNs2720.core_arithmetic_eq_lem_24544 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_3062 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_4004 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_1724 ⟨⟩)
    (CoreArithmeticNs2720.core_arithmetic_eq_lem_9672 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_10824 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_20032 ⟨⟩) (CoreArithmeticNs2720.core_arithmetic_eq_lem_15466 ⟨⟩) (CoreArithmeticNs1418.J.core_arithmetic_iff_lem_596)
    (MatrixLinearNs1854.matrix_linear_eq_lem_9222 CoreArithmeticNs1418.J.core_arithmetic_eq_lem_22106 CoreArithmeticNs1418.IsCombinatoricsGraphLtPred14.matrix_linear_eq_lem_4310) (CoreArithmeticNs1418.IsCombinatoricsGraphLtPred14.eqn (CoreArithmeticNs2720.core_arithmetic_eq_lem_21038 ⟨⟩) CoreArithmeticNs1418.IsCombinatoricsGraphLtPred14.cut) (CoreArithmeticNs1418.J.core_arithmetic_eq_lem_4152)

theorem core_arithmetic_eq_lem_24 {n : ℕ} (hn : 5 ≤ n) : G.ConvexMeasureNs1966 (n + 1) :=
  have matrixLinearDef_1624 := core_arithmetic_eq_lem_5050 ⟨⟩
  have l := core_arithmetic_eq_lem_7944 ⟨⟩
  have b := core_arithmetic_eq_lem_12406 ⟨⟩
  have go := G.core_arithmetic_iff_lem_538 core_arithmetic_eq_lem_19134 (hn.trans n.le_succ)
  have al := OptimalSubvarieties.C.matrix_linear_eq_lem_13406 matrixLinearDef_1624 l b.hB1 go b.val_fld_5832 b.val_fld_5970 b.val_fld_656 b.val_fld_4622 b.val_fld_4704 b.val_fld_6416
  have fa := OptimalSubvarieties.MatrixLinearNs1428.complex_analytic_eq_lem_718 OptimalSubvarieties.MatrixLinearNs1428.polynomial_rings_eq_lem_4394 (core_arithmetic_eq_lem_8738 ⟨⟩) go
  have ju := OptimalSubvarieties.matrix_linear_prop_lem_382 matrixLinearDef_1624 l (core_arithmetic_eq_lem_9982 ⟨⟩) b (core_arithmetic_eq_lem_23222 ⟨⟩) go al fa.1
  have idealSubmoduleDef := OptimalSubvarieties.matrix_linear_prop_lem_288 matrixLinearDef_1624 l b go al
  ⟨go, OptimalSubvarieties.C.matrix_linear_eq_lem_8508 matrixLinearDef_1624 l b.hB1 go b.val_fld_5832 b.val_fld_4704, al, OptimalSubvarieties.C.matrix_linear_eq_lem_4826 matrixLinearDef_1624 l b.hB1 (G.core_arithmetic_iff_lem_538 core_arithmetic_eq_lem_19134 hn) b.val_fld_5832 b.val_fld_656 b.val_fld_4704,
    fa.1, fa.2, ju, idealSubmoduleDef, OptimalSubvarieties.matrix_linear_prop_lem_1348 matrixLinearDef_1624 l b go ju idealSubmoduleDef, OptimalSubvarieties.MatrixLinearNs1842.K.matrix_linear_eq_lem_13184 _⟩

theorem linear_recurrence_iff_lem_14 : G.ConvexMeasureNs1966 6 := core_arithmetic_eq_lem_24 le_rfl
theorem matrix_linear_eq_zero_lem_944 : G.ConvexMeasureNs1966 7 := core_arithmetic_eq_lem_24 (by norm_num)
theorem core_arithmetic_eq_lem_2278 : G.ConvexMeasureNs1966 8 := core_arithmetic_eq_lem_24 (by norm_num)
theorem core_arithmetic_eq_lem_20046 : G.ConvexMeasureNs1966 9 := core_arithmetic_eq_lem_24 (by norm_num)
theorem core_arithmetic_eq_lem_11386 : H.MvpolyPolyInfPlaceStruct4 (CoreArithmeticNs1418.absDef_436 20) := G.core_arithmetic_eq_lem_10798 (CoreArithmeticNs2720.core_arithmetic_eq_lem_15466 ⟨⟩)
theorem matrix_linear_eq_lem_3238 : H.IsFinrankLePred28 := G.core_arithmetic_le_lem_6558 (core_arithmetic_eq_lem_22150 ⟨⟩)
theorem core_arithmetic_eq_lem_90 : H.IsMatrixLinearExistsPred482 := G.complex_analytic_prop_lem_94 matrix_linear_eq_zero_lem_944.val_fld_4624
theorem abelian_heights_eq_lem_1080 : L.IsFinrankExistsPred138 := L.abelian_heights_eq_lem_1080 (core_arithmetic_eq_lem_5518 ⟨⟩) (core_arithmetic_eq_lem_8358 ⟨⟩) core_arithmetic_le_lem_4776
theorem convexMeasureDef_42 (g M : ℕ) (l : ConvexMeasureSitesNs 8 g M) : OptimalSubvarieties.MatrixLinearNs1842.Lw g M := G.core_arithmetic_prop_lem_3036 core_arithmetic_eq_lem_19134 CoreArithmeticNs1418.J.core_arithmetic_iff_lem_596 (l.mono (by norm_num) le_rfl)
  (L.abelian_heights_eq_lem_2642 (core_arithmetic_eq_lem_5518 ⟨⟩) (core_arithmetic_eq_lem_8358 ⟨⟩) core_arithmetic_le_lem_4776 (l.convex_measure_eventually_lem_2.mono (by norm_num) le_rfl))
theorem matrix_linear_prop_lem_590 : OptimalSubvarieties.IsAbsExistsPred32 :=
  OptimalSubvarieties.ArtinGaloisNs1838.matrix_linear_prop_lem_590 (core_arithmetic_eq_lem_24544 ⟨⟩) (core_arithmetic_eq_lem_3062 ⟨⟩) (core_arithmetic_eq_lem_22260 ⟨⟩) (core_arithmetic_eq_lem_3984 ⟨⟩) (core_arithmetic_eq_lem_23262 ⟨⟩) (core_arithmetic_eq_lem_3040 ⟨⟩) (core_arithmetic_eq_lem_5084 ⟨⟩)
    (core_arithmetic_eq_lem_21340 ⟨⟩) (core_arithmetic_eq_lem_25272 ⟨⟩) (core_arithmetic_eq_lem_19010 ⟨⟩) (core_arithmetic_eq_lem_8086 ⟨⟩) (core_arithmetic_eq_lem_4764 ⟨⟩)
theorem matrix_linear_prop_lem_1792 : OptimalSubvarieties.IsSubmoduleAbsIffPred2 :=
  OptimalSubvarieties.ArtinGaloisNs1838.matrix_linear_prop_lem_1792 (core_arithmetic_eq_lem_24544 ⟨⟩) (core_arithmetic_eq_lem_3062 ⟨⟩) (core_arithmetic_eq_lem_22260 ⟨⟩) (core_arithmetic_eq_lem_3984 ⟨⟩) (core_arithmetic_eq_lem_23262 ⟨⟩) (core_arithmetic_eq_lem_3040 ⟨⟩) (core_arithmetic_eq_lem_5084 ⟨⟩)
    (core_arithmetic_eq_lem_21340 ⟨⟩) (core_arithmetic_eq_lem_25272 ⟨⟩) (core_arithmetic_eq_lem_19010 ⟨⟩) (core_arithmetic_eq_lem_8086 ⟨⟩) (core_arithmetic_eq_lem_4764 ⟨⟩)

structure CoreArithmeticNs706 : Prop where
  iso : CardStruct2
  core_arithmetic_eq_lem_14142 : IsMvpolyPolyExistsPred112
  card_le_of_mvpoly_poly_lem_20 : IsMvpolyPolyTotDegEqZeroPred
  core_arithmetic_eq_lem_18220 : IsWittSubspaceExistsPred30
  hb : IsMvpolyPolyFinrankLePred4
  sum_mem_of_ideal_lem_10 : IsWittSubspaceExistsPred94
  abelian_heights_prop_of_finrank_lem_2 : IsWittSubspaceExistsPred162
  sl : IsSubmoduleExistsPred24
  pair : IsMvpolyPolySubmoduleExistsPred8
  artin_galois_eq_lem_3910 : IsWittSubspaceEqPred1548
  polynomial_rings_eq_lem_5784 : IsWittSubspaceEqPred660
  size : ∀ g M r 𝔲 (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) R, ConvexMeasureSitesNs 9 g M → CombinatoricsGraphNs938 g r M R → D.CoreArithmeticNs2664 (OptimalSubvarieties.absDef_574 g r) (CoreArithmeticNs1418.E 9 R)

theorem core_arithmetic_prop_lem_672 (c : IsMvpolyPolyTotDegEqZeroPred) : IsNcardAbsLePred32 :=
  S.core_arithmetic_prop_lem_672 CoreArithmeticNs1418.abs_exists_lem (core_arithmetic_eq_lem_5050 ⟨⟩) (core_arithmetic_eq_lem_7944 ⟨⟩) (core_arithmetic_eq_lem_12406 ⟨⟩) N.core_arithmetic_eq_lem_13734 core_arithmetic_le_lem_4776 c linear_recurrence_iff_lem_14.alg matrix_linear_prop_lem_1792

theorem core_arithmetic_eq_lem_25424 (o : CoreArithmeticNs706) : IsWittSubspaceEqPred242 :=
  abelian_heights_eq_lem_1344 (core_arithmetic_eq_lem_17966 ⟨⟩) (G.polynomial_rings_eq_lem_6584 core_arithmetic_eq_lem_20046.alg o.size)
    (o.polynomial_rings_eq_lem_5784 K.tac_step_4 o.iso o.core_arithmetic_eq_lem_14142 o.core_arithmetic_eq_lem_18220 o.abelian_heights_prop_of_finrank_lem_2 (o.artin_galois_eq_lem_3910 o.core_arithmetic_eq_lem_18220 o.hb o.sum_mem_of_ideal_lem_10) o.sl o.pair) (core_arithmetic_prop_lem_672 o.card_le_of_mvpoly_poly_lem_20)
    (A.all CoreArithmeticNs1418.abs_exists_lem (core_arithmetic_eq_lem_21344 ⟨⟩))

theorem core_arithmetic_eq_lem_15276 (o : CoreArithmeticNs706) : IsMvpolyPolyAbsExistsPred16 ∧ IsMvpolyPolyIffPred14 :=
  OptimalSubvarieties.PolynomialRingsNs58.core_arithmetic_eq_lem_226 (core_arithmetic_eq_lem_5050 ⟨⟩) (core_arithmetic_eq_lem_7944 ⟨⟩) (core_arithmetic_eq_lem_9982 ⟨⟩) (core_arithmetic_eq_lem_12406 ⟨⟩) (core_arithmetic_eq_lem_12708 ⟨⟩) core_arithmetic_le_lem_4776 linear_recurrence_iff_lem_14.alg linear_recurrence_iff_lem_14.matrix_linear_eq_zero_lem_420
    (core_arithmetic_eq_lem_25424 o)

end ArtinGaloisNs298.J
