import Proofs.CombinatoricsGraph.TCombinatoricsGraph672
import Proofs.CoreArithmetic.XCoreArithmeticNs1856
import Proofs.ArtinGalois.CoreArithmeticNs3752PolyCoeffNat
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearEqPart3
import Proofs.MatrixLinear.MatrixLinearNs1846MatrixLinearNs2566
import Proofs.CoreArithmetic.XCoreArithmeticExistsPart2
import Proofs.MatrixLinear.MatrixLinearNs2280AbsEq1002
import Proofs.PolynomialRings.PolynomialRingsNs1156PolynomialRingsEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3752
open PureShimura
variable {R : ℕ} {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ}
theorem core_arithmetic_eq_lem_24136 (h : MatrixLinearNs1292.ArtinGaloisNs3176 R D y t) : (MatrixLinearNs332 D y t).p R :=
  let ⟨s, J, j, E, r, A, P, a, b, c, d, e⟩ := h.2.1
  ⟨⟨artin_galois_iff_lem_370.2 s, R, le_rfl, J, j, E, r, A, P, a, b, c, d, e.1, e.2⟩, h.2.2.1, fun i => artin_galois_iff_of_matrix_lem.2 (h.2.2.2 i)⟩
theorem core_arithmetic_eq_lem_404 {s H φ c} (h : MatrixLinearNs1292.ArtinGaloisNs1778 R D s H φ c) : (PolynomialRingsNs988 H φ c).p R := ⟨artin_galois_iff_lem_370.2 h.2.1, artin_galois_iff_of_matrix_lem.2 h.2.2.1, h.2.2.2⟩
theorem core_arithmetic_eq_lem_9480 (h : MatrixLinearNs1292.ArtinGaloisNs842 R D y t) : CoreArithmeticNs3740.ArtinGaloisNs842 D y t ∧ (CoreArithmeticNs1934 D y t).p R :=
  let ⟨m, ρ, ψ, a, z, e, d⟩ := h
  ⟨⟨m, ρ, ψ, a, z, e, d.matrix_linear_eq_lem_14106.1⟩, core_arithmetic_eq_lem_24136 d.matrix_linear_eq_lem_14106.2, R, le_rfl, m, ρ, ψ, a, z, e, d.matrix_linear_eq_lem_14106.1, ⟨core_arithmetic_eq_lem_24136 d.matrix_linear_eq_lem_14106.2, d.sz.1, fun i => artin_galois_iff_of_matrix_lem.2 (d.sz.2.1 i),
    artin_galois_iff_of_matrix_lem.2 d.sz.2.2.1, artin_galois_iff_of_matrix_lem.2 d.sz.2.2.2.1, fun p => d.sz.2.2.2.2.1 p.1 p.2, fun i => artin_galois_iff_of_matrix_lem.2 (d.sz.2.2.2.2.2 i)⟩, fun i =>
    let ⟨H, φ, c, y', t', h1, h2, v⟩ := d.sub i
    ⟨H, φ, c, y', t', h1.1, h2.1, ⟨core_arithmetic_eq_lem_24136 h2, core_arithmetic_eq_lem_404 h1⟩, fun j => let ⟨H', φ', c', e', g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := v j
      ⟨H', φ', c', e', g1.1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278.1, core_arithmetic_eq_lem_404 g1, artin_galois_iff_of_matrix_lem.2 artin_galois_eq_lem_10278.2.1, R, le_rfl, artin_galois_eq_lem_10278.2.2⟩⟩⟩
theorem core_arithmetic_eq_lem_8676 (matrix_linear_le_of_matrix_lem_2 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) : X.CoreArithmeticNs1856 (IsCombinatoricsGraphLePred60 F) := fun n R b l => (PolynomialRingsNs1568.PolynomialRingsNs1156.polynomial_rings_exists_lem_290 b matrix_linear_le_of_matrix_lem_2 l).imp fun _ h =>
  ⟨h.1.trans (((ack_mono_right 6).iterate 18 (J.core_arithmetic_le_lem_8 g R)).trans (ArtinGaloisNs2270.core_arithmetic_le_lem_4370 g (by decide))), h.2⟩
theorem core_arithmetic_prop_lem_3220 [Sc] {S : WittSubspaceNs1120} (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (matrix_linear_le_of_matrix_lem_2 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) (IsSchemesCurvesNeZeroPred10 : CoreArithmeticNs3740.IsMatrixLinearEqZeroPred24 S) (mvpoly_poly_tot_deg_exists_lem_18 : W.MvpolyPolyAnalyticStruct4 S) (poly_prop_of_coeff_lem_4 : PureShimura.IsConvexMeasureEqPred2) (pr : CoreArithmeticNs3740.IsCompactEventuallyPred) (deriv_norm_integral_le_lem_2 : PolynomialRingsNs1568.MvpolyPolyIdealStruct6)
    (derivDef_58 : PolynomialRingsNs1568.PolynomialRingsStruct108) (sc : PolynomialRingsNs1568.IsDiffOnDiffDetExistsPred) (IsDerivExistsPred14 : PolynomialRingsNs1568.MvpolyPolyMatrixStruct36) (tb : W.IsMvpolyPolyTotDegExistsPred18) (IsNormLePred22 : PolynomialRingsNs1568.IsPolynomialRingsExistsPred364) (polynomialRingsDef_692 : PolynomialRingsNs1568.IsDiffOnDiffDerivNeZeroPred) (em : CoreArithmeticNs3740.MatrixLinearNs2600) (polynomial_rings_eq_lem_2330 : CoreArithmeticNs3740.MatrixLinearNs1258) (zp : MatrixLinearNs1846.MatrixLinearNs1382)
    (IsIntegralExistsPred : MatrixLinearNs1676.MatrixLinearNs1234) (fa : CoreArithmeticNs3740.MatrixLinearNs1318) (abs_lt_lem_58 : MatrixLinearNs1676.MatrixLinearNs1006) : X.CoreArithmeticNs3754 (MatrixLinearNs2282 (convex_measure_le_lem_54 105)) S := by
  rintro D n R ⟨y, t, c⟩ d l
  obtain ⟨cr, z⟩ := core_arithmetic_eq_lem_9480 c
  have b : ContainsSpecialLinear R := (artin_galois_iff_lem_370.1 z.1.1.1).1
  have cut : CoreArithmeticNs3740.CutOutInWeight D y t := let ⟨_, _, _, _, _, _, h⟩ := cr; h.cut
  have m : ∀ k x, Nat.ble k (convex_measure_le_lem_54 104) = true → MatrixLinearNs2282 k x ≤ MatrixLinearNs2282 (convex_measure_le_lem_54 104) x := fun k x h => mono_eq_lem_126 (Nat.le_of_ble_eq_true h) le_rfl
  have m' : ∀ k, Nat.ble k (convex_measure_le_lem_54 104) = true → MatrixLinearNs2282 k R ≤ MatrixLinearNs2282 (convex_measure_le_lem_54 104) (MatrixLinearNs2282 (convex_measure_le_lem_54 104) R) := fun k h => (m k R h).trans (matrix_linear_le_lem_576 _ _)
  have u : ∀ {P : ℕ → Prop} k, Nat.ble k (convex_measure_le_lem_54 104) = true → (∃ c ≤ MatrixLinearNs2282 k R, P c) → ∃ c ≤ MatrixLinearNs2282 (convex_measure_le_lem_54 104) (MatrixLinearNs2282 (convex_measure_le_lem_54 104) R), P c :=
    fun k h => .imp fun _ a => ⟨a.1.trans (m' k h), a.2⟩
  have v : ∀ {P : ℕ → Prop} k, Nat.ble k (convex_measure_le_lem_54 104) = true → (∃ c ≤ A k R, P c) → ∃ c ≤ MatrixLinearNs2282 (convex_measure_le_lem_54 104) (MatrixLinearNs2282 (convex_measure_le_lem_54 104) R), P c :=
    fun k h => .imp fun _ a => ⟨a.1.trans ((core_arithmetic_le_lem_2526 k R).trans (m' k h)), a.2⟩
  obtain ⟨c₁, l₁, h⟩ := (zp D y t cr n).core_arithmetic_eq_zero_lem_8 (R := R) ⟨z, l, trivial⟩
  obtain ⟨w₀, l₂, polynomial_rings_lt_lem_158, h⟩ := h.core_arithmetic_eq_zero_lem_8 (R := R) ⟨z, l, trivial⟩
  obtain ⟨c₂, l₃, e⟩ := (em w₀ polynomial_rings_lt_lem_158 D y t cut n).core_arithmetic_eq_zero_lem_8 (R := MatrixLinearNs2282 (convex_measure_le_lem_54 104) R) ⟨(MatrixLinearNs332 D y t).mono z.1 (matrix_linear_le_lem_576 _ _), l.trans (matrix_linear_le_lem_576 _ _), l₂⟩
  obtain ⟨c, lc, h⟩ := PolynomialRingsNs1568.T.combinatorics_graph_prop_lem_174 (w₀ := w₀) (b.trans (m' 0 rfl)) matrix_linear_le_lem_368 matrix_linear_le_of_matrix_lem_2 IsSchemesCurvesNeZeroPred10 mvpoly_poly_tot_deg_exists_lem_18 cut (l.trans (m' 0 rfl)) d
    ⟨c₁, le_trans l₁ (matrix_linear_le_lem_576 _ _), polynomial_rings_lt_lem_158, fun D ι X t a b c d M w B e f g => let ⟨r, z, w', v, h1, h2, h3, h4, h5⟩ := h D ι X t a b c d M w B e f g
      ⟨r, z, w', v, h1, h2, h3, h4, fun l y a b c d e => (h5 l y a b c d e).imp_right (.imp fun _ x => ⟨x.1, fun i => ⟨(x.2 i).1, (x.2 i).2⟩⟩)⟩⟩
    ⟨c₂, le_trans l₃ (m _ _ rfl), e.core_arithmetic_eq_lem_15082.elim fun _ x => x⟩
    (u _ rfl (((polynomial_rings_eq_lem_2330 D y t cut n).core_arithmetic_eq_zero_lem_8 (R := R) ⟨z.1, l, trivial⟩).imp fun _ x => ⟨x.1, x.2.core_arithmetic_eq_lem_15082.elim fun _ x => x⟩))
    (u _ rfl (((IsIntegralExistsPred D y t cut n).core_arithmetic_eq_zero_lem_8 (R := R) ⟨z.1, l, trivial⟩).imp fun _ x => ⟨x.1, x.2.core_arithmetic_eq_lem_15082.elim fun _ x => x⟩))
    (v _ rfl (PolynomialRingsNs1568.matrix_linear_exists_lem_1192 b matrix_linear_le_of_matrix_lem_2 pr l)) (v _ rfl (PolynomialRingsNs1568.K.polynomial_rings_exists_lem_514 b poly_prop_of_coeff_lem_4 matrix_linear_le_of_matrix_lem_2 pr deriv_norm_integral_le_lem_2 IsNormLePred22 polynomialRingsDef_692 l)) (v _ rfl (PolynomialRingsNs1568.H.X.core_arithmetic_exists_lem_1006 b poly_prop_of_coeff_lem_4 matrix_linear_le_of_matrix_lem_2 pr deriv_norm_integral_le_lem_2 derivDef_58 sc IsDerivExistsPred14 tb IsNormLePred22 polynomialRingsDef_692 l))
    (v _ rfl (PolynomialRingsNs1568.PolynomialRingsNs1156.polynomial_rings_exists_lem_290 b matrix_linear_le_of_matrix_lem_2 l)) (u _ rfl ((fa n).core_arithmetic_eq_zero_lem_8 (R := R) l)) (u _ rfl ((abs_lt_lem_58 n).core_arithmetic_eq_zero_lem_8 (R := R) l))
  refine ⟨c, lc.trans ((core_arithmetic_le_lem_2526 99 _).trans ?_), h⟩
  rw [← inj_eq_lem_186, ← inj_eq_lem_186]
  exact mono_eq_lem_126 (Nat.le_of_ble_eq_true rfl) le_rfl
end PureShimuraBounds.CoreArithmeticNs3752
