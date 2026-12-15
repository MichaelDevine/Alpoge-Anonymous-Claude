import Proofs.PolynomialRings.GPolynomialRingsLe
import Proofs.MatrixLinear.CMatrixLinearEq
import Proofs.ComplexAnalytic.MatrixLinearNs1428MatrixExistsPred76
import Proofs.CoreArithmetic.MatrixLinearNs1428PolynomialRingsEq
import Proofs.MatrixLinear.MatrixLinearNs1842SubmoduleAbs24

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisNs298.G
open MatrixLinearNs2372 MatrixLinearNs2372.N CoreArithmeticNs1418 CoreArithmeticNs1418.G

theorem core_arithmetic_le_lem_1186 {g M b : ℕ} (h : ConvexMeasureSitesNs 2 g M) (tac_step_4 : CoreArithmeticNs1418.CoreArithmeticNs3170 g M b) : OptimalSubvarieties.CoreArithmeticNs3170 g M (1 / zmodZmodDef g) (IsCoreArithmeticIffPred24 g M) := by
  have hg : g ≤ g + 65536 := Nat.le_add_right _ _
  have r1 := abs_le_lem_1282 (ConvexMeasureSitesNs.matrix_linear_mem_of_mvpoly_poly_lem_134 g) hg
  have abelianHeightsDef_260 := (abs_le_lem_940 (D := zmodZmodDef g) ((ConvexMeasureSitesNs.matrix_linear_mem_of_mvpoly_poly_lem_134 g).E 1) (core_arithmetic_le_lem_5026 1 hg) (by omega)).1
  rw [abs_le_lem_1444] at abelianHeightsDef_260
  exact ⟨tac_step_4.polynomial_rings_prop_lem_952, ⟨one_div_pos.2 (Nat.cast_pos.2 (abelian_heights_lt_lem_88 g)), fun τ hτ => (tac_step_4.red.1 τ hτ).imp fun γ h => tac_step_4.red.2.1 _ h⟩,
    tac_step_4.base, ⟨_, Nat.cast_pos.2 (Nat.succ_pos _), AbelianHeightsNs132.combinatorics_graph_prop_lem_1142 (abelian_heights_lt_lem_88 g) (abelianHeightsDef_260.trans h.le) le_rfl⟩, tac_step_4.galois_mem_lem_4⟩

theorem core_arithmetic_iff_lem_538 (h : IsPolynomialRingsEqPred708) {k : ℕ} (hk : 5 ≤ k) : OptimalSubvarieties.IsMatrixExistsPred246 k := fun g M l =>
  ⟨_, _, core_arithmetic_le_lem_1186 (l.mono (by omega) le_rfl) (h g M (l.mono hk le_rfl))⟩

theorem core_arithmetic_prop_lem_3036 (h : IsPolynomialRingsEqPred708) (hq : ∀ g M, 0 < M → ∀ T, T ∈ IsCoreArithmeticIffPred24 g M ↔ ComplexAnalyticNs108.IsCardExistsPred94 T) {g M : ℕ} (l : ConvexMeasureSitesNs 6 g M)
    (lc : OptimalSubvarieties.MatrixLinearNs1842.IsFinrankExistsPred108 (g + g) M) : OptimalSubvarieties.MatrixLinearNs1842.Lw g M := by
  have k : ∀ G, ConvexMeasureSitesNs 5 G M → ∃ c 𝒯, OptimalSubvarieties.CoreArithmeticNs3170 G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ ComplexAnalyticNs108.IsCardExistsPred94 U := fun G l =>
    ⟨_, _, core_arithmetic_le_lem_1186 (l.mono (by norm_num) le_rfl) (h G M l), hq G M l.1⟩
  refine ⟨(h g M (l.mono (by norm_num) le_rfl)).dvd, ?_, lc⟩
  rintro G (rfl | rfl)
  exacts [k _ (l.mono (by norm_num) le_rfl), k _ l.convex_measure_eventually_lem_2]

structure ConvexMeasureNs1966 (k : ℕ) : Prop where
  good : OptimalSubvarieties.IsMatrixExistsPred246 k
  matrix_linear_eq_zero_lem_420 : OptimalSubvarieties.IsMatrixMemPred8 k
  alg : OptimalSubvarieties.IsMvpolyPolyFinrankLePred10 k
  pair : OptimalSubvarieties.IsMvpolyPolyCoeffIffPred10 k
  as : OptimalSubvarieties.IsMatrixExistsPred24 k
  sum_le_lem_864 : OptimalSubvarieties.IsPolynomialRingsExistsPred334 k
  jump : OptimalSubvarieties.IsMatrixExistsPred204 k
  idealSubmoduleDef : OptimalSubvarieties.IsPolynomialRingsMemPred4 k
  polynomial_rings_dvd_of_mvpoly_poly_lem_10 : OptimalSubvarieties.IsMatrixExistsPred72 k
  val_fld_4624 : OptimalSubvarieties.MatrixLinearNs1842.IsSumProdExistsPred4 k

theorem core_arithmetic_eq_lem_24 (h : IsPolynomialRingsEqPred708) (c : MatrixLinearNs1428.Core) (m : MatrixLinearNs1428.ArtinGaloisNs80) (G : OptimalSubvarieties.PolynomialRingsStruct232) (l : OptimalSubvarieties.coreArithmeticDef_1042) (k : OptimalSubvarieties.CoreArithmeticStruct312) (b : OptimalSubvarieties.IsFinrankExistsPred178) {n : ℕ}
    (hn : 5 ≤ n) : ConvexMeasureNs1966 (n + 1) :=
  have go := core_arithmetic_iff_lem_538 h (hn.trans n.le_succ)
  have al := OptimalSubvarieties.C.matrix_linear_eq_lem_13406 G l b.hB1 go b.val_fld_5832 b.val_fld_5970 b.val_fld_656 b.val_fld_4622 b.val_fld_4704 b.val_fld_6416
  have fa := OptimalSubvarieties.MatrixLinearNs1428.complex_analytic_eq_lem_718 OptimalSubvarieties.MatrixLinearNs1428.polynomial_rings_eq_lem_4394 (OptimalSubvarieties.MatrixLinearNs1428.schemes_curves_eq_lem_1782 c m G l k b) go
  have ju := OptimalSubvarieties.matrix_linear_prop_lem_382 G l k b (OptimalSubvarieties.MatrixLinearNs1428.linear_recurrence_eq_zero_of_submodule_matrix_lem_2 c m G l k b).1 go al fa.1
  have idealSubmoduleDef := OptimalSubvarieties.matrix_linear_prop_lem_288 G l b go al
  ⟨go, OptimalSubvarieties.C.matrix_linear_eq_lem_8508 G l b.hB1 go b.val_fld_5832 b.val_fld_4704, al, OptimalSubvarieties.C.matrix_linear_eq_lem_4826 G l b.hB1 (core_arithmetic_iff_lem_538 h hn) b.val_fld_5832 b.val_fld_656 b.val_fld_4704, fa.1, fa.2,
    ju, idealSubmoduleDef, OptimalSubvarieties.matrix_linear_prop_lem_1348 G l b go ju idealSubmoduleDef, OptimalSubvarieties.MatrixLinearNs1842.K.matrix_linear_eq_lem_13184 _⟩

end ArtinGaloisNs298.G
