import Proofs.PolynomialRings.EIdealAbsExists
import Proofs.ComplexAnalytic.AbelianHeightsNs16CoreArithmeticNs1810

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280 Filter Topology
open MatrixLinearNs2372.CurveReduction (polynomial_rings_mem_of_mvpoly_poly_lem_112 mvpolyPolyDef_588 CoreArithmeticNs98 val mvpolyPolyDef_146 CoreArithmeticNs1650 MatrixLinearNs1270 ArtinGaloisNs80 CoreArithmeticNs82 IsSaturated)
open MatrixLinearNs2372.ComplexAnalyticNs108 (PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 mvpolyPolyDef_574 mvpolyPolyMvpolyDef_4 IsMvpolyPolyAnalyticExistsPred4 IsTendstoExistsPred4 CoreArithmeticNs28 ArtinGaloisClosureNs tensor_liouville_le_lem_2 mvpoly_poly_coeff_ne_zero_lem mvpoly_poly_le_lem_312)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {m₀ l Y : ℕ} {ζ : ℂ} {c₀ : Fin (C.r 3)} {g : CoreArithmeticNs1034} (hx : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (R : CoreArithmeticInjNs2 D g) {j : Bool}
  {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ g.X)
include hx core_arithmetic_eq_lem_15176

theorem complex_analytic_eq_lem_304 {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (hf : f ∈ D.IsNormAbsExistsPred8) : AnalyticAt ℂ (fun v => f (R.pt j v)) v :=
  let ⟨_, a, e⟩ := ((hx D).2.1 f hf.1).2.1
  ((a _ ⟨_, (R.mem j v core_arithmetic_eq_lem_15176).1, rfl⟩).comp_of_eq (R.matrix_linear_eq_lem_6810 j v core_arithmetic_eq_lem_15176) rfl).congr
    ((g.op.eventually_mem core_arithmetic_eq_lem_15176).mono fun w b => (e _ (R.mem j w b).1).symm)
theorem polynomial_rings_eq_lem_4038 (Λ : CoreArithmeticNs428 C ζ m₀ l Y) (h0 : C.θ 3 (R.pt j v) c₀ ≠ 0) (a : Λ.A) : AnalyticAt ℂ (fun v => Λ.U c₀ (R.pt j v) a) v :=
  (complex_analytic_eq_lem_304 hx R core_arithmetic_eq_lem_15176 (Λ.artin_galois_prop_lem_1672 a)).fun_div ((complex_analytic_eq_lem_304 hx R core_arithmetic_eq_lem_15176 ((IsIdealAbsExistsPred C).artin_galois_prop_lem_1672 c₀)).fun_pow _) (pow_ne_zero _ h0)

end PureShimura.H.E
