import Proofs.SchemesCurves.CoreArithmeticNs3984NormLePred22
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs3984IdealEq218
import Proofs.CoreArithmetic.CoreArithmeticNs3984CoreArithmeticEqPart3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
open Matrix CoreArithmeticNs2402 K A
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p d M M' M'' : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {P Q : ArtinGaloisNs1088 e} {α : CoreArithmeticNs1920 D.n ℚ} {η : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)}
  {a : ComplexAnalyticNs64 e.w C e.s M} {b : ComplexAnalyticNs64 e.w C e.s M'} {c c' : ComplexAnalyticNs64 e.w C e.s 3} {h h' : CoreArithmeticNs1920 e.s.N ℂ} {φ : b.R →+* a.R} {Γ : CoreArithmeticNs1920 e.s.N a.R}
theorem core_arithmetic_eq_lem_3946 (ty : IsIdealExistsPred38) (nat : IsIdealEqPred) (artinGaloisDef_1108 : IsIdealExistsPred10) (fb : IsIdealExistsPred2) (artinGaloisDef_260 : MatrixLinearNs1452.IsCoreArithmeticIffPred38) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (red : IsCoreArithmeticExistsPred260) : CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 12)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e _ => SchemesCurvesNs264 e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := ideal_eq_lem_218 ty nat artinGaloisDef_1108 _ _ g.H g.hH.1
  obtain ⟨c2, -, h2⟩ := fb _ _ g.H g.hH.1
  obtain ⟨matrix_linear_eq_lem_12938, h3⟩ := core_arithmetic_eq_lem_7884 artinGaloisDef_260 g.hH.1
  obtain ⟨combinatoricsGraphDef_634, -, h4⟩ := red D C g s
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634, by omega, ?_⟩
  rintro p _ e rfl l
  obtain ⟨-, r1, r2⟩ := h4 p e rfl (by omega)
  have w := coeff_nat_deg_sum_iff_lem.2 p e.toLoc
  exact ⟨fun Λ => h1 Λ p _ combinatorics_graph_prop_lem_2 (by omega) (core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658), fun M a m x => (h2 ⊤ p _ combinatorics_graph_prop_lem_2 (by omega) (core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658) _ _ _ (IsAnalyticLtPred m) _ _ x
    w.2.1 w.2.2.2.1).imp_right fun k G u => ⟨(k G u).1, (k G u).2.2⟩, ⟨matrix_linear_eq_lem_12938, h3, core_arithmetic_eq_of_prime_lem_60 combinatorics_graph_prop_lem_2 (by omega) w.2.1⟩, coeff_nat_deg_sum_iff_lem,
    fun P c x h u η m => ⟨(r2 P c x h u).1 η m, (r2 P c x h u).2.2.2.2 η m⟩, fun P Q r => ((r1 P Q).2 r).2.2⟩
variable (E : SchemesCurvesNs264 e)
include E
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
