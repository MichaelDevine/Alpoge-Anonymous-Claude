import Proofs.CoreArithmetic.TCoreArithmeticEqPart4
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1968CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs3984CoreArithmeticEqPart2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.T
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 CoreArithmeticNs3984 K A MvPowerSeries
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64)
open PolynomialRingsNs1684 (ConvexMeasureSitesNs PolynomialRingsNs232 matrixMatrixDef_106)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p d M M' B : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {P Q Q' : ArtinGaloisNs1088 e} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {F F' : ArtinGaloisNs1316 e}
  {a a' k k' : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {α : CoreArithmeticNs1920 D.n ℚ} {c c' : ComplexAnalyticNs64 e.w C e.s 3} {x x' : c.R →+* e.w.V} {g h h' κ : CoreArithmeticNs1920 e.s.N ℂ}
  {j Y : CoreArithmeticNs1920 e.s.N e.w.V} {Z : IsPolynomialRingsEqPred490 e.s.N e.w.V} {z : IsPolynomialRingsEqPred490 e.s.N ℂ}
section
variable (h3 : 3 < p)
include h3
end
namespace WittSubspaceNs580
variable (E : WittSubspaceNs580 e)
include E
end WittSubspaceNs580
variable (ty : IsIdealExistsPred38) (nat : IsIdealEqPred) (artinGaloisDef_1108 : IsIdealExistsPred10) (fb : IsIdealExistsPred2) (artinGaloisDef_260 : MatrixLinearNs1452.IsCoreArithmeticIffPred38) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (red : CoreArithmeticNs1734.IsCoreArithmeticExistsPred260) (lx : IsPolynomialRingsExistsPred156)
include ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red lx
theorem core_arithmetic_eq_lem_19124 : CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 14)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun e _ => WittSubspaceNs580 e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := core_arithmetic_eq_lem_3946 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red D C g s
  obtain ⟨c2, -, h2⟩ := core_arithmetic_eq_lem_1316 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red D C g s
  exact ⟨c1 + c2, by omega, fun p _ e q l => ⟨h1 p e q (by omega), lx, fun n =>
    ((h2 p e q (by omega)).1 _ _ n).imp_right fun a => a.2.2.2⟩⟩
theorem core_arithmetic_eq_lem_3138 (artin_galois_eq_lem_4584 : IsMvpolyPolyFinrankExistsPred30) : IsCoreArithmeticExistsPred178 := fun D C g s => (core_arithmetic_eq_lem_19124 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red lx D C g s).core_arithmetic_eq_lem_240 fun _ h => ⟨h.1,
  fun p _ e q l _ _ _ _ _ _ _ _ L u _ _ co _ _ => (h.2 p e q l).sumDef_340 artin_galois_eq_lem_4584 L u co⟩
theorem core_arithmetic_eq_lem_17744 : IsCoreArithmeticIffPred40 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := core_arithmetic_eq_lem_19124 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red lx D C g s
  obtain ⟨c2, -, h2⟩ := red D C g s
  refine ⟨c1 + c2, by omega, fun p _ e q l => ?_⟩
  have E := h1 p e q (by omega)
  refine ⟨fun P o => ?_, fun M k P y F L r => ⟨fun _ _ => core_arithmetic_iff_lem_1044 E.core_arithmetic_eq_lem_106 L r, fun Q s _ => core_arithmetic_exists_lem_284 E.core_arithmetic_eq_lem_106 L r s,
    fun _ _ _ _ _ => core_arithmetic_exists_lem_928 E.core_arithmetic_eq_lem_106 L.2.1 r⟩, fun P h mvpoly_poly_le_of_submodule_lem => ?_⟩
  · obtain ⟨P', -, u, -, m, -⟩ := ((h2 p e q (by omega)).1 P o).1
    exact ⟨P'.a, P'.y, P'.E, fun M => ⟨m, 1, core_arithmetic_mem_lem_1244, by rwa [one_mul]⟩⟩
  obtain ⟨i, c, x, j, a, f, u⟩ := id mvpoly_poly_le_of_submodule_lem
  have a : IsArtinGaloisNeZeroPred6 e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  refine ⟨fun M k y F ⟨_, _, _, w⟩ => (core_arithmetic_iff_lem_42 lx (matrix_linear_iff_lem_538 u w) (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i))
    (polynomial_rings_prop_lem_392 a _).1).2 (IsCoreArithmeticEqPred1214 f _), fun z s => ?_⟩
  obtain ⟨Z, rfl, t⟩ := poly_supp_coeff_exists_lem s
  rw [pow_one]
  have t := artin_galois_eq_lem_8278 t p
  obtain ⟨x', Y, -, y, -, f'⟩ := absDef (E.K ⊤) (IsAnalyticLtPred u.1) E.coreArithmeticDef_584 x (linear_recurrence_eq_lem_954 (core_arithmetic_eq_lem_8690 E.tac_step_4 (schemes_curves_eq_zero_lem_18 t) fun _ _ => trivial) a) (matrix_det_dvd_lem f)
  exact ⟨(E.mk' t i a f u y f').1, fun Q s => ⟨E.mvpoly_poly_le_of_submodule_lem t mvpoly_poly_le_of_submodule_lem s, fun _ => E.matrix_linear_eq_of_mvpoly_poly_lem_8 t mvpoly_poly_le_of_submodule_lem s⟩⟩
end PureShimura.CoreArithmeticNs1968.T
