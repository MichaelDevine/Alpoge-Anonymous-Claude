import Proofs.CoreArithmetic.CoreArithmeticNs2228FinrankEqPred22
import Proofs.SchemesCurves.TorsionPointsIntegralExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P
open CoreArithmeticNs1650.CoreArithmeticNs2796 CoreArithmeticNs1418

theorem core_arithmetic_eq_lem_2488 (core_arithmetic_eq_lem_5790 : IsPolynomialRingsExistsPred32) : IsFinrankExistsPred174 := by
  rintro K _ A - e g Φ R ⟨F, hj, hρ, -⟩ abs_lt_lem_418 l
  obtain rfl := F.dim_eq
  obtain ⟨ε, hε⟩ := CoreArithmeticNs1650.K.core_arithmetic_eq_lem_7780 e
  obtain ⟨_, _, X, π, b⟩ := schemes_curves_exists_lem_18 (g := SchemesCurvesGaloisNs4.dim (IsIntegralExistsPred A)) (IsNormLePred22 (IsIntegralExistsPred A)) hε rfl
  obtain ⟨W, φ, n, -, -, z, mvpoly_poly_le_of_submodule_lem, -⟩ := matrix_linear_eq_zero_of_mvpoly_poly_lem_66 (n := Fin (8 * SchemesCurvesGaloisNs4.dim (IsIntegralExistsPred A))) b (Fintype.equivOfCardEq (by simp))
  obtain ⟨k, f, d, m, fx⟩ := CoreArithmeticNs2228.field (A := IsNormLePred22 (IsIntegralExistsPred A)) (g := SchemesCurvesGaloisNs4.dim (IsIntegralExistsPred A)) hε rfl
  refine ⟨k, f, d.trans (Nat.mul_le_mul_right _ (matrix_linear_prop_of_surj_lem_4 abs_lt_lem_418 (Le.mul (Le.core_arithmetic_eq_lem_178 (Le.pow Le.abelian_heights_le_lem_14 (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 l))))
    Le.abelian_heights_le_lem_14))), m, fun k' le r hr => ?_⟩
  have x := F.val_fld_6328
  refine CoreArithmeticNs2228.matrix_linear_prop_of_matrix_lem (A := IsNormLePred22 (IsIntegralExistsPred A)) (e := e) (P := F.period) (v := F.exp) (t := F.torsion) core_arithmetic_eq_lem_5790 z (Φ.L.tensorLiouvilleDef_10 r)
    ⟨by have := F.val_fld_1082.1; rw [← hj] at this; exact this, F.val_fld_1082.2.1,
    fun z => (F.kernel z).1, F.map_torsion, fun U s u y => CoreArithmeticNs2522.schemes_curves_prop_lem_700 (A := IsNormLePred22 (IsIntegralExistsPred A)) (v := F.exp) y
      ⟨x.1, x.2, x.3, x.4⟩,
    by simp⟩ (by simp; omega) (fun σ => ⟨(galois_mem_lem_4 (r σ)).1, (galois_mem_lem_4 (r σ)).2⟩) hr (fun σ => mvpoly_poly_le_of_submodule_lem _ (fx _ fun x m => e.injective
      ((hr σ x).trans (σ.2 ⟨_, le m⟩)))) fun σ N m m' q => ?_
  have := (F.prop_fld_370 (galois_mem_lem_4 (r σ)) N m m').1 q
  rw [← hρ] at this
  exact this

end TorsionPoints.P
