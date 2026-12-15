import Proofs.CoreArithmetic.YCoreArithmeticEqPart5
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734IdealCoprimeExists
import Proofs.CoreArithmetic.CoreArithmeticNs3984CoreArithmeticEqPart2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.Y
open Matrix K A
open CoreArithmeticNs2402 (polynomial_rings_prop_lem_392 det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_854 IsCoreArithmeticEqPred1214 matrix_linear_le_lem_816 det_eq_lem)
open CoreArithmeticNs3984 hiding polynomial_rings_eq_lem_7404
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem)
theorem core_arithmetic_eq_lem_1978 (ty : IsIdealExistsPred38) (nat : IsIdealEqPred) (artinGaloisDef_1108 : IsIdealExistsPred10) (fb : IsIdealExistsPred2) (artinGaloisDef_260 : MatrixLinearNs1452.IsCoreArithmeticIffPred38) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (red : IsCoreArithmeticExistsPred260) : IsIdealCoprimeExistsPred8 := fun D 𝒞 g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c1, -, E⟩ := core_arithmetic_eq_lem_3946 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red D 𝒞 g IsCoreArithmeticExistsPred526
  obtain ⟨c2, -, norm_sum_eq_lem_28⟩ := core_arithmetic_eq_lem_1316 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red D 𝒞 g IsCoreArithmeticExistsPred526
  refine ⟨c1 + c2 + 1, by omega, ?_⟩
  rintro p _ e rfl l M q a matrix_eq_lem_2602 P P' b x h k x' h' k' Y polynomialRingsDef_192 ⟨F₀, o, w⟩ n ⟨k₁, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, i, c₁, x₁, u₁, -⟩ t a' f' z
  replace E := E p e rfl (by omega)
  replace norm_sum_eq_lem_28 := (norm_sum_eq_lem_28 p e rfl (by omega)).1
  have h3 := E.core_arithmetic_eq_lem_106
  obtain ⟨-, c, m, j, s, matrix_linear_eventually_lem_124⟩ := e.val_fld_2590.core_arithmetic_eq_of_matrix_lem_476 _ a matrix_eq_lem_2602
  have deriv_norm_integral_le_lem_2 : ∀ {x y F}, a.ArtinGaloisNs2186 x y F → c.ArtinGaloisNs2186 (x.comp j.toRingHom) y F := fun o => by
    have := polynomial_rings_prop_lem_528 h3 (Dvd.intro _ rfl) matrix_linear_eventually_lem_124 o
    rwa [Units.val_one, prod_eq_lem_6, prod_eq_lem_6, Matrix.one_mul] at this
  have t' := pull (E.K ⊤) (IsAnalyticLtPred matrix_eq_lem_2602) (E.K ⊤) (IsAnalyticLtPred m) (η := j.toRingHom) linear_recurrence_eq_lem_854 (fun i => by
    rw [IsSumEqPred30, inv_one, Matrix.one_mul, Matrix.mul_one, show (1 : CoreArithmeticNs1920 _ a.R).map ((complex_analytic_eq_lem_4 a).d i) = 0 from Matrix.ext fun k l => by
      rw [map_apply, one_apply]; split_ifs <;> simp, zero_add]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => congrArg₂ (a.d i · • ·) (s j).1.symm (funext fun c => ((s j).2 c).symm)))
    E.matrix_eq_lem_36 (t (.id _)).1 (t _)
  rw [prod_eq_lem_6, prod_eq_lem_6, inv_one, Matrix.one_mul, Matrix.mul_one] at t'
  have T := E.t t'
  have u : ArtinGaloisNs1958 P c _ (e.C (h * k.map e.W.subtype)) := matrix_linear_exists_lem_586 m (by rw [← w]; exact matrix_eq_lem_1000) polynomialRingsDef_192 (deriv_norm_integral_le_lem_2 o)
  obtain ⟨U, r, v⟩ := schemes_curves_exists_lem_166 h3 u (schemes_curves_iff_lem_26.1 T.core_arithmetic_le_lem_36) (coreArithmeticDef_926 e (h' * mvpolyPolyDef_574 e k'))
  have n' : ArtinGaloisNs2082 P U := core_arithmetic_eq_lem_1368 r (by
    rw [show IsNormLePred22 e (Y.map e.ι) = coreArithmeticDef_926 e (mvpolyPolyDef_574 e Y) from rfl, ← map_mul (coreArithmeticDef_926 e), Matrix.mul_assoc, ← map_mul (mvpolyPolyDef_574 e)]
    exact (congrArg (fun z => ArtinGaloisNs1958 P c _ (e.C z)) z).mpr u) v T
  have core_arithmetic_le_lem_4728 := det_eq_lem_344 (matrix_linear_eq_lem_2878 linear_recurrence_eq_lem_486)
  have core_arithmetic_le_lem_2850 : IsUnit h'.det := isUnit_of_mul_isUnit_left (det_mul h' k₁ ▸ det_eq_lem_344 i)
  have e1 := (norm_sum_eq_lem_28 _ _ (E.trans (norm_sum_eq_lem_28 _ _ n).1 n')).2.2.2.2 _ _ _ _ _ _ u₁ v (((isUnit_iff_isUnit_det _).2 (det_eq_lem_344 i)).map (coreArithmeticDef_926 e)) (by
    rw [← CoreArithmeticNs2402.sum_iff_lem_76 (det_eq_lem_344 i)]
    refine (Matrix.map_mul (f := e.K.subtype) (L := (h' * k₁)⁻¹) (M := h' * mvpolyPolyDef_574 e k')) ▸ IsCoreArithmeticEqPred1214 ?_ _
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ core_arithmetic_le_lem_2850]
    exact matrix_linear_le_lem_816 (det_eq_lem linear_recurrence_eq_lem_500 core_arithmetic_le_lem_4728) (IsCoreArithmeticEqPred1214 f' _))
  obtain ⟨y, β, F, e2, h_step_hyp_27776, o'⟩ := schemes_curves_exists_lem_172 v
  have core_arithmetic_exists_lem_182 := q.pow_left 2
  obtain ⟨γ, g1, sp, cg⟩ := schemes_curves_prop_lem_1164 h3 (schemes_curves_eq_lem_772 h3 (artin_galois_eq_of_prime_lem_52 r e2)) MatrixLinearNs2828.core_arithmetic_eq_lem_114 MatrixLinearNs2828.core_arithmetic_eq_lem_114 h_step_hyp_27776 polynomialRingsDef_192 _
    (Nat.pos_of_ne_zero fun z => (combinatorics_graph_prop_lem_2 (p := p)).ne_one (by simpa [z] using core_arithmetic_exists_lem_182)) core_arithmetic_exists_lem_182
  obtain ⟨x'', F', o₂, IsCombinatoricsGraphLePred60⟩ := matrix_linear_exists_lem_104 o (matrix_linear_eq_lem_13726 sp)
  have artinGaloisDef_346 := matrix_linear_eq_lem_11594 g1 o'
  have matrix_linear_eq_lem_9940 := witt_eq_of_prime_lem_20 (deriv_norm_integral_le_lem_2 o₂) artinGaloisDef_346 (MatrixLinearNs814.euclidDef (fun f => IsCombinatoricsGraphLePred60 (j f)) (schemes_curves_iff_lem_26.1 T.core_arithmetic_le_lem_36))
  obtain rfl : x'' = e.ι.comp x' := RingHom.ext fun f => by simpa using RingHom.congr_fun matrix_linear_eq_lem_9940 (j.symm f)
  refine ⟨⟨arithmeticAction γ y, matrix_linear_prop_lem_860 p (submoduleDef_162 γ) * β, _⟩, schemes_curves_eq_lem_24 e1 (schemes_curves_eq_lem_24 e2 (schemes_curves_prop_lem_1308 g1 rfl rfl ?_)), matrix_mem_lem_130 (core_arithmetic_mem_lem_744 h3 (core_arithmetic_mem_lem_1154 g1)) h_step_hyp_27776,
    matrix_eq_lem_450 cg, F', o₂, rfl⟩
  rw [matrix_linear_eq_lem_11686 h3 dvd_rfl (deriv_norm_integral_le_lem_2 o₂) artinGaloisDef_346, Matrix.mul_assoc, Matrix.mul_assoc, ← core_arithmetic_eq_lem_376, matrix_eq_lem_1966 (matrix_linear_mem_lem_924 g1), Matrix.mul_one]
  rfl
end PureShimura.CoreArithmeticNs1734.Y
