import Proofs.LinearRecurrence.CoreArithmeticNs2332ArtinGaloisLe
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearEqPart3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
open Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A
open W (CoreArithmeticNs4008 IsPolynomialRingsNeZeroPred SchemesCurvesNs450 artin_galois_iff_lem_86 coreArithmeticDef_224)
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4 IsDiffAbsExistsPred IsAbsPropPred2)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62)
open Z.PolynomialRingsNs1000 (det_eq_lem_310)
variable {H D : PolynomialRingsNs280} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : IsPolynomialRingsEqPred490 D.n ℝ} {q : ℚ} {l : CoreArithmeticNs1920 D.n ℚ} {γ : matrixLinearDef_768 D.n} {γ' : matrixLinearDef_768 H.n}
theorem core_arithmetic_eq_lem_6152 (cn : IsDiffAbsExistsPred) (k : ArtinGaloisStruct496) (sum_eq_lem_2258 : IsCoprimeMemPred4) : MatrixLinearNs1732 := fun n q => by
  refine ⟨q.den * n.factorial, max 1 q.num.natAbs * n.factorial, by positivity, by positivity, fun D H l φ z deriv_norm_integral_le_lem_2 _ i matrix_linear_eq_lem_6526 s t => ?_⟩
  have h := tensor_liouville_eq_lem_842 s t
  have q0 := Rat.num_pos.2 (linear_recurrence_lt_lem_2 s t)
  have matrixLinearDef_184 : (q.den : ℝ) * q = (max 1 q.num.natAbs : ℕ) := by
    rw [max_eq_right (Int.natAbs_pos.2 q0.ne'), Nat.cast_natAbs, abs_of_pos q0]
    exact_mod_cast q.den_mul_eq_num
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := IsSuppProdMemPred h cn k
  refine ⟨fun f => ⟨up k s i matrix_linear_eq_lem_6526, fun ⟨F, a, b⟩ => (h.artin_galois_prop_lem_1672 k a).imp fun G c => ⟨c.1, fun y m => (b y m).trans (c.2 y m)⟩⟩,
    u ^ (q.den * n.factorial), pow_mem (S := CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 H) u1 _, CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_1202 (pow_mem (S := CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 H) core_arithmetic_eq_lem_20322 _)
      fun y _ => (inv_pow _ _).symm, fun y m => ⟨?_, fun γ g γ' e f => ?_⟩⟩
  · rw [pow_mul (matrixMatrixDef_4 H y), ← h.IsCoreArithmeticEqPred2272.matrixMatrixDef_4 cn rfl matrixLinearDef_184 m, ← pow_mul, Pi.pow_apply, norm_pow, pow_right_comm, ← mul_pow, (wittMvpolyPolyDef_84 y m).2.1]
    rfl
  have a := det_eq_lem_310 (((card_abs_eq_lem_4 D 3).1 γ).1 g).1
  have b := polynomial_rings_exists_lem_56 s g e f m
  have c := (wittMvpolyPolyDef_84 y m).2.2 _ (arithmeticAction γ' y) (Z.PolynomialRingsNs1000.det_eq_lem_268 a.1) (complexAnalyticDef_112 b.1 y ▸ Z.PolynomialRingsNs1000.combinatorics_graph_eq_lem_684 a (h.mem y m))
  have d := matrix_linear_eventually_lem_106 (D := CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 (h.mem _ mvpoly_poly_coeff_le_lem_62)) h.IsCoreArithmeticEqPred2272 cn rfl matrixLinearDef_184 (linear_recurrence_mem_lem_40 _ g)
    (ideal_prime_eq_zero_lem sum_eq_lem_2258 s.hom.1 s.hom.2.1 (fun x => (s.hom.2.2 x).1) g e fun y m => (polynomial_rings_exists_lem_56 s g e f m).2) b.1 deriv_norm_integral_le_lem_2 m
  rw [matrix_eq_lem_1990, matrix_eq_lem_1990, Pi.pow_apply, Pi.pow_apply, ← mul_pow]
  exact (congrArg (· ^ _) c).trans ((mul_pow _ _ _).trans (congrArg (· * _) d))
end PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
