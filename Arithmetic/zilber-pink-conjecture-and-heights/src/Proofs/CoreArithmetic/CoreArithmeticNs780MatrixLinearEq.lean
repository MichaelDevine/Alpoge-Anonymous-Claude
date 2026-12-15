import Proofs.ComplexAnalytic.CMatrixAbsExists
import Proofs.MatrixLinear.MNormLePred22
import Proofs.CoreArithmetic.MatrixLinearNs1428Cont8

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.C.CoreArithmeticNs780
open MatrixLinearNs2372 Matrix Complex MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs630 CoreArithmeticNs1418.P.M
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym ArtinGaloisNs2080)
open CoreArithmeticNs1418.P (MatrixLinearNs774 ConvexMeasureDynNs matrix_linear_le_lem_2338 complexAnalyticDef_58)
variable {g : ℕ}

def matrix_linear_eq_lem_6526 (u : MatrixLinearNs774 g) : complexAnalyticDef_90 g × MatrixLinearNs774 g →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun p => core_arithmetic_eq_lem_218 u p.1 + u ⬝ᵥ p.2
    map_add' := fun e e' => by simp only [Prod.fst_add, Prod.snd_add, map_add, dotProduct_add]; ring
    map_smul' := fun c e => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
theorem norm_le_lem_876 (u : MatrixLinearNs774 g) (p : complexAnalyticDef_90 g × MatrixLinearNs774 g) : matrix_linear_eq_lem_6526 u p = core_arithmetic_eq_lem_218 u p.1 + u ⬝ᵥ p.2 := rfl
theorem cont_norm_le_lem_2 (u : MatrixLinearNs774 g) : ‖matrix_linear_eq_lem_6526 u‖ ≤ ‖core_arithmetic_eq_lem_218 u‖ + g * ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [norm_le_lem_876, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (((core_arithmetic_eq_lem_218 u).le_opNorm _).trans (by gcongr; exact norm_fst_le p))
    ((norm_sum_le_lem_132 _ _).trans ?_))
  rw [mul_assoc]; gcongr; exact norm_snd_le p

theorem exp_norm_eq_lem_26 : CoreArithmeticNs780 := by
  intro g Λ a b F p hΛ hF hp
  have tendstoDef_4 : ConvexMeasureDynNs fun u : MatrixLinearNs774 g => ((Real.exp (g * ‖u‖) : ℝ) : ℂ) :=
    exp_norm_exists_lem_8 (A := 1) (B := g) zero_le_one (by positivity) fun u => by
      rw [one_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; gcongr; exact exp_norm_le_lem_76 u
  obtain ⟨r, hr, s⟩ := exp_norm_exists_lem_6 a b hΛ (combinatorics_graph_eq_lem_4396 (combinatorics_graph_eq_lem_4396 hF (matrix_linear_eq_of_norm_lem_4 p.2 fun _ => le_rfl)) tendstoDef_4) hp
  have m0 := lt_min hr one_pos
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := MatrixLinearNs2372.MatrixLinearNs1428.core_arithmetic_eq_lem_5818 _ _ (fun n => F (IsNormLePred22 (sumDef_606 Λ a n)) * ex (IsNormLePred22 (sumDef_606 Λ a n) ⬝ᵥ IsNormLePred22 b))
    (fun n => matrix_linear_eq_lem_6526 (IsNormLePred22 (sumDef_606 Λ a n))) p (min r 1) m0 (Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => by
      generalize IsNormLePred22 (sumDef_606 Λ a n) = u
      have k : min r 1 * ‖matrix_linear_eq_lem_6526 u‖ ≤ r * ‖core_arithmetic_eq_lem_218 u‖ + g * ‖u‖ :=
        calc _ ≤ min r 1 * (‖core_arithmetic_eq_lem_218 u‖ + g * ‖u‖) := by gcongr; exact cont_norm_le_lem_2 u
          _ ≤ _ := by
            rw [mul_add]
            exact add_le_add (by gcongr; exact min_le_left _ _) (mul_le_of_le_one_left (by positivity) (min_le_right _ _))
      simp only [Pi.mul_apply, norm_mul, norm_exp, norm_real, Real.norm_eq_abs, Real.abs_exp, norm_le_lem_876, add_re]
      calc _ ≤ ‖F u‖ * ‖ex (u ⬝ᵥ IsNormLePred22 b)‖ * Real.exp ((core_arithmetic_eq_lem_218 u p.1).re + (u ⬝ᵥ p.2).re + (r * ‖core_arithmetic_eq_lem_218 u‖ + g * ‖u‖)) := by gcongr
        _ = _ := by simp only [Real.exp_add]; ring) s)
  have e : (fun p : complexAnalyticDef_90 g × MatrixLinearNs774 g => matrix_linear_le_lem_2338 Λ a b (fun u => F u * complexAnalyticDef_58 p.2 u) p.1) =
      fun y => ∑' n, F (IsNormLePred22 (sumDef_606 Λ a n)) * ex (IsNormLePred22 (sumDef_606 Λ a n) ⬝ᵥ IsNormLePred22 b) * exp (matrix_linear_eq_lem_6526 (IsNormLePred22 (sumDef_606 Λ a n)) y) := funext fun y => by
    rw [sum_eq_lem_1492]; exact tsum_congr fun n => by simp only [complexAnalyticDef_58, norm_le_lem_876, exp_add]; ring
  rw [e]
  refine ⟨linear_recurrence_eq_lem_486, fun ξ => ?_⟩
  rw [← (linear_recurrence_eq_lem_500 ξ).tsum_eq, sum_eq_lem_1492]
  exact tsum_congr fun n => by simp only [complexAnalyticDef_58, norm_le_lem_876, exp_add, norm_le_lem_1066 _ ξ.1]; ring

end ArtinGaloisNs298.C.CoreArithmeticNs780
