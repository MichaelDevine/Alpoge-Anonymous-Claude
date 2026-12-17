import Proofs.MvPolynomial.MvpolyMatrixComplex74
import Proofs.Matrix.MatrixLinearMapRingHom4
import Proofs.Calculus.ComplexDerivDist2

set_option autoImplicit false
noncomputable section
namespace AuxNs893.C.AuxNs1463
open aux_sym_9078 Matrix Complex aux_sym_9078.aux_sym_5475.MatrixComplexNs aux_sym_3620.P.M
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_7103)
open aux_sym_3620.P (aux_sym_2711 AuxNs790 aux_sym_10448 aux_sym_3994)
variable {g : ℕ}

def aux_sym_5243 (u : aux_sym_2711 g) : complexDef_360 g × aux_sym_2711 g →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun p => aux_sym_274 u p.1 + u ⬝ᵥ p.2
    map_add' := fun e e' => by simp only [Prod.fst_add, Prod.snd_add, map_add, dotProduct_add]; ring
    map_smul' := fun c e => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring }
theorem aux_eq_lem_11848 (u : aux_sym_2711 g) (p : complexDef_360 g × aux_sym_2711 g) : aux_sym_5243 u p = aux_sym_274 u p.1 + u ⬝ᵥ p.2 := rfl
theorem norm_le_lem_21 (u : aux_sym_2711 g) : ‖aux_sym_5243 u‖ ≤ ‖aux_sym_274 u‖ + g * ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [aux_eq_lem_11848, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (((aux_sym_274 u).le_opNorm _).trans (by gcongr; exact norm_fst_le p))
    ((norm_le_lem_264 _ _).trans ?_))
  rw [mul_assoc]; gcongr; exact norm_snd_le p

theorem aux_sym_5636 : AuxNs1463 := by
  intro g Λ a b F p hΛ hF hp
  have aux_sym_987 : AuxNs790 fun u : aux_sym_2711 g => ((Real.exp (g * ‖u‖) : ℝ) : ℂ) :=
    of_complex_norm_lem_27 (A := 1) (B := g) zero_le_one (by positivity) fun u => by
      rw [one_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; gcongr; exact norm_le_lem_170 u
  obtain ⟨r, hr, s⟩ := aux_sym_6532 a b hΛ (aux_lem_23421 (aux_lem_23421 hF (exp_of_complex_norm_lem p.2 fun _ => le_rfl)) aux_sym_987) hp
  have m0 := lt_min hr one_pos
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_sym_9078.aux_sym_5475.aux_lem_7513 _ _ (fun n => F (aux_sym_3836 (aux_sym_10153 Λ a n)) * ex (aux_sym_3836 (aux_sym_10153 Λ a n) ⬝ᵥ aux_sym_3836 b))
    (fun n => aux_sym_5243 (aux_sym_3836 (aux_sym_10153 Λ a n))) p (min r 1) m0 (Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => by
      generalize aux_sym_3836 (aux_sym_10153 Λ a n) = u
      have k : min r 1 * ‖aux_sym_5243 u‖ ≤ r * ‖aux_sym_274 u‖ + g * ‖u‖ :=
        calc _ ≤ min r 1 * (‖aux_sym_274 u‖ + g * ‖u‖) := by gcongr; exact norm_le_lem_21 u
          _ ≤ _ := by
            rw [mul_add]
            exact add_le_add (by gcongr; exact min_le_left _ _) (mul_le_of_le_one_left (by positivity) (min_le_right _ _))
      simp only [Pi.mul_apply, norm_mul, norm_exp, norm_real, Real.norm_eq_abs, Real.abs_exp, aux_eq_lem_11848, add_re]
      calc _ ≤ ‖F u‖ * ‖ex (u ⬝ᵥ aux_sym_3836 b)‖ * Real.exp ((aux_sym_274 u p.1).re + (u ⬝ᵥ p.2).re + (r * ‖aux_sym_274 u‖ + g * ‖u‖)) := by gcongr
        _ = _ := by simp only [Real.exp_add]; ring) s)
  have e : (fun p : complexDef_360 g × aux_sym_2711 g => aux_sym_10448 Λ a b (fun u => F u * aux_sym_3994 p.2 u) p.1) =
      fun y => ∑' n, F (aux_sym_3836 (aux_sym_10153 Λ a n)) * ex (aux_sym_3836 (aux_sym_10153 Λ a n) ⬝ᵥ aux_sym_3836 b) * exp (aux_sym_5243 (aux_sym_3836 (aux_sym_10153 Λ a n)) y) := funext fun y => by
    rw [exp_sum_of_complex_lem_2]; exact tsum_congr fun n => by simp only [aux_sym_3994, aux_eq_lem_11848, exp_add]; ring
  rw [e]
  refine ⟨aux_sym_5336, fun ξ => ?_⟩
  rw [← (aux_sym_5555 ξ).tsum_eq, exp_sum_of_complex_lem_2]
  exact tsum_congr fun n => by simp only [aux_sym_3994, aux_eq_lem_11848, exp_add, aux_eq_lem_14665 _ ξ.1]; ring

end AuxNs893.C.AuxNs1463
