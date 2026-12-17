import Proofs.MvPolynomial.MvpolyMatrixComplex74
import Proofs.Matrix.MatrixLinearMapRingHom4

set_option autoImplicit false
noncomputable section
namespace AuxNs893.C.aux_sym_1148
open aux_sym_9078 Matrix Complex aux_sym_9078.aux_sym_5475.MatrixComplexNs aux_sym_3620 aux_sym_3620.P aux_sym_3620.P.M
open aux_sym_9078.aux_sym_5475 (complexDef_360 sym aux_sym_7103)

theorem nz (aux_sym_4847 : auxDef_12116) : aux_sym_1148 := by
  intro g M hM v aux_sym_6589 z α hα hz h
  have hΛ : aux_sym_8248 2 (g + 8) ≤ M / 2 := by
    have : 2 * aux_sym_8248 2 (g + 8) ≤ M := (Nat.mul_le_pow (a := 2) (by norm_num) _).trans hM.1
    omega
  have h2 : (2 : ℝ) ≤ (M / 2 : ℕ) := by exact_mod_cast le_trans (by omega) ((aux_le_lem_8309 2 (g + 8)).trans hΛ)
  obtain ⟨b, rfl⟩ : ∃ b : Fin g → ℝ, z = sym v *ᵥ aux_sym_3836 α + aux_sym_3836 b :=
    ⟨fun j => (z j).re - ((sym v).map re *ᵥ α) j, funext fun j => Complex.ext (by simp [mulVec, dotProduct])
      (by simpa [mulVec, dotProduct] using congrFun hz j)⟩
  have k := (aux_sym_4847 g (M / 2) α b [] hΛ hα (by simp) v aux_sym_6589).2.1
  have t : ∀ F, aux_sym_4578 M 0 0 F v = aux_sym_10448 (M / 2) 0 0 F v := fun F => by
    unfold aux_sym_4578; congr <;> funext j <;> simp
  have e : aux_sym_10448 (M / 2) α b (fun _ => 1) v = ex (aux_sym_3836 α ⬝ᵥ sym v *ᵥ aux_sym_3836 α / 2 + aux_sym_3836 α ⬝ᵥ aux_sym_3836 b) *
      aux_sym_4578 M 0 0 (aux_sym_3994 ((2 * Real.pi * I) • (sym v *ᵥ aux_sym_3836 α + aux_sym_3836 b))) v := by
    rw [t, exp_sum_of_complex_lem_2, exp_sum_of_complex_lem_2, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have c0 : aux_sym_3836 (0 : Fin g → ℝ) = 0 := funext fun _ => ofReal_zero
    rw [show aux_sym_3836 (aux_sym_10153 (M / 2) α n) = aux_sym_3836 α + aux_sym_3836 (aux_sym_10153 (M / 2) 0 n) from funext fun j => by simp [aux_sym_3836, aux_sym_10153], c0]
    generalize aux_sym_3836 (aux_sym_10153 (M / 2) 0 n) = w
    simp only [aux_sym_3994, ex, aux_eq_lem_14665, one_mul, ← exp_add, dotProduct_zero, dotProduct_smul, smul_eq_mul, add_dotProduct,
      dotProduct_add, mulVec_add, eq_of_complex_lem_152 (aux_lem_21210 v) (aux_sym_3836 α) w]
    congr 1; ring
  simp only [List.map_nil, List.prod_nil, if_true, e, h, mul_zero, zero_div, zero_sub, norm_neg, norm_one] at k
  rw [le_div_iff₀ (by linarith)] at k
  linarith

end AuxNs893.C.aux_sym_1148
