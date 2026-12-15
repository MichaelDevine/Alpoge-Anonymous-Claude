module
public import Proofs.MatrixLinear.CorollariesMatrixLinear880

@[expose] public section

namespace Corollaries

open Real WeierstrassCurve

section Abstract

variable {G : Type*} [AddCommGroup G] (H : G → ℝ)

private lemma abelian_heights_eq_lem_1418
    (hH : ∀ x y, H (x + y) + H (x - y) = 2 * H x + 2 * H y) (x y z : G) :
    H (x + y + z) + H x + H y + H z = H (x + y) + H (y + z) + H (x + z) := by
  have hA := hH (x + y) z
  have hC := hH x (y - z)
  have hD := hH (x + z) y
  have hE := hH y z
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x + z - y by abel] at hC
  rw [show x + z + y = x + y + z by abel] at hD
  linarith

private lemma abelian_heights_eq_lem_2230
    (hH : ∀ x y, H (x + y) + H (x - y) = 2 * H x + 2 * H y) :
    ∃ F : G →+ G →+ ℝ, (∀ x y, F x y = (H (x + y) - H x - H y) / 2) ∧ ∀ x, F x x = H x := by
  have h3 := abelian_heights_eq_lem_1418 H hH
  let F : G →+ G →+ ℝ := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => (H (x + y) - H x - H y) / 2) (fun a b => by
      have := h3 x a b
      rw [← add_assoc]
      linarith))
    (fun a b => by
      ext y
      have := h3 a b y
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      linarith)
  refine ⟨F, fun x y => rfl, fun x => ?_⟩
  have h0 := hH 0 0
  have hx := hH x x
  rw [add_zero, sub_zero] at h0
  rw [sub_self] at hx
  change (H (x + x) - H x - H x) / 2 = H x
  linarith

private lemma sum_eq_lem_2098 (F : G →+ G →+ ℝ) {k : ℕ} (P : Fin k → G) (v : Fin k → ℤ) :
    F (∑ i, v i • P i) (∑ i, v i • P i) = ∑ i, ∑ j, F (P i) (P j) * v i * v j := by
  simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_smul,
    Pi.smul_apply, zsmul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Abstract

private lemma abelian_heights_le_lem_522 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ normDef (W.map (Int.castRingHom ℂ)) := by
  unfold normDef
  rw [map_c₄, map_c₆, eq_intCast, eq_intCast, Complex.norm_intCast, Complex.norm_intCast]
  by_cases h4 : W.c₄ = 0
  · have core_arithmetic_eq_lem_23628 : W.c₆ ≠ 0 := by
      intro core_arithmetic_eq_lem_23628
      apply hΔ
      have := W.c_relation
      rw [h4, core_arithmetic_eq_lem_23628] at this
      linarith
    have : (1 : ℝ) ≤ |(W.c₆ : ℝ)| := by exact_mod_cast Int.one_le_abs core_arithmetic_eq_lem_23628
    exact le_max_of_le_right (one_le_pow₀ this)
  · have : (1 : ℝ) ≤ |(W.c₄ : ℝ)| := by exact_mod_cast Int.one_le_abs h4
    exact le_max_of_le_left (one_le_pow₀ this)

private lemma log_ne_zero_lem_30 (A B : ℤ) : 0 < logAbsDef A B :=
  Real.log_pos (lt_max_of_lt_right (by norm_num))

private lemma sum_not_of_lin_indep_lem {G : Type*} [AddCommGroup G] {k : ℕ} {P : Fin k → G}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  rintro ⟨n, hn, hS⟩
  apply core_arithmetic_eq_lem_15176
  have h1 : ∑ i, ((n : ℤ) * v i) • P i = 0 := by
    simp only [mul_smul, ← Finset.smul_sum, natCast_zsmul, hS]
  funext i
  have := Fintype.linearIndependent_iff.1 hP _ h1 i
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (by exact_mod_cast h) hn.ne'
  · exact h

theorem abelian_heights_eq_lem_3212 : IsMatrixLinearEqPred286 := by
  intro d s hSM h_step_hyp_23014 h_step_hyp_40504 h_step_hyp_53980 k W hΔ artin_galois_exists_of_submodule_matrix_lem P hP
  obtain ⟨hd, hL⟩ := h_step_hyp_40504
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < d := one_div_pos.1 hd
  obtain ⟨A, B, e, hdisc, h_step_hyp_26672, hsize, h_eq_hyp_7622⟩ := hSM W hΔ artin_galois_exists_of_submodule_matrix_lem
  have hH : ∀ x y, logHeightDef_4 (e (x + y)) + logHeightDef_4 (e (x - y)) =
      2 * logHeightDef_4 (e x) + 2 * logHeightDef_4 (e y) := by
    intro x y
    rw [map_add, map_sub]
    exact h_step_hyp_23014 A B hdisc _ _
  obtain ⟨F, hF, hdiag⟩ := abelian_heights_eq_lem_2230 (fun x => logHeightDef_4 (e x)) hH
  let MatrixLinearNs540 : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => F (P i) (P j)
  have hreg : core_arithmetic_eq_lem_88 (W.baseChange ℚ) P = MatrixLinearNs540.det := by
    unfold core_arithmetic_eq_lem_88
    congr 1
    ext i j
    simp only [Matrix.of_apply, MatrixLinearNs540, hF, h_eq_hyp_7622]
  have hsymm : MatrixLinearNs540.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [Matrix.of_apply, MatrixLinearNs540, hF, add_comm (P j) (P i)]
    ring
  set μ := 1 / (d : ℝ) * logAbsDef A B with h_step_hyp_50600
  have hμ : 0 < μ := mul_pos hd (log_ne_zero_lem_30 A B)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ ∑ i, ∑ j, MatrixLinearNs540 i j * v i * v j := by
    intro v core_arithmetic_eq_lem_15176
    have hnt : ¬ IsOfFinAddOrder (e (∑ i, v i • P i)) := by
      rw [← addOrderOf_pos_iff, AddEquiv.addOrderOf_eq, addOrderOf_pos_iff]
      exact sum_not_of_lin_indep_lem hP core_arithmetic_eq_lem_15176
    have h1 := hL A B hdisc h_step_hyp_26672 _ hnt
    rw [← hdiag, sum_eq_lem_2098] at h1
    exact h1
  obtain ⟨U, hU⟩ := h_step_hyp_53980 k MatrixLinearNs540 μ hsymm hμ polynomial_rings_le_of_mvpoly_poly_lem_152
  have artin_galois_le_lem_3434 : ∀ l, (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
    intro l hl
    have h := congrFun (congrFun (Units.mul_inv U) l) l
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simp only [funext_iff, Pi.zero_apply] at hl
    simp [hl] at h
  have mvpoly_poly_tot_deg_le_lem_206 : μ ^ k ≤ ∏ l, ∑ i, ∑ j, MatrixLinearNs540 i j * (U : Matrix (Fin k) (Fin k) ℤ) l i *
      (U : Matrix (Fin k) (Fin k) ℤ) l j := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin k => μ)
      (fun _ _ => hμ.le) (fun l _ => polynomial_rings_le_of_mvpoly_poly_lem_152 _ (artin_galois_le_lem_3434 l))
    simpa using this
  set m := k * (k - 1) / 2
  have diff_det_eq_of_matrix_lem_6 : μ ^ k ≤ (4 / 3) ^ m * MatrixLinearNs540.det := mvpoly_poly_tot_deg_le_lem_206.trans hU
  have h_matrix_det_eq_zero_hyp : 0 ≤ MatrixLinearNs540.det := by
    have h1 : 0 < (4 / 3 : ℝ) ^ m * MatrixLinearNs540.det := (pow_pos hμ k).trans_le diff_det_eq_of_matrix_lem_6
    exact (pos_of_mul_pos_right h1 (by positivity)).le
  have diff_on_diff_exists_lem_8 : 0 ≤ log (normDef (W.map (Int.castRingHom ℂ))) :=
    Real.log_nonneg (abelian_heights_le_lem_522 W hΔ)
  have hsμ : log (normDef (W.map (Int.castRingHom ℂ))) ≤ (d : ℝ) * s * μ := by
    rw [h_step_hyp_50600, ← mul_assoc, mul_assoc (d : ℝ), mul_comm (s : ℝ), ← mul_assoc,
      mul_one_div_cancel core_arithmetic_exists_lem_828.ne', one_mul]
    exact hsize
  have deriv_coeff_nat_deg_le_lem_6 : log (normDef (W.map (Int.castRingHom ℂ))) ^ k ≤ ((d : ℝ) * s) ^ k * μ ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ diff_on_diff_exists_lem_8 hsμ k
  have h_eq_hyp_9418 : (4 / 3 : ℝ) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  rw [hreg]
  unfold matrixLinearDef_502
  push_cast
  calc log (normDef (W.map (Int.castRingHom ℂ))) ^ k ≤ ((d : ℝ) * s) ^ k * μ ^ k := deriv_coeff_nat_deg_le_lem_6
    _ ≤ ((d : ℝ) * s) ^ k * ((4 / 3) ^ m * MatrixLinearNs540.det) :=
        mul_le_mul_of_nonneg_left diff_det_eq_of_matrix_lem_6 (by positivity)
    _ ≤ ((d : ℝ) * s) ^ k * (2 ^ m * MatrixLinearNs540.det) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_eq_hyp_9418 h_matrix_det_eq_zero_hyp) (by positivity)
    _ = 2 ^ m * ((d : ℝ) * s) ^ k * MatrixLinearNs540.det := by ring

end Corollaries
