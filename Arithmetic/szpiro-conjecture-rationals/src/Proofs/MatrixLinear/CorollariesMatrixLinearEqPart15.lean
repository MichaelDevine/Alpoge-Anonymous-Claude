module
public import Proofs.MatrixLinear.CorollariesMatrixLinear880

@[expose] public section

namespace Corollaries

open AbcStatement Real

section h_step_hyp_58564

variable {A : Type*} [AddCommGroup A] {q : A → ℝ}

private lemma matrix_linear_eq_zero_lem_466 (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) :
    q 0 = 0 := by
  have h := hq 0 0
  simp only [add_zero, sub_zero] at h
  linarith

private lemma matrix_linear_eq_lem_9594 (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x : A) : q (x + x) = 4 * q x := by
  have h := hq x x
  rw [sub_self, matrix_linear_eq_zero_lem_466 hq] at h
  linarith

private lemma matrix_linear_eq_lem_13510 (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x y z : A) :
    q (x + y + z) = q (x + y) + q (x + z) + q (y + z) - q x - q y - q z := by
  have h₁ := hq (x + z) y
  have h₂ := hq (y + z) x
  have h₃ := hq z (x - y)
  have h₄ := hq x y
  rw [show x + z + y = x + y + z by abel] at h₁
  rw [show y + z + x = x + y + z by abel] at h₂
  rw [show z + (x - y) = x + z - y by abel, show z - (x - y) = y + z - x by abel] at h₃
  linarith

private noncomputable def IsMatrixLinearEqPred1078 (q : A → ℝ) (x y : A) : ℝ :=
  (q (x + y) - q x - q y) / 2

private lemma matrix_linear_eq_lem_6260
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (x y z : A) :
    IsMatrixLinearEqPred1078 q (x + y) z = IsMatrixLinearEqPred1078 q x z + IsMatrixLinearEqPred1078 q y z := by
  unfold IsMatrixLinearEqPred1078
  linarith [matrix_linear_eq_lem_13510 hq x y z]

private lemma matrix_linear_eq_lem_7856 (x y : A) :
    IsMatrixLinearEqPred1078 q x y = IsMatrixLinearEqPred1078 q y x := by
  unfold IsMatrixLinearEqPred1078
  rw [add_comm x y]
  ring

private noncomputable def matrixLinearDef_648
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (z : A) : A →+ ℝ :=
  AddMonoidHom.mk' (fun x => IsMatrixLinearEqPred1078 q x z)
    (fun x y => matrix_linear_eq_lem_6260 hq x y z)

private lemma sum_eq_lem_2424 {k : ℕ}
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (v : Fin k → ℤ) (P : Fin k → A)
    (z : A) :
    IsMatrixLinearEqPred1078 q (∑ i, v i • P i) z =
      ∑ i, (v i : ℝ) * IsMatrixLinearEqPred1078 q (P i) z := by
  have h := map_sum (matrixLinearDef_648 hq z) (fun i => v i • P i) Finset.univ
  simp only [map_zsmul, zsmul_eq_mul] at h
  exact h

private lemma matrix_sum_eq_lem_60 {k : ℕ}
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (v : Fin k → ℤ) (P : Fin k → A) :
    q (∑ i, v i • P i) =
      ∑ i, ∑ j, Matrix.of (fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2) i j *
        (v i : ℝ) * (v j : ℝ) := by
  have ideal_mem_lem_130 : ∀ x, q x = IsMatrixLinearEqPred1078 q x x := fun x => by
    unfold IsMatrixLinearEqPred1078
    rw [matrix_linear_eq_lem_9594 hq]
    ring
  rw [ideal_mem_lem_130, sum_eq_lem_2424 hq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matrix_linear_eq_lem_7856, sum_eq_lem_2424 hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [matrix_linear_eq_lem_7856, Matrix.of_apply]
  unfold IsMatrixLinearEqPred1078
  ring

end h_step_hyp_58564

private lemma matrix_linear_lt_lem_52 (h_step_hyp_9386 : IsAbsNeZeroPred42) (W : WeierstrassCurve ℝ) (hΔ : W.Δ ≠ 0) :
    0 < IsAbsIntegralLtPred W := by
  have h_lt_hyp_1270 : 0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
    by_contra h
    push Not at h
    have h₄ : W.c₄ = 0 := by
      by_contra h'
      have := pow_pos (abs_pos.2 h') 3
      linarith [le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)]
    have h₆ : W.c₆ = 0 := by
      by_contra h'
      have := pow_pos (abs_pos.2 h') 2
      rw [sq_abs] at this
      linarith [le_max_right (|W.c₄| ^ 3) (W.c₆ ^ 2)]
    have hrel := W.c_relation
    rw [h₄, h₆] at hrel
    apply hΔ
    linarith
  have := h_step_hyp_9386 W hΔ
  have hpos : 0 < (1 / 3 : ℝ) * max (|W.c₄| ^ 3) (W.c₆ ^ 2) ^ (-(1 / 12 : ℝ)) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos h_lt_hyp_1270 _)
  linarith

private lemma sum_not_of_lin_indep_lem {A : Type*} [AddCommGroup A] {k : ℕ} {P : Fin k → A}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  intro h
  obtain ⟨n, hn, core_arithmetic_le_lem_1142⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h
  have core_arithmetic_eq_lem_7230 := Fintype.linearIndependent_iff.1 hP (fun i => (n : ℤ) * v i) (by
    rw [← core_arithmetic_le_lem_1142, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, natCast_zsmul])
  apply core_arithmetic_eq_lem_15176
  funext i
  have := core_arithmetic_eq_lem_7230 i
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' (by exact_mod_cast hn.ne')
  · exact h'

private lemma matrix_ne_zero_lem_10 {k : ℕ} (U : GL (Fin k) ℤ) (l : Fin k) :
    (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
  intro h
  have diff_det_eq_of_matrix_lem_6 := congrArg Matrix.det U.mul_inv
  rw [Matrix.det_mul, Matrix.det_one,
    Matrix.det_eq_zero_of_row_eq_zero l (fun j => congrFun h j), zero_mul] at diff_det_eq_of_matrix_lem_6
  exact zero_ne_one diff_det_eq_of_matrix_lem_6

private lemma submodule_matrix_sum_eq_lem_2 {A : Type*} [AddCommGroup A] {k : ℕ} (U : GL (Fin k) ℤ)
    (P : Fin k → A) :
    Submodule.span ℤ (Set.range fun l => ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i) =
      Submodule.span ℤ (Set.range P) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hU : U.inv * (U : Matrix (Fin k) (Fin k) ℤ) = 1 := U.inv_val
    have hP : ∑ l, U.inv i l • ∑ m, (U : Matrix (Fin k) (Fin k) ℤ) l m • P m = P i := by
      calc _ = ∑ m, (U.inv * (U : Matrix (Fin k) (Fin k) ℤ)) i m • P m := by
            simp_rw [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
            exact Finset.sum_comm
        _ = P i := by rw [hU]; simp [Matrix.one_apply]
    rw [← hP]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private lemma matrix_linear_le_lem_1928 {h C X : ℝ} {d e k : ℕ} (hd : 0 < (d : ℝ)) (hh : 0 ≤ h)
    (hC : 0 ≤ C) (hX : 0 ≤ X)
    (hle : h * (log 2 / d) ^ (k - 1) ≤ (4 / 3 : ℝ) ^ e * (C * X)) :
    h ≤ 2 ^ e * C * (2 * d) ^ (k - 1) * X := by
  have diff_on_diff_exists_lem_8 : (1 : ℝ) ≤ 2 * log 2 := by linarith [Real.log_two_gt_d9]
  have matrix_linear_le_lem_796 : (1 : ℝ) ≤ (2 * log 2) ^ (k - 1) := one_le_pow₀ diff_on_diff_exists_lem_8
  have hsplit : (2 * log 2) ^ (k - 1) = (log 2 / d) ^ (k - 1) * (2 * d) ^ (k - 1) := by
    rw [← mul_pow]
    congr 1
    field_simp
  have h_eq_hyp_9418 : (4 / 3 : ℝ) ^ e ≤ 2 ^ e := pow_le_pow_left₀ (by norm_num) (by norm_num) e
  have has_deriv_eq_lem_62 : 0 ≤ (2 * (d : ℝ)) ^ (k - 1) := by positivity
  calc h ≤ h * (2 * log 2) ^ (k - 1) := le_mul_of_one_le_right hh matrix_linear_le_lem_796
    _ = h * (log 2 / d) ^ (k - 1) * (2 * d) ^ (k - 1) := by rw [hsplit]; ring
    _ ≤ (4 / 3 : ℝ) ^ e * (C * X) * (2 * d) ^ (k - 1) := mul_le_mul_of_nonneg_right hle has_deriv_eq_lem_62
    _ ≤ 2 ^ e * (C * X) * (2 * d) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_eq_hyp_9418 (by positivity)) has_deriv_eq_lem_62
    _ = 2 ^ e * C * (2 * d) ^ (k - 1) * X := by ring

theorem matrix_linear_eq_lem_7114 : IsMatrixLinearEqPred1300 := by
  intro S d s h_step_hyp_54644 h_step_hyp_9386 h_step_hyp_47336 h_step_hyp_23014 h_step_hyp_40504 h_step_hyp_53980 k n W L M f G θ hW hG hθ P hP h_step_hyp_4060
  obtain ⟨hc, h_step_hyp_40504⟩ := h_step_hyp_40504
  have hd : (0 : ℝ) < d := one_div_pos.mp hc
  set c : ℝ := 1 / (d : ℝ)
  have hμ : 0 < c * log 2 := mul_pos hc (Real.log_pos (by norm_num))
  have h_finrank_hyp_26 : c * log 2 = log 2 / d := by simp only [c]; ring
  obtain ⟨hΔ, artin_galois_exists_of_submodule_matrix_lem, -, -, -⟩ := id hW
  set X := (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1))
  set C₀ : ℝ := (S k 0 n : ℝ)
  have h_ne_zero_hyp_1022 : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
    simpa [WeierstrassCurve.map_Δ] using hΔ
  have h_step_hyp_61992 := matrix_linear_lt_lem_52 h_step_hyp_9386 _ h_ne_zero_hyp_1022
  set Ω := IsAbsIntegralLtPred (W.map (Int.castRingHom ℝ))
  have hR : core_arithmetic_eq_lem_88 (W.baseChange ℚ) P ≤ C₀ * X := by
    have h0 := h_step_hyp_54644 k 0 n W L M f G θ hW hG hθ ![] linearIndependent_empty_type
    have h_step_hyp_6936 : core_arithmetic_eq_lem_88 (W.baseChange ℚ) (![] : Fin 0 → (W.baseChange ℚ).toAffine.Point) = 1 :=
      Matrix.det_fin_zero
    rw [h_step_hyp_6936, mul_one] at h0
    have h1 : Ω * core_arithmetic_eq_lem_88 (W.baseChange ℚ) P ≤ Ω * (C₀ * X) := by
      have := h_step_hyp_4060.trans h0
      linarith
    exact le_of_mul_le_mul_left h1 h_step_hyp_61992
  obtain ⟨A, B, e, hdisc, h_step_hyp_26672, -, he⟩ := h_step_hyp_47336 W hΔ artin_galois_exists_of_submodule_matrix_lem
  set q := matrixLinearDef_1100 (W.baseChange ℚ)
  have hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y := fun x y => by
    rw [he, he, he, he, map_add, map_sub]
    exact h_step_hyp_23014 A B hdisc _ _
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, ¬ IsOfFinAddOrder x → c * log 2 ≤ q x := fun x hx => by
    rw [he]
    have hfin : ¬ IsOfFinAddOrder (e x) := fun h' => hx (by
      obtain ⟨m, hm, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h'
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, hm, ?_⟩
      rw [← map_nsmul] at hm0
      exact e.injective (hm0.trans (map_zero e).symm))
    have hsize : log 2 ≤ logAbsDef A B :=
      Real.log_le_log (by norm_num) (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_left hsize hc.le).trans (h_step_hyp_40504 A B hdisc h_step_hyp_26672 _ hfin)
  obtain ⟨U, hU⟩ := h_step_hyp_53980 k (Matrix.of fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2)
    (c * log 2) (by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      rw [add_comm (P j) (P i)]
      ring) hμ (fun v core_arithmetic_eq_lem_15176 => by
      rw [← matrix_sum_eq_lem_60 hq]
      exact polynomial_rings_le_of_mvpoly_poly_lem_152 _ (sum_not_of_lin_indep_lem hP core_arithmetic_eq_lem_15176))
  set Q : Fin k → (W.baseChange ℚ).toAffine.Point :=
    fun l => ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i
  have hQ : ∀ l, q (Q l) = ∑ i, ∑ j,
      Matrix.of (fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2) i j *
        ((U : Matrix (Fin k) (Fin k) ℤ) l i : ℝ) * ((U : Matrix (Fin k) (Fin k) ℤ) l j : ℝ) :=
    fun l => matrix_sum_eq_lem_60 hq _ P
  have h_step_hyp_61370 : ∀ l, c * log 2 ≤ q (Q l) := fun l =>
    polynomial_rings_le_of_mvpoly_poly_lem_152 _ (sum_not_of_lin_indep_lem hP (matrix_ne_zero_lem_10 U l))
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ l, q (Q l) ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * (C₀ * X) := by
    simp_rw [hQ]
    refine hU.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact hR
  refine ⟨Q, submodule_matrix_sum_eq_lem_2 U P, fun l => ?_⟩
  have h_step_hyp_19782 : q (Q l) * (c * log 2) ^ (k - 1) ≤ ∏ m, q (Q m) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    refine mul_le_mul_of_nonneg_left ?_ (hμ.le.trans (h_step_hyp_61370 l))
    calc (c * log 2) ^ (k - 1) = ∏ _m ∈ Finset.univ.erase l, c * log 2 := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l),
            Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ m ∈ Finset.univ.erase l, q (Q m) :=
          Finset.prod_le_prod₀ (fun _ _ => hμ.le) (fun m _ => h_step_hyp_61370 m)
  have hX : 0 ≤ X := by positivity
  have hC₀ : 0 ≤ C₀ := Nat.cast_nonneg _
  rw [h_finrank_hyp_26] at h_step_hyp_19782
  have h_eq_hyp_1326 := matrix_linear_le_lem_1928 hd (hμ.le.trans (h_step_hyp_61370 l)) hC₀ hX (h_step_hyp_19782.trans mvpoly_poly_tot_deg_le_lem_206)
  unfold matrixLinearDef_690
  push_cast
  exact h_eq_hyp_1326

end Corollaries
