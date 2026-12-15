module

public import Proofs.MatrixLinear.CorollariesMatrixLinear880

@[expose] public section

namespace Corollaries

open AbcStatement Real

section Pairing

variable {G : Type*} [AddCommGroup G] {h : G → ℝ}

private lemma matrix_linear_eq_zero_lem_1144
    (coreArithmeticDef_1500 : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) : h 0 = 0 := by
  have := coreArithmeticDef_1500 0 0
  simp only [add_zero, sub_zero] at this
  linarith

private lemma matrix_linear_eq_lem_2574
    (coreArithmeticDef_1500 : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) (x y z : G) :
    h (x + y + z) = h (x + y) + h (y + z) + h (x + z) - h x - h y - h z := by
  have p2 := coreArithmeticDef_1500 (x + y) z
  have core_arithmetic_ne_zero_lem_70 := coreArithmeticDef_1500 (x + z) y
  have matrix_linear_le_lem_512 := coreArithmeticDef_1500 x (y - z)
  have core_arithmetic_iff_lem_736 := coreArithmeticDef_1500 y z
  rw [show x + z + y = x + y + z by abel, show x + z - y = x - y + z by abel] at core_arithmetic_ne_zero_lem_70
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x - y + z by abel] at matrix_linear_le_lem_512
  linarith

private lemma sum_eq_lem_1034
    (coreArithmeticDef_1500 : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) (z : G) :
    h ((∑ i, v i • P i) + z) - h (∑ i, v i • P i) - h z =
      ∑ i, (v i : ℝ) * (h (P i + z) - h (P i) - h z) := by
  let φ : G →+ ℝ := AddMonoidHom.mk' (fun x => h (x + z) - h x - h z) fun x y => by
    have := matrix_linear_eq_lem_2574 coreArithmeticDef_1500 x y z
    linarith
  have := map_sum φ (fun i => v i • P i) Finset.univ
  simp only [map_zsmul, zsmul_eq_mul] at this
  exact this

private lemma sum_eq_lem_1130
    (coreArithmeticDef_1500 : ∀ x y : G, h (x + y) + h (x - y) = 2 * h x + 2 * h y) {k : ℕ} (v : Fin k → ℤ)
    (P : Fin k → G) :
    h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) := by
  have h0 := matrix_linear_eq_zero_lem_1144 coreArithmeticDef_1500
  have val_fld_6544 := coreArithmeticDef_1500 (∑ i, v i • P i) (∑ i, v i • P i)
  rw [sub_self, h0] at val_fld_6544
  have e1 := sum_eq_lem_1034 coreArithmeticDef_1500 v P (∑ i, v i • P i)
  have e2 : ∀ i, h (P i + ∑ i, v i • P i) - h (P i) - h (∑ i, v i • P i) =
      ∑ j, (v j : ℝ) * (h (P j + P i) - h (P j) - h (P i)) := by
    intro i
    have := sum_eq_lem_1034 coreArithmeticDef_1500 v P (P i)
    rw [add_comm (P i)]
    linarith
  have h_step_hyp_34564 : 2 * h (∑ i, v i • P i) =
      ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ) := by
    rw [show 2 * h (∑ i, v i • P i) = h ((∑ i, v i • P i) + ∑ i, v i • P i) -
      h (∑ i, v i • P i) - h (∑ i, v i • P i) by linarith, e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e2 i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm (P j) (P i)]
    ring
  have h_le_hyp_1738 : ∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) / 2 * (v i : ℝ) * (v j : ℝ) =
      (∑ i, ∑ j, (h (P i + P j) - h (P i) - h (P j)) * (v i : ℝ) * (v j : ℝ)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h_le_hyp_1738]
  linarith

end Pairing

private lemma prod_le_lem_210 {k : ℕ} (a : Fin k → ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (ha : ∀ l, μ ≤ a l) (l : Fin k) : a l * μ ^ (k - 1) ≤ ∏ m, a m := by
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ l)]
  have hcard : (Finset.univ.erase l).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (hμ.trans (ha l))
  rw [← hcard, ← Finset.prod_const]
  gcongr with m hm
  all_goals first | exact hμ | exact ha _

private lemma sum_not_of_lin_indep_lem {G : Type*} [AddCommGroup G] {k : ℕ} {P : Fin k → G}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  intro ht
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ht
  have hsum : ∑ i, ((n : ℤ) * v i) • P i = 0 := by
    simp_rw [mul_smul, ← Finset.smul_sum, natCast_zsmul]
    exact hnx
  have witt_subspace_eq_zero_lem_174 := Fintype.linearIndependent_iff.mp hP _ hsum
  refine core_arithmetic_eq_lem_15176 (funext fun i => ?_)
  rcases mul_eq_zero.mp (witt_subspace_eq_zero_lem_174 i) with h | h
  · exact absurd h (by exact_mod_cast hn.ne')
  · exact h

private lemma matrix_linear_le_lem_2202 : (1 : ℝ) ≤ 2 * log 2 := by
  have := Real.log_two_gt_d9
  linarith

theorem matrix_linear_eq_lem_9160 : IsMatrixLinearEqPred1342 := by
  intro d s h_step_hyp_7706 coreArithmeticDef_1500 h_step_hyp_24782 h_matrix_eq_hyp_24 k
  obtain ⟨hc, hl⟩ := h_step_hyp_24782
  set c : ℝ := 1 / (d : ℝ) with h_step_hyp_53444
  have hd : (0 : ℝ) < d := by
    rcases (d.cast_nonneg : (0 : ℝ) ≤ d).lt_or_eq with h | h
    · exact h
    · rw [h_step_hyp_53444, ← h, div_zero] at hc
      exact absurd hc (lt_irrefl 0)
  have hcd : c * d = 1 := by rw [h_step_hyp_53444]; field_simp
  have hμ₀ : 0 < c * log 2 := mul_pos hc (log_pos one_lt_two)
  intro W hΔ artin_galois_exists_of_submodule_matrix_lem P hP
  obtain ⟨A₀, B₀, e, hdisc, h_step_hyp_26672, -, h_le_hyp_3772⟩ := h_step_hyp_7706 W hΔ artin_galois_exists_of_submodule_matrix_lem
  have h_step_hyp_30402 : ∀ x y,
      matrixLinearDef_1100 (W.baseChange ℚ) (x + y) + matrixLinearDef_1100 (W.baseChange ℚ) (x - y) =
      2 * matrixLinearDef_1100 (W.baseChange ℚ) x + 2 * matrixLinearDef_1100 (W.baseChange ℚ) y := by
    intro x y
    simp only [h_le_hyp_3772, map_add, map_sub]
    exact coreArithmeticDef_1500 A₀ B₀ hdisc (e x) (e y)
  have hsize : log 2 ≤ logAbsDef A₀ B₀ := by
    unfold logAbsDef
    exact log_le_log two_pos (le_max_right _ _)
  have hμ : c * log 2 ≤ c * logAbsDef A₀ B₀ := mul_le_mul_of_nonneg_left hsize hc.le
  have h_step_hyp_24308 : ∀ v : Fin k → ℤ, v ≠ 0 →
      c * logAbsDef A₀ B₀ ≤ matrixLinearDef_1100 (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v core_arithmetic_eq_lem_15176
    rw [h_le_hyp_3772]
    refine hl A₀ B₀ hdisc h_step_hyp_26672 _ fun ht => sum_not_of_lin_indep_lem hP core_arithmetic_eq_lem_15176 ?_
    have ht' : IsOfFinAddOrder (e (∑ i, v i • P i)) := ht
    exact (Function.Injective.isOfFinAddOrder_iff (f := e.toAddMonoidHom) e.injective).mp ht'
  let MatrixLinearNs540 : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
    (matrixLinearDef_1100 (W.baseChange ℚ) (P i + P j) - matrixLinearDef_1100 (W.baseChange ℚ) (P i) -
      matrixLinearDef_1100 (W.baseChange ℚ) (P j)) / 2
  have sumDef_264 : ∀ v : Fin k → ℤ, ∑ i, ∑ j, MatrixLinearNs540 i j * (v i : ℝ) * (v j : ℝ) =
      matrixLinearDef_1100 (W.baseChange ℚ) (∑ i, v i • P i) := by
    intro v
    rw [sum_eq_lem_1130 h_step_hyp_30402 v P]
    rfl
  have hsymm : MatrixLinearNs540.IsSymm := by
    ext i j
    simp only [MatrixLinearNs540, Matrix.transpose_apply, Matrix.of_apply, add_comm (P i) (P j)]
    ring
  obtain ⟨U, hU⟩ := h_matrix_eq_hyp_24 k MatrixLinearNs540 (c * logAbsDef A₀ B₀) hsymm (hμ₀.trans_le hμ)
    fun v core_arithmetic_eq_lem_15176 => (h_step_hyp_24308 v core_arithmetic_eq_lem_15176).trans_eq (sumDef_264 v).symm
  let Q : Fin k → (W.baseChange ℚ).toAffine.Point := fun l =>
    ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i
  have artin_galois_le_lem_3434 : ∀ l, (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
    intro l hl
    have hz : ∀ i, (U : Matrix (Fin k) (Fin k) ℤ) l i = 0 := fun i => congrFun hl i
    have h1 : ((U : Matrix (Fin k) (Fin k) ℤ) *
        ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ)) l l = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at h1
    simp [hz] at h1
  have hQ : ∀ l, c * logAbsDef A₀ B₀ ≤ matrixLinearDef_1100 (W.baseChange ℚ) (Q l) :=
    fun l => h_step_hyp_24308 _ (artin_galois_le_lem_3434 l)
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ l, matrixLinearDef_1100 (W.baseChange ℚ) (Q l) * (c * logAbsDef A₀ B₀) ^ (k - 1) ≤
      (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * MatrixLinearNs540.det := by
    intro l
    refine (prod_le_lem_210 (fun m => matrixLinearDef_1100 (W.baseChange ℚ) (Q m))
      (hμ₀.trans_le hμ).le hQ l).trans ?_
    exact (Finset.prod_congr rfl fun m _ => (sumDef_264 _).symm).trans_le hU
  have h_step_hyp_16948 : ∀ i,
      P i = ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l • Q l := by
    intro i
    have hinv : ∀ m, ∑ l, ((U⁻¹ : GL (Fin k) ℤ) : Matrix (Fin k) (Fin k) ℤ) i l *
        (U : Matrix (Fin k) (Fin k) ℤ) l m = if i = m then 1 else 0 := by
      intro m
      rw [← Matrix.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
    simp only [Q, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hinv, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  refine ⟨Q, le_antisymm ?_ ?_, fun l => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [h_step_hyp_16948 i]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have hreg : core_arithmetic_eq_lem_88 (W.baseChange ℚ) P = MatrixLinearNs540.det := rfl
    have infPlaceFinPlaceDiscrDef : 0 ≤ matrixLinearDef_1100 (W.baseChange ℚ) (Q l) := (hμ₀.trans_le hμ).le.trans (hQ l)
    have core_arithmetic_exists_lem_630 : matrixLinearDef_1100 (W.baseChange ℚ) (Q l) * (c * log 2) ^ (k - 1) ≤
        (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * MatrixLinearNs540.det :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hμ₀.le hμ _) infPlaceFinPlaceDiscrDef).trans (mvpoly_poly_tot_deg_le_lem_206 l)
    have diff_det_eq_of_matrix_lem_6 : 0 ≤ MatrixLinearNs540.det := by
      have h_eq_hyp_9418 : (0 : ℝ) < (4 / 3 : ℝ) ^ (k * (k - 1) / 2) := by positivity
      have := (mul_nonneg infPlaceFinPlaceDiscrDef (pow_pos hμ₀ (k - 1)).le).trans core_arithmetic_exists_lem_630
      exact nonneg_of_mul_nonneg_right (by linarith) h_eq_hyp_9418
    have deriv_coeff_nat_deg_le_lem_6 : (4 / 3 : ℝ) ^ (k * (k - 1) / 2) ≤ 2 ^ (k * (k - 1) / 2) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have matrix_linear_le_lem_796 : (1 : ℝ) ≤ (c * log 2) ^ (k - 1) * (2 * d) ^ (k - 1) := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      have : c * log 2 * (2 * d) = 2 * log 2 := by
        calc c * log 2 * (2 * d) = (c * d) * (2 * log 2) := by ring
          _ = 2 * log 2 := by rw [hcd, one_mul]
      rw [this]
      exact matrix_linear_le_lem_2202
    rw [hreg]
    simp only [matrixLinearDef_158]
    push_cast
    calc matrixLinearDef_1100 (W.baseChange ℚ) (Q l)
        ≤ matrixLinearDef_1100 (W.baseChange ℚ) (Q l) * ((c * log 2) ^ (k - 1) * (2 * d) ^ (k - 1)) :=
          le_mul_of_one_le_right infPlaceFinPlaceDiscrDef matrix_linear_le_lem_796
      _ = matrixLinearDef_1100 (W.baseChange ℚ) (Q l) * (c * log 2) ^ (k - 1) * (2 * d) ^ (k - 1) := by
          ring
      _ ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * MatrixLinearNs540.det * (2 * d) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right core_arithmetic_exists_lem_630 (by positivity)
      _ ≤ 2 ^ (k * (k - 1) / 2) * MatrixLinearNs540.det * (2 * d) ^ (k - 1) := by
          gcongr
      _ = 2 ^ (k * (k - 1) / 2) * (2 * d) ^ (k - 1) * MatrixLinearNs540.det := by ring

end Corollaries
