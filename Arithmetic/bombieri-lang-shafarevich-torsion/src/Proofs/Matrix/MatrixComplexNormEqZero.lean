import Proofs.Matrix.MatrixComplexDeriv13
import Proofs.Matrix.MatrixDetComplex51

namespace AuxNs4304

open AuxNs2092.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {W : Matrix ν ν ℂ}

private def auxDef_8145 (i : ν) : {m : ν → ℤ // m i = 0} × ℤ ≃ (ν → ℤ) where
  toFun p := Function.update p.1.1 i p.2
  invFun l := (⟨Function.update l i 0, by simp⟩, l i)
  left_inv := by
    rintro ⟨⟨m, hm⟩, n⟩
    simp [hm.symm]
  right_inv l := by simp

private theorem of_complex_lem_861 (h : W.IsSymm) (i : ν) (x z : ν → ℂ) (n : ℂ) :
    (x + Pi.single i n) ⬝ᵥ (W *ᵥ (x + Pi.single i n) + 2 • z) =
      x ⬝ᵥ (W *ᵥ x + 2 • z) + (2 * n * (z i + (W *ᵥ x) i) + n ^ 2 * W i i) := by
  have e : (W *ᵥ Pi.single i n) i = W i i * n := by simp
  simp only [mulVec_add, add_dotProduct, dotProduct_add, eq_of_complex_lem_972 h x (Pi.single i n), single_dotProduct, e,
    two_smul]
  ring

private theorem eq_of_complex_lem_1099 (h : aux_sym_4990 W) (i : ν) (y z : ν → ℂ) :
    y ⬝ᵥ matrixComplexDef_161 i W *ᵥ z = y ⬝ᵥ z + (y i - (W *ᵥ y) i) * z i / W i i := by
  have h0 := aux_ne_zero_lem_1000 h i
  have e : matrixComplexDef_161 i W *ᵥ z = z + (z i / W i i) • (Pi.single i 1 - W *ᵥ Pi.single i 1) := by
    ext j
    rw [eq_of_matrix_complex_lem_48]
    by_cases hj : j = i
    · subst hj
      simp
      field_simp
      ring
    · simp [hj]
      ring
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_sub, eq_of_complex_lem_972 h.1, single_dotProduct, dotProduct_single,
    smul_eq_mul]
  ring

theorem complex_sum_eq_zero_lem_5 (h : aux_sym_4990 W) (i : ν) (z : ν → ℂ) : aux_sym_153 W z = ∑' m : {m : ν → ℤ // m i = 0},
    ex ((fun j => (m.1 j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (m.1 j : ℂ)) + 2 • z)) *
      jacobiTheta₂ (z i + (W *ᵥ fun j => (m.1 j : ℂ)) i) (W i i) := by
  obtain ⟨c, c0, hc⟩ := sum_le_of_matrix_lem h.2
  have hs : Summable fun l : ν → ℤ => ex ((fun j => (l j : ℂ)) ⬝ᵥ (W *ᵥ (fun j => (l j : ℂ)) + 2 • z)) :=
    Summable.of_norm_bounded (exp_sum_lem_2.mul_left _) fun l => complex_norm_le_of_matrix_lem_8 (c := c / 2) (R := ‖z‖) (half_pos c0)
      (fun y => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc y) (fun j k => by simpa using (half_pos c0).le)
      (fun j => (abs_im_le_norm _).trans (norm_le_pi_norm z j)) l
  rw [aux_sym_153, ← (auxDef_8145 i).tsum_eq]
  refine ((auxDef_8145 i).summable_iff.2 hs).tsum_prod.trans (tsum_congr fun m => ?_)
  rw [jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : (fun j => ((auxDef_8145 i (m, n)) j : ℂ)) = (fun j => (m.1 j : ℂ)) + Pi.single i (n : ℂ) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [auxDef_8145, m.2]
    · simp [auxDef_8145, hj]
  simp only [Function.comp_apply, e]
  rw [of_complex_lem_861 h.1, eq_of_complex_lem_376, jacobiTheta₂_term]
  simp only [ex]
  congr 2
  ring

theorem complex_lem_388 (h : aux_sym_4990 W) (i : ν) (z : ν → ℂ) : aux_sym_153 W z =
    1 / (-I * W i i) ^ (1 / 2 : ℂ) * ex (-(z i ^ 2 / W i i)) * aux_sym_153 (matrixComplexDef_99 i W) (matrixComplexDef_161 i W *ᵥ z) := by
  have h0 := aux_ne_zero_lem_1000 h i
  rw [complex_sum_eq_zero_lem_5 h i, complex_sum_eq_zero_lem_5 (aux_lem_24135 h i) i, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  have hx : (fun j => (m.1 j : ℂ)) i = 0 := by simp [m.2]
  generalize (fun j => (m.1 j : ℂ)) = x at hx
  have e1 : matrixComplexDef_99 i W *ᵥ x = matrixComplexDef_161 i W *ᵥ W *ᵥ x := by
    have e := of_matrix_complex_lem_19 W hx 0
    rw [← hx, Function.update_eq_self, hx] at e
    ext j
    rw [e, eq_of_matrix_complex_lem_48]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have e2 : matrixComplexDef_99 i W i i = -1 / W i i := by simp [matrixComplexDef_99]
  have aux_sym_7858 : cexp (-Real.pi * I * (z i + (W *ᵥ x) i) ^ 2 / W i i) = ex (-((z i + (W *ᵥ x) i) ^ 2 / W i i)) := by
    rw [ex]
    congr 1
    ring
  have aux_sym_755 : x ⬝ᵥ (W *ᵥ x + 2 • z) + -((z i + (W *ᵥ x) i) ^ 2 / W i i) =
      -(z i ^ 2 / W i i) + x ⬝ᵥ matrixComplexDef_161 i W *ᵥ (W *ᵥ x + 2 • z) := by
    rw [eq_of_complex_lem_1099 h, hx]
    simp only [Pi.add_apply, two_smul]
    ring
  rw [jacobiTheta₂_functional_equation, e1, e2, aux_sym_7858, ← mulVec_smul, ← mulVec_add, eq_of_matrix_complex_lem_48, eq_of_matrix_complex_lem_48,
    ite_eq_left rfl, ite_eq_left rfl, ← add_div]
  have aux_sym_6595 := congrArg ex aux_sym_755
  rw [eq_of_complex_lem_376, eq_of_complex_lem_376] at aux_sym_6595
  linear_combination (1 / (-I * W i i) ^ (1 / 2 : ℂ) * jacobiTheta₂ ((z i + (W *ᵥ x) i) / W i i) (-1 / W i i)) * aux_sym_6595

theorem complex_lem_171 (h : aux_sym_4990 W) (i : ν) :
    (auxDef_10171 i).AuxNs4634 W (matrixComplexDef_99 i W) (1 / (-I * W i i) ^ (1 / 2 : ℂ)) := by
  have h0 := aux_ne_zero_lem_1000 h i
  refine ⟨one_div_ne_zero ?_, ⟨matrixComplexDef_161 i W, ?_, aux_eq_lem_12689 h i⟩, fun a => ?_⟩
  · simp [h0]
  · rw [det_eq_of_matrix_complex_lem_18, show 8 = 2 * 4 from rfl, pow_mul, div_pow _ _ 2, one_div (2 : ℂ), cpow_ofNat_inv_pow, div_pow,
      div_pow, mul_pow, neg_pow, I_pow_four]
    norm_num
  · have e0 : aux_decl_185 2 (auxDef_10171 i).aux_sym_8482 = 0 := by
      rw [show (auxDef_10171 i).aux_sym_8482 = 0 from rfl]
      ext j <;> simp [aux_decl_185, aux_sym_5846]
    have e1 : aux_sym_822 ((auxDef_10171 i).map a).1 = aux_sym_822 a.1 + Pi.single i (-(a.2 i : ℂ) - a.1 i) := by
      rw [show ((auxDef_10171 i).map a).1 = Function.update a.1 i (-a.2 i) from rfl]
      ext j
      by_cases hj : j = i
      · subst hj
        simp [aux_sym_822]
      · simp [aux_sym_822, hj]
    have e2 : aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 W a + -(aux_sym_5201 W a i ^ 2 / W i i) =
        aux_sym_822 ((auxDef_10171 i).map a).1 ⬝ᵥ matrixComplexDef_161 i W *ᵥ aux_sym_5201 W a := by
      have aux_sym_7858 : aux_sym_5201 W a i = (W *ᵥ aux_sym_822 a.1) i + a.2 i := rfl
      rw [eq_of_complex_lem_1099 h, e1, add_dotProduct, single_dotProduct, mulVec_add, mulVec_single]
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, col_apply, aux_sym_7858, aux_sym_822, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op]
      field_simp
      ring
    rw [e0, aux_sym_79, add_zero, aux_sym_4578, aux_sym_4578, aux_eq_lem_12689 h, complex_lem_388 h i, ← e2, eq_of_complex_lem_376]
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, sub_self, ofReal_zero, mul_zero, aux_eq_lem_5886]
    ring

end AuxNs4304
