module
public import Proofs.ArtinGalois.ArtinGaloisNs2960GaloisCardStruct

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960

section
variable {L : Type} [Field L]

theorem log_abs_ne_lem (t : ℝ) : max (-t) 0 - max t 0 = -t := by
  rcases le_total t 0 with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

theorem log_le_lem_322 (matrixLinearDef_184 : AbsoluteValue L ℝ) {y : L} (h1 : y ≠ 1)
    (h : 1 / 2 ≤ matrixLinearDef_184 (1 - y)) :
    linearRecurrenceDef_36 (fun z => -Real.log (matrixLinearDef_184 z)) y + Real.log (matrixLinearDef_184 y) ≤ Real.log 2 := by
  have hb : 0 < matrixLinearDef_184 (1 - y) := matrixLinearDef_184.pos (sub_ne_zero.mpr (Ne.symm h1))
  have diff_on_diff_exists_lem_8 : -Real.log 2 ≤ Real.log (matrixLinearDef_184 (1 - y)) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by rw [inv_eq_one_div]; exact h)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm := log_abs_ne_lem (Real.log (matrixLinearDef_184 y))
  show max (-Real.log (matrixLinearDef_184 y)) 0 + max (-Real.log (matrixLinearDef_184 (1 - y))) 0 - max (- -Real.log (matrixLinearDef_184 y)) 0 +
    Real.log (matrixLinearDef_184 y) ≤ Real.log 2
  rw [neg_neg]
  have : max (-Real.log (matrixLinearDef_184 (1 - y))) 0 ≤ Real.log 2 := max_le (by linarith) h2.le
  linarith

theorem log_le_lem_1416 (matrixLinearDef_184 : AbsoluteValue L ℝ) {y : L} (h1 : y ≠ 1)
    (h : matrixLinearDef_184 (1 - y) < 1 / 2) :
    linearRecurrenceDef_36 (fun z => -Real.log (matrixLinearDef_184 z)) y + Real.log (matrixLinearDef_184 (1 - y)) ≤ Real.log 2 := by
  have hb : 0 < matrixLinearDef_184 (1 - y) := matrixLinearDef_184.pos (sub_ne_zero.mpr (Ne.symm h1))
  have h_eq_hyp_6180 : (1 : ℝ) ≤ matrixLinearDef_184 y + matrixLinearDef_184 (1 - y) := by
    have e : y + (1 - y) = 1 := by ring
    have := matrixLinearDef_184.add_le y (1 - y)
    rwa [e, matrixLinearDef_184.map_one] at this
  have hlb : Real.log (matrixLinearDef_184 (1 - y)) < 0 := Real.log_neg hb (by linarith)
  have hla : -Real.log 2 < Real.log (matrixLinearDef_184 y) := by
    rw [← Real.log_inv]
    exact Real.log_lt_log (by norm_num) (by rw [inv_eq_one_div]; linarith)
  have hm := log_abs_ne_lem (Real.log (matrixLinearDef_184 y))
  show max (-Real.log (matrixLinearDef_184 y)) 0 + max (-Real.log (matrixLinearDef_184 (1 - y))) 0 - max (- -Real.log (matrixLinearDef_184 y)) 0 +
    Real.log (matrixLinearDef_184 (1 - y)) ≤ Real.log 2
  rw [neg_neg, max_eq_left (by linarith : (0 : ℝ) ≤ -Real.log (matrixLinearDef_184 (1 - y)))]
  linarith

theorem log_ne_zero_lem_26 (matrixLinearDef_184 : AbsoluteValue L ℝ) {N : L} (hN : N ≠ 0) {y : L} (hy : y ≠ 0)
    (h1 : y ≠ 1) :
    ∃ u : Fin 3, linearRecurrenceDef_50 u y ≠ 0 ∧ linearRecurrenceDef_34 u y ≠ 0 ∧
      linearRecurrenceDef_36 (fun z => -Real.log (matrixLinearDef_184 z)) y - (Real.log 2 - Real.log (matrixLinearDef_184 N)) ≤
        Real.log (matrixLinearDef_184 (N * linearRecurrenceDef_34 u y / linearRecurrenceDef_50 u y)) := by
  have ha : 0 < matrixLinearDef_184 y := matrixLinearDef_184.pos hy
  have hb' : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hn : 0 < matrixLinearDef_184 N := matrixLinearDef_184.pos hN
  have c0 : linearRecurrenceDef_50 (0 : Fin 3) y = y := rfl
  have d0 : linearRecurrenceDef_34 (0 : Fin 3) y = 1 := rfl
  have c1 : linearRecurrenceDef_50 (1 : Fin 3) y = 1 - y := rfl
  have d1 : linearRecurrenceDef_34 (1 : Fin 3) y = -1 := rfl
  by_cases h : 1 / 2 ≤ matrixLinearDef_184 (1 - y)
  · refine ⟨0, by rw [c0]; exact hy, by rw [d0]; exact one_ne_zero, ?_⟩
    rw [c0, d0, mul_one, map_div₀, Real.log_div hn.ne' ha.ne']
    have := log_le_lem_322 matrixLinearDef_184 h1 h
    linarith
  · push_neg at h
    refine ⟨1, by rw [c1]; exact hb', by rw [d1]; exact neg_ne_zero.mpr one_ne_zero, ?_⟩
    have e : N * -1 / (1 - y) = -(N / (1 - y)) := by ring
    rw [c1, d1, e, AbsoluteValue.map_neg, map_div₀, Real.log_div hn.ne' (matrixLinearDef_184.pos hb').ne']
    have := log_le_lem_1416 matrixLinearDef_184 h1 h
    linarith

def matrixLinearDef_670 {d : ℕ} (u : Fin 3) (i : Fin d) : LinearRecurrenceSymbolsNs d :=
  ⟨1, u, i, ⟨0, Nat.factorial_pos d⟩, false⟩

theorem matrix_linear_eq_lem_7646 {d : ℕ} (ζ : L) (x : Fin d → L) (u : Fin 3) (i : Fin d) :
    (matrixLinearDef_670 u i).ArtinGaloisStruct12 ζ x = (d.factorial : L) * linearRecurrenceDef_50 u (x i) := by
  simp [matrixLinearDef_670, LinearRecurrenceSymbolsNs.ArtinGaloisStruct12]

theorem matrix_linear_eq_lem_9806 {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (u : Fin 3)
    (i : Fin d) :
    (matrixLinearDef_670 u i).deriv_sum_eq_lem_42 ζ x g = ((d.factorial : L) * linearRecurrenceDef_34 u (x i)) • g i := by
  ext k
  simp [matrixLinearDef_670, LinearRecurrenceSymbolsNs.deriv_sum_eq_lem_42, Finset.sum_apply, mul_assoc]

theorem matrix_linear_eq_lem_5374 {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (u : Fin 3)
    (i : Fin d) (hN : (d.factorial : L) ≠ 0) (hu : linearRecurrenceDef_50 u (x i) ≠ 0) :
    ((d.factorial : L) / (matrixLinearDef_670 u i).ArtinGaloisStruct12 ζ x) • (matrixLinearDef_670 u i).deriv_sum_eq_lem_42 ζ x g =
      ((d.factorial : L) * linearRecurrenceDef_34 u (x i) / linearRecurrenceDef_50 u (x i)) • g i := by
  rw [matrix_linear_eq_lem_7646, matrix_linear_eq_lem_9806, smul_smul]
  congr 1
  field_simp

end

theorem matrix_linear_ne_zero_lem_252 : MatrixDetLogStruct := by
  intro L _ _ d s ζ x g A matrixLinearDef_184 hx diff_det_eq_of_matrix_lem_6
  have hN : ((d.factorial : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  choose u hu0 hu1 hu using fun a : Fin s => log_ne_zero_lem_26 matrixLinearDef_184 hN (hx (A a)).1 (hx (A a)).2
  set c : Fin s → L := fun a => (d.factorial : L) * linearRecurrenceDef_34 (u a) (x (A a)) / linearRecurrenceDef_50 (u a) (x (A a))
    with hc
  have hc0 : ∀ a, c a ≠ 0 := fun a => div_ne_zero (mul_ne_zero hN (hu1 a)) (hu0 a)
  have h_step_hyp_5298 : matrixDetDerivDef ζ x g (fun a => matrixLinearDef_670 (u a) (A a)) =
      (∏ a, c a) * (Matrix.of fun a => g (A a)).det := by
    unfold matrixDetDerivDef
    have hM : (Matrix.of fun a => ((d.factorial : L) / (matrixLinearDef_670 (u a) (A a)).ArtinGaloisStruct12 ζ x) •
        (matrixLinearDef_670 (u a) (A a)).deriv_sum_eq_lem_42 ζ x g) = Matrix.diagonal c * Matrix.of fun a => g (A a) := by
      ext a k
      rw [Matrix.of_apply, matrix_linear_eq_lem_5374 ζ x g (u a) (A a) hN (hu0 a), Matrix.diagonal_mul]
      simp [hc]
    rw [hM, Matrix.det_mul, Matrix.det_diagonal]
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ a, c a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hc0 a
  refine ⟨fun a => matrixLinearDef_670 (u a) (A a), fun a => ⟨rfl, fun h => by simp [matrixLinearDef_670] at h⟩, ?_, ?_⟩
  · rw [h_step_hyp_5298]; exact mul_ne_zero mvpoly_poly_tot_deg_le_lem_206 diff_det_eq_of_matrix_lem_6
  · rw [h_step_hyp_5298, map_mul, map_prod, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun a _ => (matrixLinearDef_184.pos (hc0 a)).ne') (matrixLinearDef_184.pos diff_det_eq_of_matrix_lem_6).ne',
      Real.log_prod fun a _ => (matrixLinearDef_184.pos (hc0 a)).ne']
    have hs : ∑ a, (linearRecurrenceDef_36 (fun y => -Real.log (matrixLinearDef_184 y)) (x (A a)) -
        (Real.log 2 - Real.log (matrixLinearDef_184 ((d.factorial : ℕ) : L)))) ≤ ∑ a, Real.log (matrixLinearDef_184 (c a)) :=
      Finset.sum_le_sum fun a _ => hu a
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
