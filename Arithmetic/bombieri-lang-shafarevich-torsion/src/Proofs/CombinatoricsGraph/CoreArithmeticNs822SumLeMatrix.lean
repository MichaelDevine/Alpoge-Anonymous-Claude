module

public import Proofs.MatrixLinear.CoreArithmeticNs822MatrixLinearEq

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MatrixLinearNs1754.CoreArithmeticNs822

open Matrix

theorem sum_le_of_matrix_det_lem_8 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (C : ℝ)
    (hsym : ∀ i j, Y j i = Y i j) (hnn : ∀ m : Fin g → ℝ, 0 ≤ m ⬝ᵥ Y *ᵥ m) (hdiag : ∀ i, 0 < Y i i)
    (diff_det_eq_of_matrix_lem_6 : 0 < Y.det) (hP : ∏ i, Y i i ≤ C * Y.det) (m : Fin g → ℝ) :
    1 / (C * ((g : ℝ) + 1) ^ g) * ∑ i, Y i i * m i ^ 2 ≤ m ⬝ᵥ Y *ᵥ m := by
  set s : Fin g → ℝ := fun i => Real.sqrt (Y i i) with hs
  have h_lt_hyp_1232 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hdiag i)
  have hss : ∀ i, s i * s i = Y i i := fun i => Real.mul_self_sqrt (hdiag i).le
  set Z : Matrix (Fin g) (Fin g) ℝ := of fun i j => Y i j / (s i * s j) with IsConvexMeasureExistsPred82
  have h_step_hyp_58618 : ∀ x : Fin g → ℝ, x ⬝ᵥ Z *ᵥ x = (fun i => x i / s i) ⬝ᵥ Y *ᵥ (fun i => x i / s i) := by
    intro x
    simp only [dotProduct, mulVec, IsConvexMeasureExistsPred82, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi := (h_lt_hyp_1232 i).ne'
    have hj := (h_lt_hyp_1232 j).ne'
    field_simp
  have h_step_hyp_5646 : Z.IsHermitian := by
    refine IsHermitian.ext fun i j => ?_
    simp only [IsConvexMeasureExistsPred82, of_apply, star_trivial]
    rw [hsym, mul_comm (s j)]
  have h_step_hyp_47750 : Z.PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg h_step_hyp_5646 fun x => by rw [star_trivial, h_step_hyp_58618]; exact hnn _
  have h_step_hyp_29148 : ∀ i, Z i i = 1 := fun i => by
    simp only [IsConvexMeasureExistsPred82, of_apply, hss]; exact div_self (hdiag i).ne'
  have h_step_hyp_1654 : Z = diagonal (fun i => (s i)⁻¹) * Y * diagonal (fun i => (s i)⁻¹) := by
    ext i j
    simp only [IsConvexMeasureExistsPred82, of_apply, mul_diagonal, diagonal_mul]
    have hi := (h_lt_hyp_1232 i).ne'
    have hj := (h_lt_hyp_1232 j).ne'
    field_simp
  have h_prod_eq_hyp_18 : (∏ i, (s i)⁻¹) * (∏ i, (s i)⁻¹) * ∏ i, Y i i = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← hss i]
    have hi := (h_lt_hyp_1232 i).ne'
    field_simp
  have h_det_ne_zero_hyp_56 : Z.det * ∏ i, Y i i = Y.det := by
    rw [h_step_hyp_1654, det_mul, det_mul, det_diagonal]
    calc (∏ i, (s i)⁻¹) * Y.det * (∏ i, (s i)⁻¹) * ∏ i, Y i i
        = ((∏ i, (s i)⁻¹) * (∏ i, (s i)⁻¹) * ∏ i, Y i i) * Y.det := by ring
      _ = Y.det := by rw [h_prod_eq_hyp_18, one_mul]
  have h_det_le_hyp_8 : 0 ≤ Z.det := h_step_hyp_47750.det_nonneg
  have h_eq_hyp_8466 : 1 ≤ C * Z.det := by
    have h1 : Y.det ≤ Z.det * (C * Y.det) := by
      calc Y.det = Z.det * ∏ i, Y i i := h_det_ne_zero_hyp_56.symm
        _ ≤ Z.det * (C * Y.det) := mul_le_mul_of_nonneg_left hP h_det_le_hyp_8
    have h2 : Y.det * 1 ≤ Y.det * (C * Z.det) := by nlinarith
    exact le_of_mul_le_mul_left h2 diff_det_eq_of_matrix_lem_6
  set μ := h_step_hyp_5646.eigenvalues with hμ
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => h_step_hyp_47750.eigenvalues_nonneg i
  have h_det_hyp_72 : Z.det = ∏ i, μ i := by
    have := h_step_hyp_5646.det_eq_prod_eigenvalues
    simpa using this
  have h_sum_hyp_352 : ∑ i, μ i = g := by
    have matrix_linear_mem_lem_1702 : Z.trace = ∑ i, μ i := by simpa using h_step_hyp_5646.trace_eq_sum_eigenvalues
    rw [← matrix_linear_mem_lem_1702, trace]
    simp [h_step_hyp_29148]
  have h_le_hyp_198 : ∀ j, μ j ≤ (g : ℝ) + 1 := by
    intro j
    have := Finset.single_le_sum (f := μ) (fun k _ => hμ0 k) (Finset.mem_univ j)
    linarith
  have h_lt_hyp_366 : 0 < C := by
    have hp : 0 < ∏ i, Y i i := Finset.prod_pos fun i _ => hdiag i
    by_contra hc
    push_neg at hc
    nlinarith
  have h_step_hyp_5240 : ∀ i, 1 / (C * ((g : ℝ) + 1) ^ g) ≤ μ i := by
    intro i
    have h_prod_mem_hyp_4 : ∏ j ∈ Finset.univ.erase i, μ j ≤ ((g : ℝ) + 1) ^ g := by
      calc ∏ j ∈ Finset.univ.erase i, μ j ≤ ∏ _j ∈ Finset.univ.erase i, ((g : ℝ) + 1) :=
            Finset.prod_le_prod₀ (fun j _ => hμ0 j) (fun j _ => h_le_hyp_198 j)
        _ = ((g : ℝ) + 1) ^ (Finset.univ.erase i).card := Finset.prod_const _
        _ ≤ ((g : ℝ) + 1) ^ g := by
            apply pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
            calc (Finset.univ.erase i).card ≤ Finset.univ.card := Finset.card_erase_le
              _ = g := by simp
    have hsplit : ∏ j, μ j = μ i * ∏ j ∈ Finset.univ.erase i, μ j :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have h_lt_hyp_1018 : 0 < ((g : ℝ) + 1) ^ g := by positivity
    rw [div_le_iff₀ (mul_pos h_lt_hyp_366 h_lt_hyp_1018)]
    have h1 : 1 ≤ C * (μ i * ∏ j ∈ Finset.univ.erase i, μ j) := by rw [← hsplit, ← h_det_hyp_72]; exact h_eq_hyp_8466
    have h2 : C * (μ i * ∏ j ∈ Finset.univ.erase i, μ j) ≤ C * (μ i * ((g : ℝ) + 1) ^ g) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_prod_mem_hyp_4 (hμ0 i)) h_lt_hyp_366.le
    linarith
  have key := matrix_linear_le_of_matrix_lem_4 h_step_hyp_5646 _ h_step_hyp_5240 (fun i => s i * m i)
  rw [h_step_hyp_58618] at key
  have e1 : (fun i => s i * m i / s i) = m := by
    funext i; have := (h_lt_hyp_1232 i).ne'; field_simp
  have e2 : (fun i => s i * m i) ⬝ᵥ (fun i => s i * m i) = ∑ i, Y i i * m i ^ 2 := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hss i]; ring
  rw [e1, e2] at key
  exact key

theorem combinatorics_graph_eq_lem_3808 (h : IsMatrixDetAbsExistsPred10) : MatrixLinearNs1396 := by
  intro g
  set C : ℝ := (((g : ℝ) + 1) * 2 ^ g) ^ g with hC
  refine ⟨1 / (C * ((g : ℝ) + 1) ^ g), by positivity, fun Y hY => ?_⟩
  obtain ⟨IsArtinGaloisEqPred1428, h_le_hyp_6554, h_ne_zero_hyp_1110⟩ := core_arithmetic_exists_of_closed_abs_lem hY
  set σ := Tuple.sort (fun i => congr IsArtinGaloisEqPred1428 Y i i) with hσ
  set U := IsArtinGaloisEqPred1428.submatrix id σ with h_step_hyp_7584
  have hU : IsUnit U.det := det_prop_of_matrix_lem_32 h_le_hyp_6554 σ
  have artin_galois_exists_of_submodule_matrix_lem : ∀ V : Matrix (Fin g) (Fin g) ℤ, IsUnit V.det → matrixDetProdDef_6 U Y ≤ matrixDetProdDef_6 V Y := by
    intro V hV; rw [h_step_hyp_7584, combinatorics_graph_eq_of_matrix_lem_100]; exact h_ne_zero_hyp_1110 V hV
  refine ⟨U, hU, ?_, ?_, ?_⟩
  · intro i j hij
    rw [h_step_hyp_7584, combinatorics_graph_eq_of_matrix_lem_22, combinatorics_graph_eq_of_matrix_lem_22]
    exact Tuple.monotone_sort (fun i => congr IsArtinGaloisEqPred1428 Y i i) hij
  · intro i j hij
    exact abs_le_of_matrix_det_lem_8 hY hU artin_galois_exists_of_submodule_matrix_lem i j (ne_of_lt hij)
  · intro m
    obtain ⟨V, hV, h_step_hyp_33630⟩ := matrix_det_le_lem_34 h hY
    have hP : ∏ i, congr U Y i i ≤ C * (congr U Y).det := by
      rw [det_eq_of_matrix_lem_132 hU]
      exact (artin_galois_exists_of_submodule_matrix_lem V hV).trans h_step_hyp_33630
    have hsym : ∀ i j, congr U Y j i = congr U Y i j := by
      intro i j; rw [matrix_linear_eq_of_matrix_lem_14, matrix_linear_eq_of_matrix_lem_14, matrix_linear_eq_of_matrix_lem_1018 hY.1]
    have hnn : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ congr U Y *ᵥ x := by
      intro x
      have hcast : congr U Y = (U.map ((↑) : ℤ → ℝ))ᴴ * Y * U.map ((↑) : ℤ → ℝ) := by
        rw [congr, conjTranspose_eq_transpose_of_trivial]
      have := (hY.posSemidef.conjTranspose_mul_mul_same (U.map ((↑) : ℤ → ℝ))).dotProduct_mulVec_nonneg x
      rw [← hcast, star_trivial] at this
      exact this
    have diff_det_eq_of_matrix_lem_6 : 0 < (congr U Y).det := by rw [det_eq_of_matrix_lem_132 hU]; exact hY.det_pos
    exact sum_le_of_matrix_det_lem_8 C hsym hnn (matrix_linear_lt_of_matrix_det_lem hY hU) diff_det_eq_of_matrix_lem_6 hP m

end MatrixLinearNs1754.CoreArithmeticNs822
