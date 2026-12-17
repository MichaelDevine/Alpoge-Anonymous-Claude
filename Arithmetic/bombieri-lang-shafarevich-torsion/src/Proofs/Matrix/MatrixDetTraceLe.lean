module

public import Proofs.Matrix.MatrixDetRingHomEq6

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace AuxNs4386.AuxNs1531

open Matrix

theorem sum_le_of_matrix_det_lem_6 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (C : ℝ)
    (hsym : ∀ i j, Y j i = Y i j) (hnn : ∀ m : Fin g → ℝ, 0 ≤ m ⬝ᵥ Y *ᵥ m) (hdiag : ∀ i, 0 < Y i i)
    (aux_sym_6395 : 0 < Y.det) (hP : ∏ i, Y i i ≤ C * Y.det) (m : Fin g → ℝ) :
    1 / (C * ((g : ℝ) + 1) ^ g) * ∑ i, Y i i * m i ^ 2 ≤ m ⬝ᵥ Y *ᵥ m := by
  set s : Fin g → ℝ := fun i => Real.sqrt (Y i i) with hs
  have h_step_30092 : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (hdiag i)
  have hss : ∀ i, s i * s i = Y i i := fun i => Real.mul_self_sqrt (hdiag i).le
  set Z : Matrix (Fin g) (Fin g) ℝ := of fun i j => Y i j / (s i * s j) with aux_sym_5944
  have h_step_51894 : ∀ x : Fin g → ℝ, x ⬝ᵥ Z *ᵥ x = (fun i => x i / s i) ⬝ᵥ Y *ᵥ (fun i => x i / s i) := by
    intro x
    simp only [dotProduct, mulVec, aux_sym_5944, of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hi := (h_step_30092 i).ne'
    have hj := (h_step_30092 j).ne'
    field_simp
  have h_step_4945 : Z.IsHermitian := by
    refine IsHermitian.ext fun i j => ?_
    simp only [aux_sym_5944, of_apply, star_trivial]
    rw [hsym, mul_comm (s j)]
  have h_step_42254 : Z.PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg h_step_4945 fun x => by rw [star_trivial, h_step_51894]; exact hnn _
  have h_step_25759 : ∀ i, Z i i = 1 := fun i => by
    simp only [aux_sym_5944, of_apply, hss]; exact div_self (hdiag i).ne'
  have h_step_1431 : Z = diagonal (fun i => (s i)⁻¹) * Y * diagonal (fun i => (s i)⁻¹) := by
    ext i j
    simp only [aux_sym_5944, of_apply, mul_diagonal, diagonal_mul]
    have hi := (h_step_30092 i).ne'
    have hj := (h_step_30092 j).ne'
    field_simp
  have h_step_51622 : (∏ i, (s i)⁻¹) * (∏ i, (s i)⁻¹) * ∏ i, Y i i = 1 := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← hss i]
    have hi := (h_step_30092 i).ne'
    field_simp
  have h_step_49285 : Z.det * ∏ i, Y i i = Y.det := by
    rw [h_step_1431, det_mul, det_mul, det_diagonal]
    calc (∏ i, (s i)⁻¹) * Y.det * (∏ i, (s i)⁻¹) * ∏ i, Y i i
        = ((∏ i, (s i)⁻¹) * (∏ i, (s i)⁻¹) * ∏ i, Y i i) * Y.det := by ring
      _ = Y.det := by rw [h_step_51622, one_mul]
  have h_step_32236 : 0 ≤ Z.det := h_step_42254.det_nonneg
  have h_step_48370 : 1 ≤ C * Z.det := by
    have h1 : Y.det ≤ Z.det * (C * Y.det) := by
      calc Y.det = Z.det * ∏ i, Y i i := h_step_49285.symm
        _ ≤ Z.det * (C * Y.det) := mul_le_mul_of_nonneg_left hP h_step_32236
    have h2 : Y.det * 1 ≤ Y.det * (C * Z.det) := by nlinarith
    exact le_of_mul_le_mul_left h2 aux_sym_6395
  set μ := h_step_4945.eigenvalues with hμ
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => h_step_42254.eigenvalues_nonneg i
  have h_step_41246 : Z.det = ∏ i, μ i := by
    have := h_step_4945.det_eq_prod_eigenvalues
    simpa using this
  have h_step_54134 : ∑ i, μ i = g := by
    have aux_sym_6778 : Z.trace = ∑ i, μ i := by simpa using h_step_4945.trace_eq_sum_eigenvalues
    rw [← aux_sym_6778, trace]
    simp [h_step_25759]
  have h_step_793 : ∀ j, μ j ≤ (g : ℝ) + 1 := by
    intro j
    have := Finset.single_le_sum (f := μ) (fun k _ => hμ0 k) (Finset.mem_univ j)
    linarith
  have h_step_9145 : 0 < C := by
    have hp : 0 < ∏ i, Y i i := Finset.prod_pos fun i _ => hdiag i
    by_contra hc
    push_neg at hc
    nlinarith
  have h_step_4601 : ∀ i, 1 / (C * ((g : ℝ) + 1) ^ g) ≤ μ i := by
    intro i
    have h_step_12352 : ∏ j ∈ Finset.univ.erase i, μ j ≤ ((g : ℝ) + 1) ^ g := by
      calc ∏ j ∈ Finset.univ.erase i, μ j ≤ ∏ _j ∈ Finset.univ.erase i, ((g : ℝ) + 1) :=
            Finset.prod_le_prod₀ (fun j _ => hμ0 j) (fun j _ => h_step_793 j)
        _ = ((g : ℝ) + 1) ^ (Finset.univ.erase i).card := Finset.prod_const _
        _ ≤ ((g : ℝ) + 1) ^ g := by
            apply pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
            calc (Finset.univ.erase i).card ≤ Finset.univ.card := Finset.card_erase_le
              _ = g := by simp
    have hsplit : ∏ j, μ j = μ i * ∏ j ∈ Finset.univ.erase i, μ j :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have h_step_25605 : 0 < ((g : ℝ) + 1) ^ g := by positivity
    rw [div_le_iff₀ (mul_pos h_step_9145 h_step_25605)]
    have h1 : 1 ≤ C * (μ i * ∏ j ∈ Finset.univ.erase i, μ j) := by rw [← hsplit, ← h_step_41246]; exact h_step_48370
    have h2 : C * (μ i * ∏ j ∈ Finset.univ.erase i, μ j) ≤ C * (μ i * ((g : ℝ) + 1) ^ g) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_12352 (hμ0 i)) h_step_9145.le
    linarith
  have key := le_of_matrix_lem_22 h_step_4945 _ h_step_4601 (fun i => s i * m i)
  rw [h_step_51894] at key
  have e1 : (fun i => s i * m i / s i) = m := by
    funext i; have := (h_step_30092 i).ne'; field_simp
  have e2 : (fun i => s i * m i) ⬝ᵥ (fun i => s i * m i) = ∑ i, Y i i * m i ^ 2 := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hss i]; ring
  rw [e1, e2] at key
  exact key

theorem aux_lem_20400 (h : matrixDetDef_28) : AuxNs3460 := by
  intro g
  set C : ℝ := (((g : ℝ) + 1) * 2 ^ g) ^ g with hC
  refine ⟨1 / (C * ((g : ℝ) + 1) ^ g), by positivity, fun Y hY => ?_⟩
  obtain ⟨aux_sym_7338, h_step_23455, h_step_30143⟩ := aux_lem_249 hY
  set σ := Tuple.sort (fun i => congr aux_sym_7338 Y i i) with hσ
  set U := aux_sym_7338.submatrix id σ with h_step_6651
  have hU : IsUnit U.det := det_of_matrix_lem_13 h_step_23455 σ
  have aux_sym_2099 : ∀ V : Matrix (Fin g) (Fin g) ℤ, IsUnit V.det → matrixProdDef_5 U Y ≤ matrixProdDef_5 V Y := by
    intro V hV; rw [h_step_6651, aux_sym_7341]; exact h_step_30143 V hV
  refine ⟨U, hU, ?_, ?_, ?_⟩
  · intro i j hij
    rw [h_step_6651, eq_of_matrix_lem_186, eq_of_matrix_lem_186]
    exact Tuple.monotone_sort (fun i => congr aux_sym_7338 Y i i) hij
  · intro i j hij
    exact le_of_matrix_det_lem_32 hY hU aux_sym_2099 i j (ne_of_lt hij)
  · intro m
    obtain ⟨V, hV, h_step_29619⟩ := matrix_det_le_lem_20 h hY
    have hP : ∏ i, congr U Y i i ≤ C * (congr U Y).det := by
      rw [det_eq_of_matrix_lem_20 hU]
      exact (aux_sym_2099 V hV).trans h_step_29619
    have hsym : ∀ i j, congr U Y j i = congr U Y i j := by
      intro i j; rw [aux_sym_355, aux_sym_355, aux_sym_7949 hY.1]
    have hnn : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ congr U Y *ᵥ x := by
      intro x
      have hcast : congr U Y = (U.map ((↑) : ℤ → ℝ))ᴴ * Y * U.map ((↑) : ℤ → ℝ) := by
        rw [congr, conjTranspose_eq_transpose_of_trivial]
      have := (hY.posSemidef.conjTranspose_mul_mul_same (U.map ((↑) : ℤ → ℝ))).dotProduct_mulVec_nonneg x
      rw [← hcast, star_trivial] at this
      exact this
    have aux_sym_6395 : 0 < (congr U Y).det := by rw [det_eq_of_matrix_lem_20 hU]; exact hY.det_pos
    exact sum_le_of_matrix_det_lem_6 C hsym hnn (lt_of_matrix_det_lem hY hU) aux_sym_6395 hP m

end AuxNs4386.AuxNs1531
