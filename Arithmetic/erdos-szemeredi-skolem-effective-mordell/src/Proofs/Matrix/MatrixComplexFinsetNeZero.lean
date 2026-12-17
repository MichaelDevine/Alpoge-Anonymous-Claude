module
public import Proofs.Matrix.MatrixComplexTendstoNeZero
public import Proofs.Matrix.MatrixComplexNorm8
public import Proofs.Matrix.MatrixComplexDerivEq

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

theorem complex_ne_zero_of_matrix_lem_12 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) (a : Fin g → ℝ)
    (z : Fin g → ℂ) : ∃ α β : Fin g → Fin 2,
      matrixComplexMultisetDef_5 0 τ (fun j => a j + ((α j : ℕ) : ℝ) / 2) (fun j => z j + ((β j : ℕ) : ℂ) / 2) ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  set b : Fin g → ℝ := fun j => 2 * a j with hb
  have aux_sym_8200 : ∀ w : Fin g → ℂ,
      matrixComplexMultisetDef_5 0 τ b (fun j => 2 * z j - 3 * w j) * matrixComplexMultisetDef_5 0 τ 0 w ^ 3 = 0 := by
    intro w
    have hR := sum_eq_of_matrix_complex_lem_34 hτ ![b, 0, 0, 0] ![fun j => 2 * z j - 3 * w j, w, w, w]
    have aux_sym_6647 : ∀ α β : Fin g → Fin 2,
        matrixComplexMultisetDef 0 τ (sumDef_167 ![b, 0, 0, 0] α)
          (complexSumDef_6 ![fun j => 2 * z j - 3 * w j, w, w, w] β) = 0 := by
      intro α β
      refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
      have h1 : sumDef_167 ![b, 0, 0, 0] α 0 = fun j => a j + ((α j : ℕ) : ℝ) / 2 := by
        funext j
        simp [sumDef_167, matrixDef_286, Fin.sum_univ_four, hb]
      have h2 : complexSumDef_6 ![fun j => 2 * z j - 3 * w j, w, w, w] β 0 =
          fun j => z j + ((β j : ℕ) : ℂ) / 2 := by
        funext j
        simp [complexSumDef_6, matrixDef_286, Fin.sum_univ_four]
        ring
      simp only [Pi.zero_apply]
      rw [h1, h2]
      exact hcon α β
    simp only [aux_sym_6647, mul_zero, Finset.sum_const_zero] at hR
    rw [matrixComplexMultisetDef, Fin.prod_univ_four] at hR
    rw [← hR]
    change _ = matrixComplexMultisetDef_5 0 τ b (fun j => 2 * z j - 3 * w j) * matrixComplexMultisetDef_5 0 τ 0 w *
      matrixComplexMultisetDef_5 0 τ 0 w * matrixComplexMultisetDef_5 0 τ 0 w
    ring
  obtain ⟨w₁, hw₁⟩ := complex_ne_zero_of_matrix_lem_5 hτ
  set zp : Fin g → ℂ := w₁ - τ *ᵥ fun j => (b j : ℂ) with h_step_2415
  have h_step_32473 : matrixComplexMultisetDef_5 0 τ b zp ≠ 0 := by
    have h := complex_eq_of_matrix_lem_45 hτ.1 0 b zp
    rw [zero_add, h_step_2415, sub_add_cancel] at h
    rw [h_step_2415, h]
    exact mul_ne_zero (Complex.exp_ne_zero _) hw₁
  set w₀ : Fin g → ℂ := fun j => (2 * z j - zp j) / 3 with hw₀
  set u : Fin g → ℂ := w₁ - w₀ with hu
  set v : Fin g → ℂ := fun j => -3 * u j with aux_sym_6589
  have h_step_21392 : ∀ t : ℂ, (fun j => 2 * z j - 3 * (w₀ + t • u) j) = zp + t • v := by
    intro t
    funext j
    simp only [hw₀, aux_sym_6589, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hf : AnalyticOnNhd ℂ (fun t : ℂ => matrixComplexMultisetDef_5 0 τ b (zp + t • v)) Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr fun t =>
      (complex_deriv_of_matrix_lem_17 0 hτ b zp v t).differentiableAt
  have hh : AnalyticOnNhd ℂ (fun t : ℂ => matrixComplexMultisetDef_5 0 τ 0 (w₀ + t • u) ^ 3) Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr fun t =>
      ((complex_deriv_of_matrix_lem_17 0 hτ 0 w₀ u t).differentiableAt).pow 3
  have hfh : ∀ t ∈ (Set.univ : Set ℂ),
      matrixComplexMultisetDef_5 0 τ b (zp + t • v) * matrixComplexMultisetDef_5 0 τ 0 (w₀ + t • u) ^ 3 = 0 := by
    intro t _
    rw [← h_step_21392 t]
    exact aux_sym_8200 _
  rcases hf.eq_zero_or_eq_zero_of_mul_eq_zero hh hfh isPreconnected_univ with h | h
  · have h0 := h 0 (Set.mem_univ _)
    rw [zero_smul, add_zero] at h0
    exact h_step_32473 h0
  · have h1 := h 1 (Set.mem_univ _)
    rw [one_smul, hu, add_sub_cancel] at h1
    exact hw₁ (pow_eq_zero_iff (by norm_num) |>.mp h1)

theorem ne_zero_of_matrix_complex_lem_2 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) : ∃ σ : aux_sym_10374 g 2 → aux_sym_10374 g M,
      AuxNs5505 σ ∧ matrixComplexProdDef_3 M τ σ ≠ 0 := by
  obtain ⟨N, rfl⟩ := h4
  have hN : 0 < N := by omega
  have hex : ∀ s : aux_sym_10374 g 2, ∃ α β : Fin g → Fin 2,
      matrixComplexMultisetDef_5 0 τ (fun j => ((s.1 j : ℕ) : ℝ) / 4 + ((α j : ℕ) : ℝ) / 2)
        (fun j => ((s.2 j : ℕ) : ℂ) / 4 + ((β j : ℕ) : ℂ) / 2) ≠ 0 :=
    fun s => complex_ne_zero_of_matrix_lem_12 hτ (fun j => ((s.1 j : ℕ) : ℝ) / 4)
      (fun j => ((s.2 j : ℕ) : ℂ) / 4)
  choose α β hαβ using hex
  have hlt : ∀ x y : Fin 2, (x : ℕ) * N + (y : ℕ) * (2 * N) < 4 * N := by
    intro x y
    have hx : (x : ℕ) ≤ 1 := by omega
    have hy : (y : ℕ) ≤ 1 := by omega
    nlinarith
  have aux_sym_3024 : ∀ x y : Fin 2, ((x : ℕ) * N + (y : ℕ) * (2 * N)) % (4 * N / 2) = (x : ℕ) * (4 * N / 4) := by
    intro x y
    have hx : (x : ℕ) ≤ 1 := by omega
    rw [show 4 * N / 2 = 2 * N by omega, show 4 * N / 4 = N by omega, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by nlinarith)
  have h_step_42370 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h_step_23429 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨fun s => (fun j => ⟨(s.1 j : ℕ) * N + (α s j : ℕ) * (2 * N), hlt _ _⟩,
    fun j => ⟨(s.2 j : ℕ) * N + (β s j : ℕ) * (2 * N), hlt _ _⟩), fun s j => ⟨aux_sym_3024 _ _, aux_sym_3024 _ _⟩, ?_⟩
  rw [matrixComplexProdDef_3, Finset.prod_ne_zero_iff]
  intro s _
  rw [matrixComplexDef_138, eq_of_matrix_complex_lem_196, matrixComplexMultisetDef_6]
  convert hαβ s using 2
  · funext j
    push_cast
    field_simp
    ring
  · funext j
    simp only [Pi.zero_apply, zero_add]
    push_cast
    field_simp
    ring

end aux_sym_5167.aux_sym_6953
