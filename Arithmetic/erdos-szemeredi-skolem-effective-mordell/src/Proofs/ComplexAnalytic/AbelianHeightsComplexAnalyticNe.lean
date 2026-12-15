module
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphNe
public import Proofs.CombinatoricsGraph.AbelianHeightsNormProdEq
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart3

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

theorem complex_analytic_ne_zero_of_matrix_lem_4 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) (a : Fin g → ℝ)
    (z : Fin g → ℂ) : ∃ α β : Fin g → Fin 2,
      matrixSumMatrixDef_30 0 τ (fun j => a j + ((α j : ℕ) : ℝ) / 2) (fun j => z j + ((β j : ℕ) : ℂ) / 2) ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  set b : Fin g → ℝ := fun j => 2 * a j with hb
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ w : Fin g → ℂ,
      matrixSumMatrixDef_30 0 τ b (fun j => 2 * z j - 3 * w j) * matrixSumMatrixDef_30 0 τ 0 w ^ 3 = 0 := by
    intro w
    have hR := combinatorics_graph_prop_of_matrix_sum_lem_8 hτ ![b, 0, 0, 0] ![fun j => 2 * z j - 3 * w j, w, w, w]
    have witt_subspace_eq_zero_lem_174 : ∀ α β : Fin g → Fin 2,
        matrixDef_304 0 τ (sumDef_470 ![b, 0, 0, 0] α)
          (sumDef_56 ![fun j => 2 * z j - 3 * w j, w, w, w] β) = 0 := by
      intro α β
      refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
      have h1 : sumDef_470 ![b, 0, 0, 0] α 0 = fun j => a j + ((α j : ℕ) : ℝ) / 2 := by
        funext j
        simp [sumDef_470, matrixDef_762, Fin.sum_univ_four, hb]
      have h2 : sumDef_56 ![fun j => 2 * z j - 3 * w j, w, w, w] β 0 =
          fun j => z j + ((β j : ℕ) : ℂ) / 2 := by
        funext j
        simp [sumDef_56, matrixDef_762, Fin.sum_univ_four]
        ring
      simp only [Pi.zero_apply]
      rw [h1, h2]
      exact hcon α β
    simp only [witt_subspace_eq_zero_lem_174, mul_zero, Finset.sum_const_zero] at hR
    rw [matrixDef_304, Fin.prod_univ_four] at hR
    rw [← hR]
    change _ = matrixSumMatrixDef_30 0 τ b (fun j => 2 * z j - 3 * w j) * matrixSumMatrixDef_30 0 τ 0 w *
      matrixSumMatrixDef_30 0 τ 0 w * matrixSumMatrixDef_30 0 τ 0 w
    ring
  obtain ⟨w₁, hw₁⟩ := combinatorics_graph_ne_zero_of_matrix_lem_2 hτ
  set zp : Fin g → ℂ := w₁ - τ *ᵥ fun j => (b j : ℂ) with h_norm_lt_hyp_2
  have h_ne_zero_hyp_1174 : matrixSumMatrixDef_30 0 τ b zp ≠ 0 := by
    have h := combinatorics_graph_eq_of_matrix_lem_50 hτ.1 0 b zp
    rw [zero_add, h_norm_lt_hyp_2, sub_add_cancel] at h
    rw [h_norm_lt_hyp_2, h]
    exact mul_ne_zero (Complex.exp_ne_zero _) hw₁
  set w₀ : Fin g → ℂ := fun j => (2 * z j - zp j) / 3 with hw₀
  set u : Fin g → ℂ := w₁ - w₀ with hu
  set v : Fin g → ℂ := fun j => -3 * u j with core_arithmetic_eq_lem_15176
  have h_step_hyp_24144 : ∀ t : ℂ, (fun j => 2 * z j - 3 * (w₀ + t • u) j) = zp + t • v := by
    intro t
    funext j
    simp only [hw₀, core_arithmetic_eq_lem_15176, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hf : AnalyticOnNhd ℂ (fun t : ℂ => matrixSumMatrixDef_30 0 τ b (zp + t • v)) Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr fun t =>
      (has_deriv_sum_eq_of_matrix_lem_4 0 hτ b zp v t).differentiableAt
  have hh : AnalyticOnNhd ℂ (fun t : ℂ => matrixSumMatrixDef_30 0 τ 0 (w₀ + t • u) ^ 3) Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr fun t =>
      ((has_deriv_sum_eq_of_matrix_lem_4 0 hτ 0 w₀ u t).differentiableAt).pow 3
  have hfh : ∀ t ∈ (Set.univ : Set ℂ),
      matrixSumMatrixDef_30 0 τ b (zp + t • v) * matrixSumMatrixDef_30 0 τ 0 (w₀ + t • u) ^ 3 = 0 := by
    intro t _
    rw [← h_step_hyp_24144 t]
    exact mvpoly_poly_tot_deg_le_lem_206 _
  rcases hf.eq_zero_or_eq_zero_of_mul_eq_zero hh hfh isPreconnected_univ with h | h
  · have h0 := h 0 (Set.mem_univ _)
    rw [zero_smul, add_zero] at h0
    exact h_ne_zero_hyp_1174 h0
  · have h1 := h 1 (Set.mem_univ _)
    rw [one_smul, hu, add_sub_cancel] at h1
    exact hw₁ (pow_eq_zero_iff (by norm_num) |>.mp h1)

theorem complex_analytic_ne_zero_of_matrix_lem {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) : ∃ σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M,
      CombinatoricsGraphNs862 σ ∧ prodMatrixDef_2 M τ σ ≠ 0 := by
  obtain ⟨N, rfl⟩ := h4
  have hN : 0 < N := by omega
  have hex : ∀ s : CoreArithmeticNs3768 g 2, ∃ α β : Fin g → Fin 2,
      matrixSumMatrixDef_30 0 τ (fun j => ((s.1 j : ℕ) : ℝ) / 4 + ((α j : ℕ) : ℝ) / 2)
        (fun j => ((s.2 j : ℕ) : ℂ) / 4 + ((β j : ℕ) : ℂ) / 2) ≠ 0 :=
    fun s => complex_analytic_ne_zero_of_matrix_lem_4 hτ (fun j => ((s.1 j : ℕ) : ℝ) / 4)
      (fun j => ((s.2 j : ℕ) : ℂ) / 4)
  choose α β hαβ using hex
  have hlt : ∀ x y : Fin 2, (x : ℕ) * N + (y : ℕ) * (2 * N) < 4 * N := by
    intro x y
    have hx : (x : ℕ) ≤ 1 := by omega
    have hy : (y : ℕ) ≤ 1 := by omega
    nlinarith
  have absDef_164 : ∀ x y : Fin 2, ((x : ℕ) * N + (y : ℕ) * (2 * N)) % (4 * N / 2) = (x : ℕ) * (4 * N / 4) := by
    intro x y
    have hx : (x : ℕ) ≤ 1 := by omega
    rw [show 4 * N / 2 = 2 * N by omega, show 4 * N / 4 = N by omega, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by nlinarith)
  have h_le_hyp_11796 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h_ne_zero_hyp_828 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨fun s => (fun j => ⟨(s.1 j : ℕ) * N + (α s j : ℕ) * (2 * N), hlt _ _⟩,
    fun j => ⟨(s.2 j : ℕ) * N + (β s j : ℕ) * (2 * N), hlt _ _⟩), fun s j => ⟨absDef_164 _ _, absDef_164 _ _⟩, ?_⟩
  rw [prodMatrixDef_2, Finset.prod_ne_zero_iff]
  intro s _
  rw [matrixDef_668, combinatorics_graph_eq_of_matrix_lem_98, matrixDef_900]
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

end Arithmetic2.AbelianHeights
