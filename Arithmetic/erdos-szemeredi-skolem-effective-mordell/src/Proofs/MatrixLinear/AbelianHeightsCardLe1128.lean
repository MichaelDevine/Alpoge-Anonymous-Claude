module
public import Proofs.MatrixLinear.AbelianHeightsCardEq
public import Proofs.CombinatoricsGraph.AbelianHeightsMatrixCardNorm
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraph674
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private theorem card_le_lem_1128 (i : Fin g) :
    (1 : ℝ) / combinatoricsGraphDef_428 g ≤
      1 / (2 * (Fintype.card (Fin g)).factorial * Fintype.card (Fin g) * 2 ^ Fintype.card (Fin g)) := by
  have hg : 0 < g := i.pos
  have hn : g ≤ combinatoricsGraphDef_674 g + 1 := by
    unfold combinatoricsGraphDef_674
    have : 2 * g ≤ g * (g + 1) := by nlinarith
    omega
  have hle : 2 * g.factorial * g * 2 ^ g ≤ combinatoricsGraphDef_428 g := by
    unfold combinatoricsGraphDef_428
    gcongr
  rw [Fintype.card_fin]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast hle

theorem matrix_exp_norm_le_lem_6 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → CombinatoricsGraphNs476 g c M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs200 c τ →
        C * Real.exp (-K * matrixSumMatrixDef_2 τ / M ^ 2) ≤ ‖matrixDetMatrixDef_14 M τ‖ := by
  classical
  obtain ⟨K₀, hK₀, h_step_hyp_5872⟩ := matrix_exp_norm_le_lem_2 g hc
  refine ⟨g * K₀, by positivity, fun M h_lt_hyp_2154 hA => ?_⟩
  have hM₁ := (hA g le_rfl).1
  have hδ : (0 : ℝ) ≤ 1 / combinatoricsGraphDef_428 g := by positivity
  have h_le_hyp_13892 : 1 ≤ M := h_lt_hyp_2154
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast h_le_hyp_13892
  have h_ne_zero_hyp_806 : (M : ℂ) ≠ 0 := by exact_mod_cast h_lt_hyp_2154.ne'
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : Fin g → Fin g → ℤ, v = fun i => Pi.single i 1 := ⟨_, rfl⟩
  have hv1 : ∀ i j, |v i j| ≤ 1 := by
    intro i j
    simp only [core_arithmetic_eq_lem_15176, Pi.single_apply]
    split_ifs <;> simp
  have hmw : ∀ i j, matrixDef_272 {j} (fun k => (v i k : ℝ) / M) =
      (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ := by
    intro i j
    rw [core_arithmetic_eq_lem_15176]
    by_cases h : i = j
    · subst h
      simp [matrixDef_272]
    · simp [matrixDef_272, Matrix.one_apply_ne h, Pi.single_apply, Ne.symm h]
  choose l hl h_le_hyp_5990 using fun i : Fin g => sum_eq_of_matrix_norm_lem h_lt_hyp_2154 (v i)
  refine ⟨1 / 2 * ((M : ℝ)⁻¹) ^ g, by positivity, fun τ hτ => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin g → ℂ, θ = fun i => matrixDef_738 τ 0 fun k => (v i k : ℝ) / M := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin g) (Fin g) ℂ,
      P = Matrix.of fun i j => matrixDef_814 {j} M τ (fun k => (v i k : ℝ) / M) 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin g) (Fin g) ℂ,
      B = Matrix.of fun i j => P i j / (θ i * (M : ℂ)⁻¹) := ⟨_, rfl⟩
  have h_ne_zero_hyp_2022 : ∀ i, θ i ≠ 0 := fun i => by
    rw [hθ]
    exact Complex.exp_ne_zero _
  have core_arithmetic_exists_lem_828 : (M : ℂ)⁻¹ ≠ 0 := inv_ne_zero h_ne_zero_hyp_806
  have hBA : ∀ i j, ‖B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j‖ ≤ 1 / combinatoricsGraphDef_428 g := by
    intro i j
    have h := hM₁ τ hτ (v i) (hv1 i) {j} (by simp)
    rw [hmw] at h
    have he : B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j =
        (P i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ * θ i) / (θ i * (M : ℂ)⁻¹) := by
      rw [hB, Matrix.of_apply]
      field_simp [h_ne_zero_hyp_2022 i, core_arithmetic_exists_lem_828]
    have h_step_hyp_18116 : 1 / combinatoricsGraphDef_428 g / (M : ℝ) ^ 2 ≤ 1 / combinatoricsGraphDef_428 g * ‖(M : ℂ)⁻¹‖ := by
      rw [norm_inv, Complex.norm_natCast, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hδ (by positivity) (by nlinarith)
    have hpos : 0 < ‖θ i‖ * ‖(M : ℂ)⁻¹‖ := mul_pos (norm_pos_iff.mpr (h_ne_zero_hyp_2022 i)) (norm_pos_iff.mpr core_arithmetic_exists_lem_828)
    rw [he, norm_div, norm_mul, div_le_iff₀ hpos]
    calc ‖P i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ * θ i‖ ≤ 1 / combinatoricsGraphDef_428 g / (M : ℝ) ^ 2 * ‖θ i‖ := by
          rw [hP, Matrix.of_apply, hθ]
          exact h
      _ ≤ 1 / combinatoricsGraphDef_428 g * ‖(M : ℂ)⁻¹‖ * ‖θ i‖ := mul_le_mul_of_nonneg_right h_step_hyp_18116 (norm_nonneg _)
      _ = 1 / combinatoricsGraphDef_428 g * (‖θ i‖ * ‖(M : ℂ)⁻¹‖) := by ring
  have diff_det_eq_of_matrix_lem_6 : P.det = (∏ i, θ i) * ((∏ _j : Fin g, (M : ℂ)⁻¹) * B.det) := by
    have e1 : P = Matrix.of fun i j => θ i * (Matrix.of fun i j => (fun _ : Fin g => (M : ℂ)⁻¹) j * B i j) i j := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, hB, Matrix.of_apply]
      field_simp [h_ne_zero_hyp_2022 i, core_arithmetic_exists_lem_828]
    rw [e1, Matrix.det_mul_column, Matrix.det_mul_row]
  have hD : ∏ _j : Fin g, ‖(M : ℂ)⁻¹‖ = ((M : ℝ)⁻¹) ^ g := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_inv, Complex.norm_natCast]
  have hE : Real.exp (-(g * K₀) * matrixSumMatrixDef_2 τ / M ^ 2) ≤ ∏ i, ‖θ i‖ := by
    calc Real.exp (-(g * K₀) * matrixSumMatrixDef_2 τ / M ^ 2)
        = ∏ _i : Fin g, Real.exp (-K₀ * matrixSumMatrixDef_2 τ / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ ∏ i, ‖θ i‖ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => by
          rw [hθ]
          exact h_step_hyp_5872 M τ hτ (v i) (hv1 i)
  have hPl : P = Matrix.of fun i j => ∑ c, l i c * matrixDef_900 {j} M τ 0 c := by
    ext i j
    rw [hP, Matrix.of_apply, Matrix.of_apply, h_le_hyp_5990 i {j} τ hτ.1 0]
  have mvpoly_poly_ideal_exists_lem_42 : ‖P.det‖ ≤ ‖matrixDetMatrixDef_14 M τ‖ := by
    rw [hPl]
    exact Arithmetic2.PolynomialRingsNs260.matrix_det_norm_eq_lem_2 l hl fun c j => matrixDef_900 {j} M τ 0 c
  have h_norm_hyp_136 : ∀ i j, ‖B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j‖ ≤
      1 / (2 * (Fintype.card (Fin g)).factorial * Fintype.card (Fin g) * 2 ^ Fintype.card (Fin g)) :=
    fun i j => (hBA i j).trans (card_le_lem_1128 i)
  have h_step_hyp_16512 := Arithmetic2.PolynomialRingsNs260.det_norm_le_of_matrix_lem_6 1 B (fun i j => by
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.one_apply_ne h]) (by simp) h_norm_hyp_136
  rw [Matrix.det_one, norm_one] at h_step_hyp_16512
  refine le_trans ?_ mvpoly_poly_ideal_exists_lem_42
  rw [diff_det_eq_of_matrix_lem_6, norm_mul, norm_mul, norm_prod, norm_prod, hD]
  calc 1 / 2 * ((M : ℝ)⁻¹) ^ g * Real.exp (-(g * K₀) * matrixSumMatrixDef_2 τ / M ^ 2)
      = Real.exp (-(g * K₀) * matrixSumMatrixDef_2 τ / M ^ 2) * (((M : ℝ)⁻¹) ^ g * (1 / 2)) := by ring
    _ ≤ (∏ i, ‖θ i‖) * (((M : ℝ)⁻¹) ^ g * ‖B.det‖) :=
        mul_le_mul hE (mul_le_mul_of_nonneg_left h_step_hyp_16512 (by positivity)) (by positivity)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)


theorem exp_norm_exists_of_matrix_lem_2 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → CombinatoricsGraphNs476 g c (M / 2) → 2 ∣ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs200 c τ → ∀ s : CoreArithmeticNs3768 g M,
        ∃ a, IsMatrixLinearEqPred618 a s ∧ C * Real.exp (-K * matrixSumMatrixDef_2 τ / M ^ 2) ≤ ‖matrixDef_668 M τ a‖ := by
  classical
  obtain ⟨K₀, hK₀, h_step_hyp_5872⟩ := matrix_exp_norm_le_lem_2 g hc
  refine ⟨K₀, hK₀, fun M hM hA h2 => ⟨1 / 2, by norm_num, fun τ hτ s => ?_⟩⟩
  obtain ⟨N, rfl⟩ := h2
  have hR : IsMatrixNormAbsLePred2 g c N := by
    have h := (hA g le_rfl).2
    rwa [Nat.mul_div_cancel_left N two_pos] at h
  have h_le_hyp_1950 : 0 < N := by omega
  have val_fld_4070 : (0 : ℝ) < N := by exact_mod_cast h_le_hyp_1950
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : Fin g → ℕ, v = fun j => (s.1 j : ℕ) % 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin g → ℕ, e = fun j => (s.2 j : ℕ) % 2 := ⟨_, rfl⟩
  have matrix_linear_eq_lem_4296 : ∀ j, v j ≤ 1 := fun j => by rw [core_arithmetic_eq_lem_15176]; exact Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
  have matrix_linear_eq_lem_6442 : ∀ j, e j ≤ 1 := fun j => by rw [he]; exact Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
  let a : (Fin g → Fin N) → CoreArithmeticNs3768 g (2 * N) := fun b =>
    (fun j => ⟨v j, by have := matrix_linear_eq_lem_4296 j; omega⟩, fun j => ⟨e j + 2 * b j, by have := matrix_linear_eq_lem_6442 j; have := (b j).isLt; omega⟩)
  have coreArithmeticDef_1500 : ∀ b, IsMatrixLinearEqPred618 (a b) s := fun b j => by
    constructor
    · show v j % 2 = _
      rw [core_arithmetic_eq_lem_15176]
      exact Nat.mod_mod _ _
    · show (e j + 2 * (b j : ℕ)) % 2 = _
      rw [he]
      dsimp only
      omega
  obtain ⟨u, hu⟩ : ∃ u : Fin g → ℝ, u = fun j => ((v j : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin g → ℝ, r = fun j => ((e j : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) := ⟨_, rfl⟩
  have h_step_hyp_32366 : ∀ j, |(N : ℝ) * u j| ≤ 1 := fun j => by
    have h1 : ((v j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast matrix_linear_eq_lem_4296 j
    have h : (N : ℝ) * u j = (v j : ℝ) / 2 := by
      rw [hu]
      push_cast
      field_simp
    rw [h, abs_of_nonneg (by positivity)]
    linarith
  have hdom := hR τ hτ u r h_step_hyp_32366
  have h_abs_hyp_36 : Real.exp (-K₀ * matrixSumMatrixDef_2 τ / ((2 * N : ℕ) : ℝ) ^ 2) ≤ ‖matrixDef_738 τ 0 u‖ := by
    have h := h_step_hyp_5872 (2 * N) τ hτ (fun j => (v j : ℤ)) fun j => by
      have := matrix_linear_eq_lem_4296 j
      rw [abs_le]
      constructor <;> omega
    have hu' : (fun j => (((v j : ℤ) : ℝ)) / ((2 * N : ℕ) : ℝ)) = u := by
      rw [hu]
      funext j
      simp
    rwa [hu'] at h
  have h_step_hyp_32730 : ∀ b : Fin g → Fin N, matrixSumMatrixDef_30 0 τ u (fun j => (r j : ℂ) + ((b j : ℕ) : ℂ) / N) =
      matrixDef_668 (2 * N) τ (a b) := fun b => by
    rw [matrixDef_668, combinatorics_graph_eq_of_matrix_lem_98, matrixDef_900]
    congr 1
    funext j
    show (r j : ℂ) + ((b j : ℕ) : ℂ) / N = (0 : Fin g → ℂ) j + (((e j + 2 * (b j : ℕ) : ℕ)) : ℂ) / ((2 * N : ℕ) : ℂ)
    rw [hr, Pi.zero_apply, zero_add]
    push_cast
    field_simp
  have hnorm : ∀ b : Fin g → Fin N,
      ‖exp (-(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / N))‖ = 1 := fun b => by
    have h : -(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / N) =
        ((-(2 * Real.pi * ∑ j, u j * ((b j : ℕ) : ℝ) / N) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [h, norm_exp_ofReal_mul_I]
  have h_sum_hyp_46 : ‖matrixDef_814 0 N τ u fun j => (r j : ℂ)‖ ≤
      ((N : ℝ) ^ g)⁻¹ * ∑ b : Fin g → Fin N, ‖matrixDef_668 (2 * N) τ (a b)‖ := by
    rw [sum_eq_of_matrix_lem_14 0 h_le_hyp_1950 hτ.1, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)) (by positivity)
    rw [norm_mul, hnorm b, one_mul, h_step_hyp_32730 b]
  have hsum : ∑ _b : Fin g → Fin N, ‖matrixDef_814 0 N τ u fun j => (r j : ℂ)‖ ≤
      ∑ b : Fin g → Fin N, ‖matrixDef_668 (2 * N) τ (a b)‖ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact (le_inv_mul_iff₀ (by positivity)).mp h_sum_hyp_46
  obtain ⟨b, -, hb⟩ := Finset.exists_le_of_sum_le ⟨fun _ => ⟨0, h_le_hyp_1950⟩, Finset.mem_univ _⟩ hsum
  refine ⟨a b, coreArithmeticDef_1500 b, ?_⟩
  calc 1 / 2 * Real.exp (-K₀ * matrixSumMatrixDef_2 τ / ((2 * N : ℕ) : ℝ) ^ 2) ≤ 1 / 2 * ‖matrixDef_738 τ 0 u‖ :=
        mul_le_mul_of_nonneg_left h_abs_hyp_36 (by norm_num)
    _ ≤ ‖matrixDef_814 0 N τ u fun j => (r j : ℂ)‖ := by linarith
    _ ≤ ‖matrixDef_668 (2 * N) τ (a b)‖ := hb


theorem matrix_exp_norm_le_lem_10 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs200 c τ →
        C * Real.exp (-K * matrixSumMatrixDef_2 τ / M ^ 2) ≤ ‖matrixDetMatrixDef_14 M τ‖ := by
  obtain ⟨K, hK, h⟩ := matrix_exp_norm_le_lem_6 g hc
  obtain ⟨M₀, h_step_hyp_8892⟩ := core_arithmetic_le_lem_4414 g hc
  exact ⟨max M₀ 1, K, hK, fun M hM =>
    h M (le_trans (le_max_right _ _) hM) (h_step_hyp_8892 M (le_trans (le_max_left _ _) hM))⟩

theorem exp_norm_exists_of_matrix_lem (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → 2 ∣ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs200 c τ → ∀ s : CoreArithmeticNs3768 g M,
        ∃ a, IsMatrixLinearEqPred618 a s ∧ C * Real.exp (-K * matrixSumMatrixDef_2 τ / M ^ 2) ≤ ‖matrixDef_668 M τ a‖ := by
  obtain ⟨K, hK, h⟩ := exp_norm_exists_of_matrix_lem_2 g hc
  obtain ⟨M₀, h_step_hyp_8892⟩ := core_arithmetic_le_lem_4414 g hc
  exact ⟨2 * M₀ + 2, K, hK, fun M hM h2 => h M (by omega) (h_step_hyp_8892 _ (by omega)) h2⟩

end Arithmetic2.AbelianHeights
