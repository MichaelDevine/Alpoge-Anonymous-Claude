module
public import Proofs.CombinatoricsGraph.AbelianHeightsSumEqMatrix
public import Proofs.CombinatoricsGraph.AbelianHeightsSumEqMatrixPart2
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart3
public import Proofs.CombinatoricsGraph.PolynomialRingsNs260MatrixDetNorm
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraph674
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma combinatorics_graph_eq_lem_480 (a b : Fin g) (u : Fin g → ℝ) :
    matrixDef_272 {a, b} u = (u a : ℂ) * u b := by
  simp only [matrixDef_272, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]

theorem matrix_exp_norm_le_lem_8 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → CombinatoricsGraphNs476 g c M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs200 c τ →
        C * Real.exp (-K * matrixSumMatrixDef_2 τ / M ^ 2) ≤ ‖matrixDetMatrixDef_8 M τ‖ := by
  classical
  obtain ⟨v, core_arithmetic_eq_lem_15176, hA⟩ := Arithmetic2.PolynomialRingsNs260.matrix_det_abs_ne_zero_lem g
  obtain ⟨A, h_step_hyp_60346⟩ : ∃ A : Matrix (Option (matrixDef_580 g)) (Option (matrixDef_580 g)) ℂ,
      A = Matrix.of fun s t => t.elim (1 : ℂ) fun p => (v s p.1.1 : ℂ) * v s p.1.2 := ⟨_, rfl⟩
  rw [← h_step_hyp_60346] at hA
  have hA1 : ∀ s t, ‖A s t‖ ≤ 1 := by
    intro s t
    have hv1 : ∀ j, ‖(v s j : ℂ)‖ ≤ 1 := fun j => by
      rw [Complex.norm_intCast]
      exact_mod_cast core_arithmetic_eq_lem_15176 s j
    cases t with
    | none => simp [h_step_hyp_60346]
    | some p =>
      rw [h_step_hyp_60346, Matrix.of_apply, Option.elim_some, norm_mul]
      exact (mul_le_mul (hv1 _) (hv1 _) (norm_nonneg _) zero_le_one).trans (mul_one 1).le
  have h_det_ne_zero_hyp_20 : 1 ≤ ‖A.det‖ := by
    obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : Matrix (Option (matrixDef_580 g)) (Option (matrixDef_580 g)) ℤ,
        Z = Matrix.of fun s t => t.elim (1 : ℤ) fun p => v s p.1.1 * v s p.1.2 := ⟨_, rfl⟩
    have h_card_le_hyp_46 : A.det = (Z.det : ℂ) := by
      rw [Int.cast_det]
      congr 1
      ext s t
      cases t <;> simp [h_step_hyp_60346, IsConvexMeasureExistsPred82]
    have h_diff_hyp : Z.det ≠ 0 := fun h => hA (by rw [h_card_le_hyp_46, h, Int.cast_zero])
    rw [h_card_le_hyp_46, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs h_diff_hyp
  set δ : ℝ := 1 / combinatoricsGraphDef_428 g with h_step_hyp_59250
  have hδ : 0 < δ := by
    have := combinatorics_graph_le_lem_2850 g
    positivity
  have h_mvpoly_poly_ne_zero_hyp_20 : ∀ B : Matrix (Option (matrixDef_580 g)) (Option (matrixDef_580 g)) ℂ,
      (∀ i j, ‖B i j - A i j‖ ≤ δ) → ‖A.det‖ / 2 ≤ ‖B.det‖ := by
    intro B hB
    refine Arithmetic2.PolynomialRingsNs260.det_norm_le_of_matrix_lem_6 A B hA1 h_det_ne_zero_hyp_20 fun i j => ?_
    have h := hB i j
    rw [h_step_hyp_59250, combinatoricsGraphDef_428, ← card_eq_lem_348] at h
    push_cast at h ⊢
    exact h
  obtain ⟨K₀, hK₀, h_step_hyp_5872⟩ := matrix_exp_norm_le_lem_2 g hc
  refine ⟨Fintype.card (Option (matrixDef_580 g)) * K₀, by positivity, fun M h_lt_hyp_2154 hG => ?_⟩
  have hM₁ := (hG g le_rfl).1
  have h_le_hyp_13892 : 1 ≤ M := h_lt_hyp_2154
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast h_le_hyp_13892
  have h_ne_zero_hyp_806 : (M : ℂ) ≠ 0 := by exact_mod_cast h_lt_hyp_2154.ne'
  obtain ⟨w, hw⟩ : ∃ w : Option (matrixDef_580 g) → Multiset (Fin g),
      w = fun t => t.elim 0 fun p => {p.1.1, p.1.2} := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Option (matrixDef_580 g) → ℂ,
      d = fun t => t.elim 1 fun _ => ((M : ℂ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have core_arithmetic_exists_lem_828 : ∀ t, d t ≠ 0 := by
    intro t
    cases t <;> simp [hd, h_ne_zero_hyp_806]
  have hnd : ∀ t, ‖d t‖ = t.elim 1 fun _ => ((M : ℝ) ^ 2)⁻¹ := by
    intro t
    cases t <;> simp [hd]
  have hmw : ∀ s t, matrixDef_272 (w t) (fun j => (v s j : ℝ) / M) = A s t * d t := by
    intro s t
    cases t with
    | none => simp [hw, hd, h_step_hyp_60346, matrixDef_272]
    | some p =>
      simp only [hw, hd, h_step_hyp_60346, Option.elim, combinatorics_graph_eq_lem_480, Matrix.of_apply]
      push_cast
      ring
  have hcard : ∀ t, (w t).card ≤ 2 := by
    intro t
    cases t <;> simp [hw]
  choose l hl h_le_hyp_5990 using fun s : Option (matrixDef_580 g) =>
    Arithmetic2.AbelianHeights.sum_eq_of_matrix_norm_lem h_lt_hyp_2154 (v s)
  have h_ne_zero_hyp_1938 : 0 < ‖A.det‖ := norm_pos_iff.mpr hA
  refine ⟨‖A.det‖ / 2 * ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (matrixDef_580 g), by positivity,
    fun τ hτ => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Option (matrixDef_580 g) → ℂ,
      θ = fun s => matrixDef_738 τ 0 fun j => (v s j : ℝ) / M := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Option (matrixDef_580 g)) (Option (matrixDef_580 g)) ℂ,
      P = Matrix.of fun s t => matrixDef_814 (w t) M τ (fun j => (v s j : ℝ) / M) 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Option (matrixDef_580 g)) (Option (matrixDef_580 g)) ℂ,
      B = Matrix.of fun s t => P s t / (θ s * d t) := ⟨_, rfl⟩
  have h_ne_zero_hyp_2022 : ∀ s, θ s ≠ 0 := fun s => by
    rw [hθ]
    exact Complex.exp_ne_zero _
  have hBA : ∀ s t, ‖B s t - A s t‖ ≤ δ := by
    intro s t
    have h := hM₁ τ hτ (v s) (core_arithmetic_eq_lem_15176 s) (w t) (hcard t)
    rw [hmw] at h
    have he : B s t - A s t = (P s t - A s t * d t * θ s) / (θ s * d t) := by
      rw [hB, Matrix.of_apply]
      field_simp [h_ne_zero_hyp_2022 s, core_arithmetic_exists_lem_828 t]
    have h_step_hyp_18116 : δ / (M : ℝ) ^ 2 ≤ δ * ‖d t‖ := by
      rw [hnd]
      cases t with
      | none =>
        simpa using div_le_self hδ.le (one_le_pow₀ hMr)
      | some p => simp [div_eq_mul_inv]
    have hpos : 0 < ‖θ s‖ * ‖d t‖ := mul_pos (norm_pos_iff.mpr (h_ne_zero_hyp_2022 s)) (norm_pos_iff.mpr (core_arithmetic_exists_lem_828 t))
    rw [he, norm_div, norm_mul, div_le_iff₀ hpos]
    calc ‖P s t - A s t * d t * θ s‖ ≤ δ / (M : ℝ) ^ 2 * ‖θ s‖ := by
          rw [hP, Matrix.of_apply, hθ]
          exact h
      _ ≤ δ * ‖d t‖ * ‖θ s‖ := mul_le_mul_of_nonneg_right h_step_hyp_18116 (norm_nonneg _)
      _ = δ * (‖θ s‖ * ‖d t‖) := by ring
  have diff_det_eq_of_matrix_lem_6 : P.det = (∏ s, θ s) * ((∏ t, d t) * B.det) := by
    have e1 : P = Matrix.of fun s t => θ s * (Matrix.of fun s t => d t * B s t) s t := by
      ext s t
      rw [Matrix.of_apply, Matrix.of_apply, hB, Matrix.of_apply]
      field_simp [h_ne_zero_hyp_2022 s, core_arithmetic_exists_lem_828 t]
    rw [e1, Matrix.det_mul_column, Matrix.det_mul_row]
  have hD : ∏ t, ‖d t‖ = ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (matrixDef_580 g) := by
    rw [Fintype.prod_option]
    simp [hnd]
  have hE : Real.exp (-(Fintype.card (Option (matrixDef_580 g)) * K₀) * matrixSumMatrixDef_2 τ / M ^ 2) ≤
      ∏ s, ‖θ s‖ := by
    calc Real.exp (-(Fintype.card (Option (matrixDef_580 g)) * K₀) * matrixSumMatrixDef_2 τ / M ^ 2)
        = ∏ _s : Option (matrixDef_580 g), Real.exp (-K₀ * matrixSumMatrixDef_2 τ / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ ∏ s, ‖θ s‖ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun s _ => by
          rw [hθ]
          exact h_step_hyp_5872 M τ hτ (v s) (core_arithmetic_eq_lem_15176 s)
  have hPl : P = Matrix.of fun s t => ∑ c, l s c *
      t.elim (matrixDef_668 M τ c) fun p => matrixDef_464 M τ c p := by
    ext s t
    rw [hP, Matrix.of_apply, Matrix.of_apply, h_le_hyp_5990 s (w t) τ hτ.1 0]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    cases t with
    | none =>
      rw [hw]
      exact (combinatorics_graph_eq_of_matrix_lem_98 M τ 0 c).symm
    | some p =>
      rw [hw]
      exact (combinatorics_graph_eq_of_matrix_lem_6 M hτ.1 c p).symm
  have mvpoly_poly_ideal_exists_lem_42 : ‖P.det‖ ≤ ‖matrixDetMatrixDef_8 M τ‖ := by
    rw [hPl]
    exact Arithmetic2.PolynomialRingsNs260.matrix_det_norm_eq_lem_2 l hl fun c t => t.elim (matrixDef_668 M τ c) fun p =>
      matrixDef_464 M τ c p
  refine le_trans ?_ mvpoly_poly_ideal_exists_lem_42
  rw [diff_det_eq_of_matrix_lem_6, norm_mul, norm_mul, norm_prod, norm_prod, hD]
  calc ‖A.det‖ / 2 * ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (matrixDef_580 g) *
        Real.exp (-(Fintype.card (Option (matrixDef_580 g)) * K₀) * matrixSumMatrixDef_2 τ / M ^ 2)
      = Real.exp (-(Fintype.card (Option (matrixDef_580 g)) * K₀) * matrixSumMatrixDef_2 τ / M ^ 2) *
          (((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (matrixDef_580 g) * (‖A.det‖ / 2)) := by ring
    _ ≤ (∏ s, ‖θ s‖) * (((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (matrixDef_580 g) * ‖B.det‖) :=
        mul_le_mul hE (mul_le_mul_of_nonneg_left (h_mvpoly_poly_ne_zero_hyp_20 B hBA) (by positivity)) (by positivity)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)

theorem matrix_exp_norm_le_lem_4 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs200 c τ →
        C * Real.exp (-K * matrixSumMatrixDef_2 τ / M ^ 2) ≤ ‖matrixDetMatrixDef_8 M τ‖ := by
  obtain ⟨K, hK, hKM⟩ := matrix_exp_norm_le_lem_8 g hc
  obtain ⟨M₀, h_step_hyp_8892⟩ := core_arithmetic_le_lem_4414 g hc
  exact ⟨max M₀ 1, K, hK, fun M hM =>
    hKM M (le_trans (le_max_right _ _) hM) (h_step_hyp_8892 M (le_trans (le_max_left _ _) hM))⟩

end Arithmetic2.AbelianHeights
