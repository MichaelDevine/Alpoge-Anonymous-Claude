module
public import Proofs.Matrix.MatrixComplexNorm7
public import Proofs.Matrix.MatrixComplexNormEq6
public import Proofs.Matrix.MatrixComplexDerivEq
public import Proofs.Matrix.MatrixDetComplexLe6
public import Proofs.Matrix.MatrixComplexNorm11
public import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private lemma complex_eq_lem_82 (a b : Fin g) (u : Fin g → ℝ) :
    auxDef_3497 {a, b} u = (u a : ℂ) * u b := by
  simp only [auxDef_3497, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]

theorem matrix_complex_le_lem_22 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → AuxNs3072 g c M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ →
        C * Real.exp (-K * matrixComplexSumDef_3 τ / M ^ 2) ≤ ‖auxDef_8630 M τ‖ := by
  classical
  obtain ⟨v, aux_sym_6589, hA⟩ := aux_sym_5167.AuxStruct51.matrix_det_ne_zero_lem_9 g
  obtain ⟨A, h_step_53407⟩ : ∃ A : Matrix (Option (auxDef_8359 g)) (Option (auxDef_8359 g)) ℂ,
      A = Matrix.of fun s t => t.elim (1 : ℂ) fun p => (v s p.1.1 : ℂ) * v s p.1.2 := ⟨_, rfl⟩
  rw [← h_step_53407] at hA
  have hA1 : ∀ s t, ‖A s t‖ ≤ 1 := by
    intro s t
    have hv1 : ∀ j, ‖(v s j : ℂ)‖ ≤ 1 := fun j => by
      rw [Complex.norm_intCast]
      exact_mod_cast aux_sym_6589 s j
    cases t with
    | none => simp [h_step_53407]
    | some p =>
      rw [h_step_53407, Matrix.of_apply, Option.elim_some, norm_mul]
      exact (mul_le_mul (hv1 _) (hv1 _) (norm_nonneg _) zero_le_one).trans (mul_one 1).le
  have h_step_15243 : 1 ≤ ‖A.det‖ := by
    obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : Matrix (Option (auxDef_8359 g)) (Option (auxDef_8359 g)) ℤ,
        Z = Matrix.of fun s t => t.elim (1 : ℤ) fun p => v s p.1.1 * v s p.1.2 := ⟨_, rfl⟩
    have h_step_7981 : A.det = (Z.det : ℂ) := by
      rw [Int.cast_det]
      congr 1
      ext s t
      cases t <;> simp [h_step_53407, aux_sym_5944]
    have h_step_1054 : Z.det ≠ 0 := fun h => hA (by rw [h_step_7981, h, Int.cast_zero])
    rw [h_step_7981, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs h_step_1054
  set δ : ℝ := 1 / auxDef_8532 g with h_step_52427
  have hδ : 0 < δ := by
    have := aux_le_lem_9677 g
    positivity
  have h_step_39441 : ∀ B : Matrix (Option (auxDef_8359 g)) (Option (auxDef_8359 g)) ℂ,
      (∀ i j, ‖B i j - A i j‖ ≤ δ) → ‖A.det‖ / 2 ≤ ‖B.det‖ := by
    intro B hB
    refine aux_sym_5167.AuxStruct51.det_norm_le_of_matrix_lem_11 A B hA1 h_step_15243 fun i j => ?_
    have h := hB i j
    rw [h_step_52427, auxDef_8532, ← card_option_eq_lem_5] at h
    push_cast at h ⊢
    exact h
  obtain ⟨K₀, hK₀, h_step_5149⟩ := matrix_complex_le_lem_5 g hc
  refine ⟨Fintype.card (Option (auxDef_8359 g)) * K₀, by positivity, fun M h_step_52482 hG => ?_⟩
  have hM₁ := (hG g le_rfl).1
  have h_step_50255 : 1 ≤ M := h_step_52482
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast h_step_50255
  have h_step_22929 : (M : ℂ) ≠ 0 := by exact_mod_cast h_step_52482.ne'
  obtain ⟨w, hw⟩ : ∃ w : Option (auxDef_8359 g) → Multiset (Fin g),
      w = fun t => t.elim 0 fun p => {p.1.1, p.1.2} := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Option (auxDef_8359 g) → ℂ,
      d = fun t => t.elim 1 fun _ => ((M : ℂ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have aux_sym_6653 : ∀ t, d t ≠ 0 := by
    intro t
    cases t <;> simp [hd, h_step_22929]
  have hnd : ∀ t, ‖d t‖ = t.elim 1 fun _ => ((M : ℝ) ^ 2)⁻¹ := by
    intro t
    cases t <;> simp [hd]
  have hmw : ∀ s t, auxDef_3497 (w t) (fun j => (v s j : ℝ) / M) = A s t * d t := by
    intro s t
    cases t with
    | none => simp [hw, hd, h_step_53407, auxDef_3497]
    | some p =>
      simp only [hw, hd, h_step_53407, Option.elim, complex_eq_lem_82, Matrix.of_apply]
      push_cast
      ring
  have hcard : ∀ t, (w t).card ≤ 2 := by
    intro t
    cases t <;> simp [hw]
  choose l hl h_step_21483 using fun s : Option (auxDef_8359 g) =>
    aux_sym_5167.aux_sym_6953.matrix_complex_le_lem_13 h_step_52482 (v s)
  have h_step_51935 : 0 < ‖A.det‖ := norm_pos_iff.mpr hA
  refine ⟨‖A.det‖ / 2 * ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (auxDef_8359 g), by positivity,
    fun τ hτ => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Option (auxDef_8359 g) → ℂ,
      θ = fun s => aux_sym_8395 τ 0 fun j => (v s j : ℝ) / M := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Option (auxDef_8359 g)) (Option (auxDef_8359 g)) ℂ,
      P = Matrix.of fun s t => matrixComplexMultisetDef_4 (w t) M τ (fun j => (v s j : ℝ) / M) 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Option (auxDef_8359 g)) (Option (auxDef_8359 g)) ℂ,
      B = Matrix.of fun s t => P s t / (θ s * d t) := ⟨_, rfl⟩
  have h_step_54337 : ∀ s, θ s ≠ 0 := fun s => by
    rw [hθ]
    exact Complex.exp_ne_zero _
  have hBA : ∀ s t, ‖B s t - A s t‖ ≤ δ := by
    intro s t
    have h := hM₁ τ hτ (v s) (aux_sym_6589 s) (w t) (hcard t)
    rw [hmw] at h
    have he : B s t - A s t = (P s t - A s t * d t * θ s) / (θ s * d t) := by
      rw [hB, Matrix.of_apply]
      field_simp [h_step_54337 s, aux_sym_6653 t]
    have h_step_16014 : δ / (M : ℝ) ^ 2 ≤ δ * ‖d t‖ := by
      rw [hnd]
      cases t with
      | none =>
        simpa using div_le_self hδ.le (one_le_pow₀ hMr)
      | some p => simp [div_eq_mul_inv]
    have hpos : 0 < ‖θ s‖ * ‖d t‖ := mul_pos (norm_pos_iff.mpr (h_step_54337 s)) (norm_pos_iff.mpr (aux_sym_6653 t))
    rw [he, norm_div, norm_mul, div_le_iff₀ hpos]
    calc ‖P s t - A s t * d t * θ s‖ ≤ δ / (M : ℝ) ^ 2 * ‖θ s‖ := by
          rw [hP, Matrix.of_apply, hθ]
          exact h
      _ ≤ δ * ‖d t‖ * ‖θ s‖ := mul_le_mul_of_nonneg_right h_step_16014 (norm_nonneg _)
      _ = δ * (‖θ s‖ * ‖d t‖) := by ring
  have aux_sym_6395 : P.det = (∏ s, θ s) * ((∏ t, d t) * B.det) := by
    have e1 : P = Matrix.of fun s t => θ s * (Matrix.of fun s t => d t * B s t) s t := by
      ext s t
      rw [Matrix.of_apply, Matrix.of_apply, hB, Matrix.of_apply]
      field_simp [h_step_54337 s, aux_sym_6653 t]
    rw [e1, Matrix.det_mul_column, Matrix.det_mul_row]
  have hD : ∏ t, ‖d t‖ = ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (auxDef_8359 g) := by
    rw [Fintype.prod_option]
    simp [hnd]
  have hE : Real.exp (-(Fintype.card (Option (auxDef_8359 g)) * K₀) * matrixComplexSumDef_3 τ / M ^ 2) ≤
      ∏ s, ‖θ s‖ := by
    calc Real.exp (-(Fintype.card (Option (auxDef_8359 g)) * K₀) * matrixComplexSumDef_3 τ / M ^ 2)
        = ∏ _s : Option (auxDef_8359 g), Real.exp (-K₀ * matrixComplexSumDef_3 τ / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ ∏ s, ‖θ s‖ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun s _ => by
          rw [hθ]
          exact h_step_5149 M τ hτ (v s) (aux_sym_6589 s)
  have hPl : P = Matrix.of fun s t => ∑ c, l s c *
      t.elim (matrixComplexDef_138 M τ c) fun p => matrixComplexDerivDef_16 M τ c p := by
    ext s t
    rw [hP, Matrix.of_apply, Matrix.of_apply, h_step_21483 s (w t) τ hτ.1 0]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    cases t with
    | none =>
      rw [hw]
      exact (eq_of_matrix_complex_lem_196 M τ 0 c).symm
    | some p =>
      rw [hw]
      exact (eq_of_matrix_complex_lem_10 M hτ.1 c p).symm
  have aux_sym_10764 : ‖P.det‖ ≤ ‖auxDef_8630 M τ‖ := by
    rw [hPl]
    exact aux_sym_5167.AuxStruct51.matrix_det_le_of_complex_lem_3 l hl fun c t => t.elim (matrixComplexDef_138 M τ c) fun p =>
      matrixComplexDerivDef_16 M τ c p
  refine le_trans ?_ aux_sym_10764
  rw [aux_sym_6395, norm_mul, norm_mul, norm_prod, norm_prod, hD]
  calc ‖A.det‖ / 2 * ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (auxDef_8359 g) *
        Real.exp (-(Fintype.card (Option (auxDef_8359 g)) * K₀) * matrixComplexSumDef_3 τ / M ^ 2)
      = Real.exp (-(Fintype.card (Option (auxDef_8359 g)) * K₀) * matrixComplexSumDef_3 τ / M ^ 2) *
          (((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (auxDef_8359 g) * (‖A.det‖ / 2)) := by ring
    _ ≤ (∏ s, ‖θ s‖) * (((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (auxDef_8359 g) * ‖B.det‖) :=
        mul_le_mul hE (mul_le_mul_of_nonneg_left (h_step_39441 B hBA) (by positivity)) (by positivity)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)

theorem matrix_complex_le_lem_15 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ →
        C * Real.exp (-K * matrixComplexSumDef_3 τ / M ^ 2) ≤ ‖auxDef_8630 M τ‖ := by
  obtain ⟨K, hK, hKM⟩ := matrix_complex_le_lem_22 g hc
  obtain ⟨M₀, h_step_7816⟩ := aux_le_lem_6810 g hc
  exact ⟨max M₀ 1, K, hK, fun M hM =>
    hKM M (le_trans (le_max_right _ _) hM) (h_step_7816 M (le_trans (le_max_left _ _) hM))⟩

end aux_sym_5167.aux_sym_6953
