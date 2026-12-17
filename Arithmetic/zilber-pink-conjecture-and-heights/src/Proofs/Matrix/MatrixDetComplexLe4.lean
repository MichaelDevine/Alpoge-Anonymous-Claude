module
public import Proofs.Derivation.DerivationMvpolyMatrixEq6
public import Proofs.Matrix.MatrixComplexNormEq3
public import Proofs.Matrix.MatrixComplexNorm11
public import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private theorem card_le_lem_391 (i : Fin g) :
    (1 : ℝ) / auxDef_8532 g ≤
      1 / (2 * (Fintype.card (Fin g)).factorial * Fintype.card (Fin g) * 2 ^ Fintype.card (Fin g)) := by
  have hg : 0 < g := i.pos
  have hn : g ≤ auxDef_13946 g + 1 := by
    unfold auxDef_13946
    have : 2 * g ≤ g * (g + 1) := by nlinarith
    omega
  have hle : 2 * g.factorial * g * 2 ^ g ≤ auxDef_8532 g := by
    unfold auxDef_8532
    gcongr
  rw [Fintype.card_fin]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast hle

theorem matrix_complex_le_lem_21 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → AuxNs3072 g c M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ →
        C * Real.exp (-K * matrixComplexSumDef_3 τ / M ^ 2) ≤ ‖matrixDetComplexDef_47 M τ‖ := by
  classical
  obtain ⟨K₀, hK₀, h_step_5149⟩ := matrix_complex_le_lem_5 g hc
  refine ⟨g * K₀, by positivity, fun M h_step_52482 hA => ?_⟩
  have hM₁ := (hA g le_rfl).1
  have hδ : (0 : ℝ) ≤ 1 / auxDef_8532 g := by positivity
  have h_step_50255 : 1 ≤ M := h_step_52482
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast h_step_50255
  have h_step_22929 : (M : ℂ) ≠ 0 := by exact_mod_cast h_step_52482.ne'
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : Fin g → Fin g → ℤ, v = fun i => Pi.single i 1 := ⟨_, rfl⟩
  have hv1 : ∀ i j, |v i j| ≤ 1 := by
    intro i j
    simp only [aux_sym_6589, Pi.single_apply]
    split_ifs <;> simp
  have hmw : ∀ i j, auxDef_3497 {j} (fun k => (v i k : ℝ) / M) =
      (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ := by
    intro i j
    rw [aux_sym_6589]
    by_cases h : i = j
    · subst h
      simp [auxDef_3497]
    · simp [auxDef_3497, Matrix.one_apply_ne h, Pi.single_apply, Ne.symm h]
  choose l hl h_step_21483 using fun i : Fin g => matrix_complex_le_lem_13 h_step_52482 (v i)
  refine ⟨1 / 2 * ((M : ℝ)⁻¹) ^ g, by positivity, fun τ hτ => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin g → ℂ, θ = fun i => aux_sym_8395 τ 0 fun k => (v i k : ℝ) / M := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin g) (Fin g) ℂ,
      P = Matrix.of fun i j => matrixComplexMultisetDef_4 {j} M τ (fun k => (v i k : ℝ) / M) 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin g) (Fin g) ℂ,
      B = Matrix.of fun i j => P i j / (θ i * (M : ℂ)⁻¹) := ⟨_, rfl⟩
  have h_step_54337 : ∀ i, θ i ≠ 0 := fun i => by
    rw [hθ]
    exact Complex.exp_ne_zero _
  have aux_sym_6653 : (M : ℂ)⁻¹ ≠ 0 := inv_ne_zero h_step_22929
  have hBA : ∀ i j, ‖B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j‖ ≤ 1 / auxDef_8532 g := by
    intro i j
    have h := hM₁ τ hτ (v i) (hv1 i) {j} (by simp)
    rw [hmw] at h
    have he : B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j =
        (P i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ * θ i) / (θ i * (M : ℂ)⁻¹) := by
      rw [hB, Matrix.of_apply]
      field_simp [h_step_54337 i, aux_sym_6653]
    have h_step_16014 : 1 / auxDef_8532 g / (M : ℝ) ^ 2 ≤ 1 / auxDef_8532 g * ‖(M : ℂ)⁻¹‖ := by
      rw [norm_inv, Complex.norm_natCast, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hδ (by positivity) (by nlinarith)
    have hpos : 0 < ‖θ i‖ * ‖(M : ℂ)⁻¹‖ := mul_pos (norm_pos_iff.mpr (h_step_54337 i)) (norm_pos_iff.mpr aux_sym_6653)
    rw [he, norm_div, norm_mul, div_le_iff₀ hpos]
    calc ‖P i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j * (M : ℂ)⁻¹ * θ i‖ ≤ 1 / auxDef_8532 g / (M : ℝ) ^ 2 * ‖θ i‖ := by
          rw [hP, Matrix.of_apply, hθ]
          exact h
      _ ≤ 1 / auxDef_8532 g * ‖(M : ℂ)⁻¹‖ * ‖θ i‖ := mul_le_mul_of_nonneg_right h_step_16014 (norm_nonneg _)
      _ = 1 / auxDef_8532 g * (‖θ i‖ * ‖(M : ℂ)⁻¹‖) := by ring
  have aux_sym_6395 : P.det = (∏ i, θ i) * ((∏ _j : Fin g, (M : ℂ)⁻¹) * B.det) := by
    have e1 : P = Matrix.of fun i j => θ i * (Matrix.of fun i j => (fun _ : Fin g => (M : ℂ)⁻¹) j * B i j) i j := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, hB, Matrix.of_apply]
      field_simp [h_step_54337 i, aux_sym_6653]
    rw [e1, Matrix.det_mul_column, Matrix.det_mul_row]
  have hD : ∏ _j : Fin g, ‖(M : ℂ)⁻¹‖ = ((M : ℝ)⁻¹) ^ g := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_inv, Complex.norm_natCast]
  have hE : Real.exp (-(g * K₀) * matrixComplexSumDef_3 τ / M ^ 2) ≤ ∏ i, ‖θ i‖ := by
    calc Real.exp (-(g * K₀) * matrixComplexSumDef_3 τ / M ^ 2)
        = ∏ _i : Fin g, Real.exp (-K₀ * matrixComplexSumDef_3 τ / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ ∏ i, ‖θ i‖ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => by
          rw [hθ]
          exact h_step_5149 M τ hτ (v i) (hv1 i)
  have hPl : P = Matrix.of fun i j => ∑ c, l i c * matrixComplexMultisetDef_6 {j} M τ 0 c := by
    ext i j
    rw [hP, Matrix.of_apply, Matrix.of_apply, h_step_21483 i {j} τ hτ.1 0]
  have aux_sym_10764 : ‖P.det‖ ≤ ‖matrixDetComplexDef_47 M τ‖ := by
    rw [hPl]
    exact aux_sym_5167.AuxStruct51.matrix_det_le_of_complex_lem_3 l hl fun c j => matrixComplexMultisetDef_6 {j} M τ 0 c
  have h_step_46603 : ∀ i j, ‖B i j - (1 : Matrix (Fin g) (Fin g) ℂ) i j‖ ≤
      1 / (2 * (Fintype.card (Fin g)).factorial * Fintype.card (Fin g) * 2 ^ Fintype.card (Fin g)) :=
    fun i j => (hBA i j).trans (card_le_lem_391 i)
  have h_step_14542 := aux_sym_5167.AuxStruct51.det_norm_le_of_matrix_lem_11 1 B (fun i j => by
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.one_apply_ne h]) (by simp) h_step_46603
  rw [Matrix.det_one, norm_one] at h_step_14542
  refine le_trans ?_ aux_sym_10764
  rw [aux_sym_6395, norm_mul, norm_mul, norm_prod, norm_prod, hD]
  calc 1 / 2 * ((M : ℝ)⁻¹) ^ g * Real.exp (-(g * K₀) * matrixComplexSumDef_3 τ / M ^ 2)
      = Real.exp (-(g * K₀) * matrixComplexSumDef_3 τ / M ^ 2) * (((M : ℝ)⁻¹) ^ g * (1 / 2)) := by ring
    _ ≤ (∏ i, ‖θ i‖) * (((M : ℝ)⁻¹) ^ g * ‖B.det‖) :=
        mul_le_mul hE (mul_le_mul_of_nonneg_left h_step_14542 (by positivity)) (by positivity)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)


theorem matrix_complex_le_lem_25 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → AuxNs3072 g c (M / 2) → 2 ∣ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ → ∀ s : aux_sym_10374 g M,
        ∃ a, auxDef_4810 a s ∧ C * Real.exp (-K * matrixComplexSumDef_3 τ / M ^ 2) ≤ ‖matrixComplexDef_138 M τ a‖ := by
  classical
  obtain ⟨K₀, hK₀, h_step_5149⟩ := matrix_complex_le_lem_5 g hc
  refine ⟨K₀, hK₀, fun M hM hA h2 => ⟨1 / 2, by norm_num, fun τ hτ s => ?_⟩⟩
  obtain ⟨N, rfl⟩ := h2
  have hR : matrixComplexNormDef_7 g c N := by
    have h := (hA g le_rfl).2
    rwa [Nat.mul_div_cancel_left N two_pos] at h
  have h_step_7190 : 0 < N := by omega
  have aux_sym_6804 : (0 : ℝ) < N := by exact_mod_cast h_step_7190
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : Fin g → ℕ, v = fun j => (s.1 j : ℕ) % 2 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin g → ℕ, e = fun j => (s.2 j : ℕ) % 2 := ⟨_, rfl⟩
  have aux_sym_3543 : ∀ j, v j ≤ 1 := fun j => by rw [aux_sym_6589]; exact Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
  have aux_sym_5187 : ∀ j, e j ≤ 1 := fun j => by rw [he]; exact Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
  let a : (Fin g → Fin N) → aux_sym_10374 g (2 * N) := fun b =>
    (fun j => ⟨v j, by have := aux_sym_3543 j; omega⟩, fun j => ⟨e j + 2 * b j, by have := aux_sym_5187 j; have := (b j).isLt; omega⟩)
  have aux_sym_5649 : ∀ b, auxDef_4810 (a b) s := fun b j => by
    constructor
    · show v j % 2 = _
      rw [aux_sym_6589]
      exact Nat.mod_mod _ _
    · show (e j + 2 * (b j : ℕ)) % 2 = _
      rw [he]
      dsimp only
      omega
  obtain ⟨u, hu⟩ : ∃ u : Fin g → ℝ, u = fun j => ((v j : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin g → ℝ, r = fun j => ((e j : ℕ) : ℝ) / ((2 * N : ℕ) : ℝ) := ⟨_, rfl⟩
  have h_step_28530 : ∀ j, |(N : ℝ) * u j| ≤ 1 := fun j => by
    have h1 : ((v j : ℕ) : ℝ) ≤ 1 := by exact_mod_cast aux_sym_3543 j
    have h : (N : ℝ) * u j = (v j : ℝ) / 2 := by
      rw [hu]
      push_cast
      field_simp
    rw [h, abs_of_nonneg (by positivity)]
    linarith
  have hdom := hR τ hτ u r h_step_28530
  have h_step_12338 : Real.exp (-K₀ * matrixComplexSumDef_3 τ / ((2 * N : ℕ) : ℝ) ^ 2) ≤ ‖aux_sym_8395 τ 0 u‖ := by
    have h := h_step_5149 (2 * N) τ hτ (fun j => (v j : ℤ)) fun j => by
      have := aux_sym_3543 j
      rw [abs_le]
      constructor <;> omega
    have hu' : (fun j => (((v j : ℤ) : ℝ)) / ((2 * N : ℕ) : ℝ)) = u := by
      rw [hu]
      funext j
      simp
    rwa [hu'] at h
  have h_step_28844 : ∀ b : Fin g → Fin N, matrixComplexMultisetDef_5 0 τ u (fun j => (r j : ℂ) + ((b j : ℕ) : ℂ) / N) =
      matrixComplexDef_138 (2 * N) τ (a b) := fun b => by
    rw [matrixComplexDef_138, eq_of_matrix_complex_lem_196, matrixComplexMultisetDef_6]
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
  have h_step_7283 : ‖matrixComplexMultisetDef_4 0 N τ u fun j => (r j : ℂ)‖ ≤
      ((N : ℝ) ^ g)⁻¹ * ∑ b : Fin g → Fin N, ‖matrixComplexDef_138 (2 * N) τ (a b)‖ := by
    rw [complex_exp_eq_of_matrix_lem 0 h_step_7190 hτ.1, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)) (by positivity)
    rw [norm_mul, hnorm b, one_mul, h_step_28844 b]
  have hsum : ∑ _b : Fin g → Fin N, ‖matrixComplexMultisetDef_4 0 N τ u fun j => (r j : ℂ)‖ ≤
      ∑ b : Fin g → Fin N, ‖matrixComplexDef_138 (2 * N) τ (a b)‖ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact (le_inv_mul_iff₀ (by positivity)).mp h_step_7283
  obtain ⟨b, -, hb⟩ := Finset.exists_le_of_sum_le ⟨fun _ => ⟨0, h_step_7190⟩, Finset.mem_univ _⟩ hsum
  refine ⟨a b, aux_sym_5649 b, ?_⟩
  calc 1 / 2 * Real.exp (-K₀ * matrixComplexSumDef_3 τ / ((2 * N : ℕ) : ℝ) ^ 2) ≤ 1 / 2 * ‖aux_sym_8395 τ 0 u‖ :=
        mul_le_mul_of_nonneg_left h_step_12338 (by norm_num)
    _ ≤ ‖matrixComplexMultisetDef_4 0 N τ u fun j => (r j : ℂ)‖ := by linarith
    _ ≤ ‖matrixComplexDef_138 (2 * N) τ (a b)‖ := hb


theorem matrix_complex_le_lem_29 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ →
        C * Real.exp (-K * matrixComplexSumDef_3 τ / M ^ 2) ≤ ‖matrixDetComplexDef_47 M τ‖ := by
  obtain ⟨K, hK, h⟩ := matrix_complex_le_lem_21 g hc
  obtain ⟨M₀, h_step_7816⟩ := aux_le_lem_6810 g hc
  exact ⟨max M₀ 1, K, hK, fun M hM =>
    h M (le_trans (le_max_right _ _) hM) (h_step_7816 M (le_trans (le_max_left _ _) hM))⟩

theorem matrix_complex_le_lem_2 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → 2 ∣ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ → ∀ s : aux_sym_10374 g M,
        ∃ a, auxDef_4810 a s ∧ C * Real.exp (-K * matrixComplexSumDef_3 τ / M ^ 2) ≤ ‖matrixComplexDef_138 M τ a‖ := by
  obtain ⟨K, hK, h⟩ := matrix_complex_le_lem_25 g hc
  obtain ⟨M₀, h_step_7816⟩ := aux_le_lem_6810 g hc
  exact ⟨2 * M₀ + 2, K, hK, fun M hM h2 => h M (by omega) (h_step_7816 _ (by omega)) h2⟩

end aux_sym_5167.aux_sym_6953
