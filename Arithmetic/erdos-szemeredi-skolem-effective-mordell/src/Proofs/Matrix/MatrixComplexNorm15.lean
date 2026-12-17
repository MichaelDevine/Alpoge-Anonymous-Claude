import Proofs.Matrix.MatrixComplexDerivLe2
import Proofs.Matrix.MatrixTraceComplex

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953

variable {g N : ℕ}

private theorem aux_lem_17448 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (a b : V (Fin g)) (l : Fin g → ℤ) :
    ex (2 * (aux_sym_4232 b l ⬝ᵥ aux_sym_5201 Ω a)) * term Ω b l =
      ex (-(aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)) * ex (sym b a) * term Ω (a + b) l := by
  rw [mul_assoc, aux_lem_29864 h.1, ← mul_assoc, ← eq_of_complex_lem_376, neg_add_cancel, aux_eq_lem_5886, one_mul]

private theorem of_matrix_complex_lem_57 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (a : V (Fin g)) (b : aux_sym_6119 (Fin g) N) :
    complexDerivDef_40 N (Ω, aux_sym_5201 Ω a) (.inr b) (.inl (.inl true)) =
      ex (-(aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)) * complexDef_561 b * aux_sym_288 N Ω a b none := by
  simp only [aux_eq_lem_3299 (P := (Ω, aux_sym_5201 Ω a)) h, Pi.smul_apply, smul_eq_mul, matrixComplexSumDef_10, aux_sym_5662, aux_lem_17448 h, aux_sym_288,
    of_apply, aux_sym_2515, Option.elim_none, ite_true, one_mul, tsum_mul_left]
  ring

private theorem of_matrix_complex_lem_33 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (a : V (Fin g)) (b : aux_sym_6119 (Fin g) N)
    (j : Fin g) : complexDerivDef_40 N (Ω, aux_sym_5201 Ω a) (.inr b) (.inl (.inr j)) =
      ex (-(aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)) * complexDef_561 b * (aux_sym_288 N Ω a b (some j) - a.1 j * aux_sym_288 N Ω a b none) := by
  have e : ∑' l, aux_sym_4232 (aux_sym_283 b) l j * term Ω (a + aux_sym_283 b) l =
      aux_sym_3864 Ω (a + aux_sym_283 b) (some j) - a.1 j * aux_sym_3864 Ω (a + aux_sym_283 b) none := by
    rw [aux_sym_2515, aux_sym_2515, ← tsum_mul_left, ← (norm_of_option_lem h.2 _ _).of_norm.tsum_sub
      ((norm_of_option_lem h.2 _ _).of_norm.mul_left _)]
    refine tsum_congr fun l => ?_
    simp only [aux_sym_4232, Option.elim, Prod.fst_add, Pi.add_apply, ofReal_add]
    ring
  simp only [aux_eq_lem_3299 (P := (Ω, aux_sym_5201 Ω a)) h, Pi.smul_apply, smul_eq_mul, matrixComplexSumDef_10, aux_sym_5662, aux_lem_17448 h, aux_sym_288,
    of_apply, ite_true, mul_left_comm (aux_sym_4232 _ _ _), tsum_mul_left, e]
  ring

theorem complex_norm_le_of_matrix_lem_4 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (a : V (Fin g)) : ∃ d : ℂ, 1 ≤ ‖d‖ ∧
    (∀ b : aux_sym_6119 (Fin g) N, aux_sym_3667 N Ω (aux_sym_5201 Ω a) b = d * complexDef_561 b * aux_sym_296 N Ω a b) ∧
      ∀ f, detComplexOptionDef N f (Ω, aux_sym_5201 Ω a) = d ^ (g + 1) * (∏ i, complexDef_561 (f i)) * aux_decl_207 N Ω a f := by
  refine ⟨ex (-(aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)), ?_, fun b => ?_, fun f => ?_⟩
  · rw [norm_exp_eq_of_complex_lem_12, aux_sym_5201, dotProduct_add, complex_eq_lem_224, neg_im, add_im, ofReal_im, add_zero, eq_of_complex_lem_647,
      aux_eq_lem_14910, mul_neg, neg_neg, Real.one_le_exp_iff]
    exact mul_nonneg Real.pi_pos.le (by simpa using h.2.posSemidef.dotProduct_mulVec_nonneg a.1)
  · exact of_matrix_complex_lem_57 h a b
  · rw [detComplexOptionDef, aux_decl_207, show ex (-(aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)) ^ (g + 1) * ∏ i, complexDef_561 (f i) =
      ∏ i, ex (-(aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)) * complexDef_561 (f i) by simp [Finset.prod_mul_distrib], ← det_mul_column,
      ← det_transpose, ← det_transpose (of _)]
    refine det_eq_of_forall_row_eq_smul_add_const (fun t => t.elim 0 fun j => -(a.1 j : ℂ)) none rfl fun t i => ?_
    cases t with
    | none => simpa [aux_sym_296] using of_matrix_complex_lem_57 h a (f i)
    | some j =>
      simp only [transpose_apply, of_apply, submatrix_apply, Option.elim_some, id, of_matrix_complex_lem_33 h]
      ring

theorem norm_exp_le_lem_29 (hN : 2 * aux_sym_5756 g ≤ N) : ∃ r c : ℝ, 0 < c ∧
    4 ^ g * r < Real.pi / (32 * (g + 1).factorial) ∧ ∀ P : matrixComplexDef_67 g, AuxNs143 P.1 →
      ∃ f, c * Real.exp (-(r * matrixComplexSumDef_3 P.1)) ≤ ‖detComplexOptionDef N f P‖ ^ 4 := by
  have L₀ : (0 : ℝ) < aux_sym_5756 g := by
    unfold aux_sym_5756
    positivity
  have hN' : 2 * (aux_sym_5756 g : ℝ) ≤ N := by exact_mod_cast hN
  have N₀ : (0 : ℝ) < N := by linarith
  refine ⟨4 * (4 * Real.pi * (g + 1) * g ^ 2 / N ^ 2), (1 / (2 * N ^ g)) ^ 4, by positivity,
    lt_of_le_of_lt ?_ (card_lem_28 g), fun P hP => ?_⟩
  · rw [Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_comm 4, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  obtain ⟨E, hE⟩ := hP.aux_sym_5808.aux_lem_29120
  obtain ⟨a, ha⟩ := E.surjective P.2
  obtain ⟨d, d₁, -, hd⟩ := complex_norm_le_of_matrix_lem_4 (N := N) hP.aux_sym_5808 a
  obtain ⟨f, hf⟩ := hP.norm_exp_le_lem_3 (N := N) (by omega) a
  refine ⟨f, ?_⟩
  have e : ‖detComplexOptionDef N f P‖ = ‖d‖ ^ (g + 1) * ‖aux_decl_280 P.1 fun i => a + aux_sym_283 (f i)‖ := by
    have e₁ : aux_decl_207 N P.1 a f = (∏ i, ex (sym (aux_sym_283 (f i)) a)) * aux_decl_280 P.1 fun i => a + aux_sym_283 (f i) :=
      det_mul_column _ _
    rw [show P = (P.1, aux_sym_5201 P.1 a) by rw [← hE, ha], hd, e₁]
    simp [complexDef_561, complex_eq_lem_224, norm_exp_eq_of_complex_lem_12]
  rw [mul_assoc 4, ← mul_neg, show (4 : ℝ) * _ = (4 : ℕ) * _ from rfl, Real.exp_nat_mul, ← mul_pow, e]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact hf.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ d₁)) (by positivity))

end AuxNs4304
