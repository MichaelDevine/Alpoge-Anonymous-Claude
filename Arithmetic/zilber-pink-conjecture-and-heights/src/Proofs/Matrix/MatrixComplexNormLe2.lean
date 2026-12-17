module
public import Proofs.Matrix.MatrixComplexNormEq6
public import Proofs.Matrix.MatrixComplexNorm7
public import Proofs.Convex.ConvexDerivationMatrix
import Proofs.Matrix.MatrixComplexDerivEq
public import Proofs.Matrix.MatrixComplexNorm11
import Proofs.Finset.FinsetMod11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

theorem matrix_complex_le_lem_18 {g M : ℕ} {c : ℝ} (hM : 0 < M) (hA : AuxNs3072 g c M) :
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ → ∃ a : aux_sym_10374 g M, 1 / 2 ≤ ‖matrixComplexDef_138 M τ a‖ := by
  intro τ hτ
  have : NeZero M := ⟨hM.ne'⟩
  have hδ : (1 : ℝ) / auxDef_8532 g ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast aux_le_lem_9677 g)
  have hC : AuxNs1631 g c (1 / 2) M := ((hA g le_rfl).1).mono hδ
  have hu : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℝ) / M) = 0 := by
    funext j
    simp
  have h1 := hC τ hτ 0 (by simp) 0 (by simp)
  have h_step_54337 : aux_sym_8395 τ 0 (0 : Fin g → ℝ) = 1 := by simp [aux_sym_8395]
  have hw0 : auxDef_3497 0 (0 : Fin g → ℝ) = 1 := by simp [auxDef_3497]
  rw [hu, h_step_54337, hw0, mul_one, norm_one, mul_one] at h1
  have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hM)
  have hle : 1 / 2 / (M : ℝ) ^ 2 ≤ 1 / 2 := div_le_self (by norm_num) hM1
  have aux_sym_7610 : 1 / 2 ≤ ‖matrixComplexMultisetDef_4 0 M τ 0 0‖ := by
    have h2 := norm_sub_norm_le (1 : ℂ) (matrixComplexMultisetDef_4 0 M τ 0 0)
    rw [norm_sub_rev, norm_one] at h2
    linarith
  obtain ⟨l, hl, aux_sym_446⟩ := matrix_complex_le_lem_13 hM (0 : Fin g → ℤ)
  have hsum := aux_sym_446 0 τ hτ.1 0
  rw [hu] at hsum
  have h_step_21305 : ∀ c, matrixComplexMultisetDef_6 0 M τ 0 c = matrixComplexDef_138 M τ c := fun c => by
    rw [matrixComplexDef_138]
    exact (eq_of_matrix_complex_lem_196 M τ 0 c).symm
  obtain ⟨c₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun c => ‖matrixComplexDef_138 M τ c‖) Finset.univ_nonempty
  refine ⟨c₀, ?_⟩
  calc 1 / 2 ≤ ‖matrixComplexMultisetDef_4 0 M τ 0 0‖ := aux_sym_7610
    _ = ‖∑ c, l c * matrixComplexDef_138 M τ c‖ := by simp only [hsum, h_step_21305]
    _ ≤ ∑ c, ‖l c‖ * ‖matrixComplexDef_138 M τ c‖ :=
        (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
    _ ≤ ∑ c, ‖l c‖ * ‖matrixComplexDef_138 M τ c₀‖ := Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (hmax c (Finset.mem_univ _)) (norm_nonneg _)
    _ = (∑ c, ‖l c‖) * ‖matrixComplexDef_138 M τ c₀‖ := by rw [Finset.sum_mul]
    _ ≤ 1 * ‖matrixComplexDef_138 M τ c₀‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
    _ = ‖matrixComplexDef_138 M τ c₀‖ := one_mul _

theorem matrix_complex_le_lem_19 (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ (M₀ : ℕ) (c₀ : ℝ), 0 < c₀ ∧
    ∀ M : ℕ, M₀ ≤ M → 0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1503 c τ →
      ∃ a : aux_sym_10374 g M, c₀ ≤ ‖matrixComplexDef_138 M τ a‖ := by
  obtain ⟨M₀, h_step_7816⟩ := aux_le_lem_6810 g hc
  exact ⟨M₀, 1 / 2, by norm_num, fun M hM aux_sym_7333 =>
    matrix_complex_le_lem_18 aux_sym_7333 (h_step_7816 M hM)⟩

end aux_sym_5167.aux_sym_6953
