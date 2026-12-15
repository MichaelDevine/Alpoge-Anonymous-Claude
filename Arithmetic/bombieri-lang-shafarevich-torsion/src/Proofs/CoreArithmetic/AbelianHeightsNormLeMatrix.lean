module
public import Proofs.CombinatoricsGraph.AbelianHeightsSumEqMatrixPart2
public import Proofs.CombinatoricsGraph.AbelianHeightsSumEqMatrix
public import Proofs.MatrixLinear.PolynomialRingsNs260MatrixLinearNs2920
import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraphEqPart3
public import Proofs.CombinatoricsGraph.AbelianHeightsCombinatoricsGraph674
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

theorem norm_le_of_matrix_lem_36 {g M : ℕ} {c : ℝ} (hM : 0 < M) (hA : CombinatoricsGraphNs476 g c M) :
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs200 c τ → ∃ a : CoreArithmeticNs3768 g M, 1 / 2 ≤ ‖matrixDef_668 M τ a‖ := by
  intro τ hτ
  have : NeZero M := ⟨hM.ne'⟩
  have hδ : (1 : ℝ) / combinatoricsGraphDef_428 g ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast combinatorics_graph_le_lem_2850 g)
  have hC : CombinatoricsGraphNs220 g c (1 / 2) M := ((hA g le_rfl).1).mono hδ
  have hu : (fun j => (((0 : Fin g → ℤ) j : ℤ) : ℝ) / M) = 0 := by
    funext j
    simp
  have h1 := hC τ hτ 0 (by simp) 0 (by simp)
  have h_ne_zero_hyp_2022 : matrixDef_738 τ 0 (0 : Fin g → ℝ) = 1 := by simp [matrixDef_738]
  have hw0 : matrixDef_272 0 (0 : Fin g → ℝ) = 1 := by simp [matrixDef_272]
  rw [hu, h_ne_zero_hyp_2022, hw0, mul_one, norm_one, mul_one] at h1
  have hM1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hM)
  have hle : 1 / 2 / (M : ℝ) ^ 2 ≤ 1 / 2 := div_le_self (by norm_num) hM1
  have abs_eq_lem_1044 : 1 / 2 ≤ ‖matrixDef_814 0 M τ 0 0‖ := by
    have h2 := norm_sub_norm_le (1 : ℂ) (matrixDef_814 0 M τ 0 0)
    rw [norm_sub_rev, norm_one] at h2
    linarith
  obtain ⟨l, hl, polynomial_rings_eq_lem_148⟩ := sum_eq_of_matrix_norm_lem hM (0 : Fin g → ℤ)
  have hsum := polynomial_rings_eq_lem_148 0 τ hτ.1 0
  rw [hu] at hsum
  have h_step_hyp_24042 : ∀ c, matrixDef_900 0 M τ 0 c = matrixDef_668 M τ c := fun c => by
    rw [matrixDef_668]
    exact (combinatorics_graph_eq_of_matrix_lem_98 M τ 0 c).symm
  obtain ⟨c₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun c => ‖matrixDef_668 M τ c‖) Finset.univ_nonempty
  refine ⟨c₀, ?_⟩
  calc 1 / 2 ≤ ‖matrixDef_814 0 M τ 0 0‖ := abs_eq_lem_1044
    _ = ‖∑ c, l c * matrixDef_668 M τ c‖ := by simp only [hsum, h_step_hyp_24042]
    _ ≤ ∑ c, ‖l c‖ * ‖matrixDef_668 M τ c‖ :=
        (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
    _ ≤ ∑ c, ‖l c‖ * ‖matrixDef_668 M τ c₀‖ := Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (hmax c (Finset.mem_univ _)) (norm_nonneg _)
    _ = (∑ c, ‖l c‖) * ‖matrixDef_668 M τ c₀‖ := by rw [Finset.sum_mul]
    _ ≤ 1 * ‖matrixDef_668 M τ c₀‖ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)
    _ = ‖matrixDef_668 M τ c₀‖ := one_mul _

theorem norm_le_of_matrix_lem_40 (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ (M₀ : ℕ) (c₀ : ℝ), 0 < c₀ ∧
    ∀ M : ℕ, M₀ ≤ M → 0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs200 c τ →
      ∃ a : CoreArithmeticNs3768 g M, c₀ ≤ ‖matrixDef_668 M τ a‖ := by
  obtain ⟨M₀, h_step_hyp_8892⟩ := core_arithmetic_le_lem_4414 g hc
  exact ⟨M₀, 1 / 2, by norm_num, fun M hM prop_fld_1538 =>
    norm_le_of_matrix_lem_36 prop_fld_1538 (h_step_hyp_8892 M hM)⟩

end Arithmetic2.AbelianHeights
