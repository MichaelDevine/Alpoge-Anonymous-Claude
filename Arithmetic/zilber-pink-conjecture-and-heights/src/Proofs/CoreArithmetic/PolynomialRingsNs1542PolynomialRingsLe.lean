import Proofs.WittSubspace.PolynomialRingsNs1542WittSubspaceEq

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs1542
open Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502 (abelian_heights_le_lem_1000 core_arithmetic_le_lem_2840)

namespace CoreArithmeticNs2888

theorem polynomial_rings_le_lem_1504 (M g : ℕ) : 1 ≤ PolynomialRingsNs86.matrixLinearDef_702 M g := by
  unfold PolynomialRingsNs86.matrixLinearDef_702
  exact Nat.one_le_pow _ _ (by omega)

theorem core_arithmetic_le_lem_5332 (P E PolynomialRingsNs712 H e₀ S : ℝ) (hP : 1 ≤ P) (hE : 1 ≤ E) (hH : 1 ≤ H) (he₀ : 0 ≤ e₀)
    (hS : 0 ≤ S) (h_step_hyp_57512 : S ≤ PolynomialRingsNs712 * (PolynomialRingsNs712 * H)) :
    0 ≤ P * (E * (1 + S) + e₀) ∧ P * (E * (1 + S) + e₀) ≤ P * E * (1 + PolynomialRingsNs712 ^ 2) * (H + e₀) := by
  have h_ne_zero_hyp_1314 : 1 ≤ P * E := one_le_mul_of_one_le_of_one_le hP hE
  have hS' : 1 + S ≤ (1 + PolynomialRingsNs712 ^ 2) * H := by nlinarith
  have val_fld_4718 : 1 ≤ 1 + PolynomialRingsNs712 ^ 2 := by nlinarith
  refine ⟨by positivity, ?_⟩
  have h1 : P * E * (1 + S) ≤ P * E * ((1 + PolynomialRingsNs712 ^ 2) * H) :=
    mul_le_mul_of_nonneg_left hS' (by linarith)
  have h2 : P * e₀ ≤ P * E * (1 + PolynomialRingsNs712 ^ 2) * e₀ := by
    have : P ≤ P * E * (1 + PolynomialRingsNs712 ^ 2) := by nlinarith
    exact mul_le_mul_of_nonneg_right this he₀
  nlinarith

end CoreArithmeticNs2888

open CoreArithmeticNs2888 in
theorem core_arithmetic_le_lem_1184 : CoreArithmeticNs2888 := by
  intro a G G' h g m r s H e₀ S hs ha hH he₀ hS h_step_hyp_57512
  have hK : G g * (1 + (wittSubspaceDef_134 G g m r s + 2) ^ 6 *
      PolynomialRingsNs86.matrixLinearDef_702 (G (G (G g))) (G (G (G g))) ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g :=
    abelian_heights_le_lem_1000 h g m r s hs ha
  have artin_galois_eq_lem_10008 := polynomial_rings_le_lem_1504 (G (G (G g))) (G (G (G g)))
  have h_le_hyp_724 : (1000 : ℝ) ≤ G g := by exact_mod_cast core_arithmetic_le_lem_2840 h.1 g
  set N := wittSubspaceDef_134 G g m r s
  set coreArithmeticDef_1410 := PolynomialRingsNs86.matrixLinearDef_702 (G (G (G g))) (G (G (G g)))
  set K : ℕ := (N + 2) ^ 6 * coreArithmeticDef_1410 ^ 3 * (1 + G g ^ 2) with h_step_hyp_22068
  have hKr : (G g : ℝ) * (1 + K) ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast hK
  have hT : wittSubspaceDef_118 G g m r s S e₀ = ((N : ℝ) + 2) ^ 6 * ((coreArithmeticDef_1410 : ℝ) ^ 3 * (1 + S) + e₀) := rfl
  obtain ⟨val_fld_2864, hTK⟩ := core_arithmetic_le_lem_5332 (((N : ℝ) + 2) ^ 6) ((coreArithmeticDef_1410 : ℝ) ^ 3) (G g) H e₀ S
    (one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))
    (one_le_pow₀ (by exact_mod_cast artin_galois_eq_lem_10008)) hH he₀ hS h_step_hyp_57512
  have witt_subspace_eq_lem_1574 : ((N : ℝ) + 2) ^ 6 * (coreArithmeticDef_1410 : ℝ) ^ 3 * (1 + (G g : ℝ) ^ 2) = K := by rw [h_step_hyp_22068]; push_cast; ring
  rw [witt_subspace_eq_lem_1574, ← hT] at hTK
  rw [← hT] at val_fld_2864
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have h_mem_hyp_2294 : 0 ≤ H + e₀ := by linarith
  have hB : (G g : ℝ) * (1 + K) * (H + e₀) ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) :=
    mul_le_mul_of_nonneg_right hKr h_mem_hyp_2294
  refine ⟨?_, ?_, ?_⟩
  · have : (K : ℝ) * (H + e₀) ≤ G g * (1 + K) * (H + e₀) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h_mem_hyp_2294
    linarith
  · rw [abs_of_nonneg val_fld_2864]
    calc (G g : ℝ) * (H + wittSubspaceDef_118 G g m r s S e₀) ≤ G g * (H + K * (H + e₀)) := by gcongr
      _ ≤ G g * (1 + K) * (H + e₀) := by nlinarith
      _ ≤ _ := hB
  · have : (G g : ℝ) * H ≤ G g * (1 + K) * (H + e₀) := by nlinarith
    linarith

end Arithmetic2.Variants.PointBounds.PolynomialRingsNs1542
