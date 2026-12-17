import Proofs.NumberField.NumberFieldPlaceMvpoly33

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs4486
open aux_sym_5167.V.AuxNs391
open aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs5910 (aux_le_lem_8986 aux_le_lem_4309)

namespace AuxNs4952

theorem aux_le_lem_8307 (M g : ℕ) : 1 ≤ AuxNs333.auxDef_6344 M g := by
  unfold AuxNs333.auxDef_6344
  exact Nat.one_le_pow _ _ (by omega)

theorem aux_le_lem_8297 (P E AuxStruct114 H e₀ S : ℝ) (hP : 1 ≤ P) (hE : 1 ≤ E) (hH : 1 ≤ H) (he₀ : 0 ≤ e₀)
    (hS : 0 ≤ S) (h_step_50900 : S ≤ AuxStruct114 * (AuxStruct114 * H)) :
    0 ≤ P * (E * (1 + S) + e₀) ∧ P * (E * (1 + S) + e₀) ≤ P * E * (1 + AuxStruct114 ^ 2) * (H + e₀) := by
  have h_step_36498 : 1 ≤ P * E := one_le_mul_of_one_le_of_one_le hP hE
  have hS' : 1 + S ≤ (1 + AuxStruct114 ^ 2) * H := by nlinarith
  have aux_sym_7803 : 1 ≤ 1 + AuxStruct114 ^ 2 := by nlinarith
  refine ⟨by positivity, ?_⟩
  have h1 : P * E * (1 + S) ≤ P * E * ((1 + AuxStruct114 ^ 2) * H) :=
    mul_le_mul_of_nonneg_left hS' (by linarith)
  have h2 : P * e₀ ≤ P * E * (1 + AuxStruct114 ^ 2) * e₀ := by
    have : P ≤ P * E * (1 + AuxStruct114 ^ 2) := by nlinarith
    exact mul_le_mul_of_nonneg_right this he₀
  nlinarith

end AuxNs4952

open AuxNs4952 in
theorem aux_lem_5450 : AuxNs4952 := by
  intro a G G' h g m r s H e₀ S hs ha hH he₀ hS h_step_50900
  have hK : G g * (1 + (auxDef_1292 G g m r s + 2) ^ 6 *
      AuxNs333.auxDef_6344 (G (G (G g))) (G (G (G g))) ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g :=
    aux_le_lem_8986 h g m r s hs ha
  have aux_sym_10470 := aux_le_lem_8307 (G (G (G g))) (G (G (G g)))
  have h_step_2695 : (1000 : ℝ) ≤ G g := by exact_mod_cast aux_le_lem_4309 h.1 g
  set N := auxDef_1292 G g m r s
  set aux_sym_5370 := AuxNs333.auxDef_6344 (G (G (G g))) (G (G (G g)))
  set K : ℕ := (N + 2) ^ 6 * aux_sym_5370 ^ 3 * (1 + G g ^ 2) with h_step_19517
  have hKr : (G g : ℝ) * (1 + K) ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast hK
  have hT : aux_sym_1005 G g m r s S e₀ = ((N : ℝ) + 2) ^ 6 * ((aux_sym_5370 : ℝ) ^ 3 * (1 + S) + e₀) := rfl
  obtain ⟨aux_sym_4786, hTK⟩ := aux_le_lem_8297 (((N : ℝ) + 2) ^ 6) ((aux_sym_5370 : ℝ) ^ 3) (G g) H e₀ S
    (one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))
    (one_le_pow₀ (by exact_mod_cast aux_sym_10470)) hH he₀ hS h_step_50900
  have aux_sym_5082 : ((N : ℝ) + 2) ^ 6 * (aux_sym_5370 : ℝ) ^ 3 * (1 + (G g : ℝ) ^ 2) = K := by rw [h_step_19517]; push_cast; ring
  rw [aux_sym_5082, ← hT] at hTK
  rw [← hT] at aux_sym_4786
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have h_step_29811 : 0 ≤ H + e₀ := by linarith
  have hB : (G g : ℝ) * (1 + K) * (H + e₀) ≤ ((2 ^ G' g : ℕ) : ℝ) * (H + e₀) :=
    mul_le_mul_of_nonneg_right hKr h_step_29811
  refine ⟨?_, ?_, ?_⟩
  · have : (K : ℝ) * (H + e₀) ≤ G g * (1 + K) * (H + e₀) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h_step_29811
    linarith
  · rw [abs_of_nonneg aux_sym_4786]
    calc (G g : ℝ) * (H + aux_sym_1005 G g m r s S e₀) ≤ G g * (H + K * (H + e₀)) := by gcongr
      _ ≤ G g * (1 + K) * (H + e₀) := by nlinarith
      _ ≤ _ := hB
  · have : (G g : ℝ) * H ≤ G g * (1 + K) * (H + e₀) := by nlinarith
    linarith

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs4486
