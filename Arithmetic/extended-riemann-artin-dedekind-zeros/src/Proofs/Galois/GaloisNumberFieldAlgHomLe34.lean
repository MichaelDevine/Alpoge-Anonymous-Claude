module

public import Proofs.Galois.GaloisNumberFieldIdealEq4
public import Proofs.Prime.PrimeLogSqrtLe
public import Proofs.Galois.GaloisNumberFieldIdealLe2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs6602

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem prime_le_lem_7 (hC : AuxNs4586 (idealAlgHomPrimeDef L)) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∃ q₀ : ℕ, q₀.Prime ∧ idealAlgHomPrimeDef L 1 q₀ = 1 ∧ X ≤ q₀ ∧ (q₀ : ℝ) ≤ 2 * X := by
  obtain ⟨C, hC'⟩ := hC 0
  obtain ⟨X₀, h_step_36059⟩ := log_sqrt_le_lem_34 (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) C
    (by exact_mod_cast Fintype.card_pos)
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hX1, hlt⟩ := h_step_36059 X hX
  by_contra aux_sym_8036
  push_neg at aux_sym_8036
  have H : ∀ p : ℕ, p.Prime → X ≤ p → (p : ℝ) ≤ 2 * X → idealAlgHomPrimeDef L 1 p = 0 := by
    intro p hp h_step_55233 hp2
    by_contra h0
    have hpos : 0 < idealAlgHomPrimeDef L 1 p := lt_of_le_of_ne (le_of_alg_hom_lem_3 1 p) (Ne.symm h0)
    have h1 := aux_eq_lem_3755 hpos
    have h2 := aux_sym_8036 p hp h1 h_step_55233
    linarith
  have aux_sym_10764 := log_sqrt_le_of_prime_lem (idealAlgHomPrimeDef L) (fun c p => le_of_alg_hom_lem_3 c p)
    (fun c p => le_of_alg_hom_lem_45 c p) hX1 H
  have h2 := hC' 1 (2 * X) (by linarith)
  have h1 := hC' 1 X hX1
  rw [abs_le] at h2 h1
  have e : 2 * X / (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = 2 * (X / Fintype.card (L ≃ₐ[ℚ] L)) := by ring
  linarith [h2.1, h1.2]

end aux_sym_10207.AuxNs6602
