module

public import Proofs.ArtinGalois.ArtinGaloisNs3036IdealCardLt
public import Proofs.CombinatoricsGraph.ArtinGaloisNs3036GroupCombinatoricsGraphLe
public import Proofs.ArtinGalois.ArtinGaloisNs3036GaloisLe

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs3036

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem prime_le_lem_46 (hC : ArtinGaloisNs2122 (idealDiscrPrimeDef L)) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∃ q₀ : ℕ, q₀.Prime ∧ idealDiscrPrimeDef L 1 q₀ = 1 ∧ X ≤ q₀ ∧ (q₀ : ℝ) ≤ 2 * X := by
  obtain ⟨C, hC'⟩ := hC 0
  obtain ⟨X₀, h_step_hyp_40824⟩ := log_sqrt_le_lem_20 (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) C
    (by exact_mod_cast Fintype.card_pos)
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hX1, hlt⟩ := h_step_hyp_40824 X hX
  by_contra coeff_ne_zero_of_val_lem
  push_neg at coeff_ne_zero_of_val_lem
  have H : ∀ p : ℕ, p.Prime → X ≤ p → (p : ℝ) ≤ 2 * X → idealDiscrPrimeDef L 1 p = 0 := by
    intro p hp h_le_hyp_15196 hp2
    by_contra h0
    have hpos : 0 < idealDiscrPrimeDef L 1 p := lt_of_le_of_ne (galois_le_lem 1 p) (Ne.symm h0)
    have h1 := ideal_card_lt_lem hpos
    have h2 := coeff_ne_zero_of_val_lem p hp h1 h_le_hyp_15196
    linarith
  have mvpoly_poly_ideal_exists_lem_42 := log_sqrt_le_of_prime_lem (idealDiscrPrimeDef L) (fun c p => galois_le_lem c p)
    (fun c p => ideal_abs_le_lem_2 c p) hX1 H
  have h2 := hC' 1 (2 * X) (by linarith)
  have h1 := hC' 1 X hX1
  rw [abs_le] at h2 h1
  have e : 2 * X / (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = 2 * (X / Fintype.card (L ≃ₐ[ℚ] L)) := by ring
  linarith [h2.1, h1.2]

end ArtinDedekindLSeries.ArtinGaloisNs3036
