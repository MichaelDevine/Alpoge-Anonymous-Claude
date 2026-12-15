import Proofs.WittSubspace.CoreArithmeticNs138Matrix532Part2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
open NumberField IsDedekindDomain

namespace AbelianHeightsNs222

theorem abelian_heights_eq_lem_362 {L : Type} [Field L] (v : L → ℝ) (y : L) :
    WittSubspaceNs940.linearRecurrenceDef_36 v y = v y + max (v (1 - y)) 0 := by
  have h := max_zero_sub_max_neg_zero_eq_self (v y)
  unfold WittSubspaceNs940.linearRecurrenceDef_36
  linarith

theorem abelian_heights_eq_zero_of_val_lem_8 {L : Type} [Field L] [NumberField L] (w :
    WittSubspaceNs940.primeSpectrumDef_62 L)
    (q : ℕ) {y : L}
    (h : w.valuation L y = 1) : WittSubspaceNs940.wittSubspaceDef_478 w q y = 0 := by
  simp [WittSubspaceNs940.wittSubspaceDef_478, WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6, h]

theorem log_le_lem_422 {F : Type} [Field F] [NumberField F] (x : F) :
    AbcStatement.ht x ≤ AbcStatement.ht (1 - x) + Real.log 2 := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sub_le (1 : F) (1 - x)
  rw [sub_sub_cancel, Height.logHeight₁_one, totalWeight_eq_finrank] at h
  unfold AbcStatement.ht
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

end AbelianHeightsNs222

open AbelianHeightsNs222 in
theorem abelian_heights_ne_zero_lem_212 : AbelianHeightsNs222 := by
  intro hP hC hH L F _ _ _ _ _ σ w τ x S hw hx0 hx1 hS
  have h_le_hyp_11494 : σ x ≠ 0 := (map_ne_zero σ).2 hx0
  have h0 := hP L w τ (σ x) hw h_le_hyp_11494
  have hh := hH hC L F σ w τ (1 - x) hw (sub_ne_zero.2 (Ne.symm hx1))
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  unfold WittSubspaceNs940.logPrimeCardDef at h0 hh
  simp only [map_sub, map_one, finsum_eq_sum_of_fintype] at h0 hh ⊢
  simp only [abelian_heights_eq_lem_362, map_sub, map_one]
  have hA : (∑ᶠ q : Nat.Primes, ∑ g : L ≃ₐ[ℚ] L, id (WittSubspaceNs940.wittSubspaceDef_478 (w q) q (g (σ x))) *
      Real.log (q : ℕ)) =
      ∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, WittSubspaceNs940.wittSubspaceDef_478 (w q) q (g (σ x)) * Real.log (q : ℕ) := by
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra h_mem_hyp_2486
    refine hq (Finset.sum_eq_zero fun g _ => ?_)
    simp [abelian_heights_eq_zero_of_val_lem_8 _ _ (hS q h_mem_hyp_2486 g).1]
  have hB : (∑ᶠ q : Nat.Primes, ∑ g : L ≃ₐ[ℚ] L,
      max (WittSubspaceNs940.wittSubspaceDef_478 (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ)) = ∑ q ∈ S, ∑ g : L
          ≃ₐ[ℚ] L,
          max (WittSubspaceNs940.wittSubspaceDef_478 (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ) := by
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra h_mem_hyp_2486
    refine hq (Finset.sum_eq_zero fun g _ => ?_)
    simp [abelian_heights_eq_zero_of_val_lem_8 _ _ (hS q h_mem_hyp_2486 g).2]
  rw [hA] at h0
  rw [hB] at hh
  have hsplit : (∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L,
      (WittSubspaceNs940.wittSubspaceDef_478 (w q) q (g (σ x)) + max (WittSubspaceNs940.wittSubspaceDef_478 (w q) q (1 - g
          (σ x))) 0) *
        Real.log (q : ℕ)) + ∑ g : L ≃ₐ[ℚ] L,
        (-Real.log ‖τ (g (σ x))‖ + max (-Real.log ‖1 - τ (g (σ x))‖) 0) =
      ((∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, WittSubspaceNs940.wittSubspaceDef_478 (w q) q (g (σ x)) * Real.log (q : ℕ)) +
          ∑ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g (σ x))‖) +
        ((∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, max (WittSubspaceNs940.wittSubspaceDef_478 (w q) q (1 - g (σ x))) 0 *
            Real.log (q : ℕ)) +
          ∑ g : L ≃ₐ[ℚ] L, max (-Real.log ‖1 - τ (g (σ x))‖) 0) := by
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  have hz : (∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, WittSubspaceNs940.wittSubspaceDef_478 (w q) q (g (σ x)) * Real.log (q :
      ℕ)) +
      ∑ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g (σ x))‖ = 0 := by
    simpa [div_eq_zero_iff, hn.ne'] using h0
  rw [hsplit, hz, zero_add]
  linarith [log_le_lem_422 x]

end ExplicitBounds.PolynomialRingsNs1930.CoreArithmeticNs138
