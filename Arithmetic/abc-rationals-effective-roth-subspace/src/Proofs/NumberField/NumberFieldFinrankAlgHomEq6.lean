import Proofs.Galois.GaloisNumberFieldMvpoly12

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs276
open NumberField IsDedekindDomain

namespace AuxNs2612

theorem aux_eq_lem_2062 {L : Type} [Field L] (v : L → ℝ) (y : L) :
    aux_sym_8528.auxDef_2750 v y = v y + max (v (1 - y)) 0 := by
  have h := max_zero_sub_max_neg_zero_eq_self (v y)
  unfold aux_sym_8528.auxDef_2750
  linarith

theorem aux_eq_zero_lem_2023 {L : Type} [Field L] [NumberField L] (w :
    aux_sym_8528.numberFieldDef_206 L)
    (q : ℕ) {y : L}
    (h : w.valuation L y = 1) : aux_sym_8528.aux_sym_4704 w q y = 0 := by
  simp [aux_sym_8528.aux_sym_4704, aux_sym_8528.aux_sym_5622, h]

theorem log_le_of_number_field_lem_12 {F : Type} [Field F] [NumberField F] (x : F) :
    aux_sym_4157.ht x ≤ aux_sym_4157.ht (1 - x) + Real.log 2 := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sub_le (1 : F) (1 - x)
  rw [sub_sub_cancel, Height.logHeight₁_one, totalWeight_eq_finrank] at h
  unfold aux_sym_4157.ht
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

end AuxNs2612

open AuxNs2612 in
theorem aux_lem_17961 : AuxNs2612 := by
  intro hP hC hH L F _ _ _ _ _ σ w τ x S hw hx0 hx1 hS
  have h_step_41279 : σ x ≠ 0 := (map_ne_zero σ).2 hx0
  have h0 := hP L w τ (σ x) hw h_step_41279
  have hh := hH hC L F σ w τ (1 - x) hw (sub_ne_zero.2 (Ne.symm hx1))
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  unfold aux_sym_8528.numberFieldRingHomAlgHomDef_2 at h0 hh
  simp only [map_sub, map_one, finsum_eq_sum_of_fintype] at h0 hh ⊢
  simp only [aux_eq_lem_2062, map_sub, map_one]
  have hA : (∑ᶠ q : Nat.Primes, ∑ g : L ≃ₐ[ℚ] L, id (aux_sym_8528.aux_sym_4704 (w q) q (g (σ x))) *
      Real.log (q : ℕ)) =
      ∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, aux_sym_8528.aux_sym_4704 (w q) q (g (σ x)) * Real.log (q : ℕ) := by
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra h_step_32101
    refine hq (Finset.sum_eq_zero fun g _ => ?_)
    simp [aux_eq_zero_lem_2023 _ _ (hS q h_step_32101 g).1]
  have hB : (∑ᶠ q : Nat.Primes, ∑ g : L ≃ₐ[ℚ] L,
      max (aux_sym_8528.aux_sym_4704 (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ)) = ∑ q ∈ S, ∑ g : L
          ≃ₐ[ℚ] L,
          max (aux_sym_8528.aux_sym_4704 (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ) := by
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra h_step_32101
    refine hq (Finset.sum_eq_zero fun g _ => ?_)
    simp [aux_eq_zero_lem_2023 _ _ (hS q h_step_32101 g).2]
  rw [hA] at h0
  rw [hB] at hh
  have hsplit : (∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L,
      (aux_sym_8528.aux_sym_4704 (w q) q (g (σ x)) + max (aux_sym_8528.aux_sym_4704 (w q) q (1 - g
          (σ x))) 0) *
        Real.log (q : ℕ)) + ∑ g : L ≃ₐ[ℚ] L,
        (-Real.log ‖τ (g (σ x))‖ + max (-Real.log ‖1 - τ (g (σ x))‖) 0) =
      ((∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, aux_sym_8528.aux_sym_4704 (w q) q (g (σ x)) * Real.log (q : ℕ)) +
          ∑ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g (σ x))‖) +
        ((∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, max (aux_sym_8528.aux_sym_4704 (w q) q (1 - g (σ x))) 0 *
            Real.log (q : ℕ)) +
          ∑ g : L ≃ₐ[ℚ] L, max (-Real.log ‖1 - τ (g (σ x))‖) 0) := by
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  have hz : (∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, aux_sym_8528.aux_sym_4704 (w q) q (g (σ x)) * Real.log (q :
      ℕ)) +
      ∑ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g (σ x))‖ = 0 := by
    simpa [div_eq_zero_iff, hn.ne'] using h0
  rw [hsplit, hz, zero_add]
  linarith [log_le_of_number_field_lem_12 x]

end aux_sym_4781.aux_sym_9190.AuxNs276
