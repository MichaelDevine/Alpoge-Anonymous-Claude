module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart12

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

theorem abelian_heights_le_lem_374 {q : ℚ[X]} {e H : ℕ} (polynomial_rings_eq_lem_1442 : q ≠ 0) (hq : AbelianHeightsNs242 q e H)
    (F : Type) [Field F] [NumberField F] (x : F) (hx : aeval x q = 0) : ht x ≤ IsAbelianHeightsLePred68 e H := by
  have hq' := hq
  obtain ⟨m, hm0, h_log_height_le_hyp_20, -⟩ := hq
  have hH : 1 ≤ H := le_trans hm0 h_log_height_le_hyp_20
  have h1 : AbelianHeightsNs242 (1 : ℚ[X]) e H := by
    refine ⟨1, Nat.one_pos, hH, ?_, fun i => ?_⟩
    · simp
    · by_cases hi : i = 0
      · exact ⟨1, by exact_mod_cast hH, by simp [hi]⟩
      · exact ⟨0, by simp, by simp [hi, Polynomial.coeff_one]⟩
  have h := nat_deg_abs_le_of_coprime_lem_2 (p := q) (q := 1) isCoprime_one_right hq' h1 F x
  have h_step_hyp_23164 : q.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at hx
    exact polynomial_rings_eq_lem_1442 (by rw [eq_C_of_natDegree_eq_zero h0, (map_eq_zero_iff _ (algebraMap ℚ F).injective).1 hx,
      C_0])
  have h_eq_hyp_7622 : 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
  have h0 : ht (0 : F) = 0 := by simp [ht, Height.logHeight₁_zero]
  simp only [hx, map_one, div_one, h0, natDegree_one, Nat.zero_le, max_eq_left, zero_sub, abs_neg] at h
  calc ht x ≤ q.natDegree * ht x :=
        le_mul_of_one_le_left h_eq_hyp_7622 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h_step_hyp_23164)
    _ ≤ |q.natDegree * ht x| := le_abs_self _
    _ ≤ IsAbelianHeightsLePred68 e H := h

end Corollaries
