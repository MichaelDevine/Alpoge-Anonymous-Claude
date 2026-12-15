import Proofs.PolynomialRings.WittSubspaceComplexNsLogNorm
import Proofs.PolynomialRings.PolynomialRingsNs1436SubmoduleIff
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal

section

noncomputable section

namespace ExplicitBounds.WittSubspaceComplexNs

open NumberField UniqueFactorizationMonoid
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (IsSubmoduleIffPred ex matrix_linear_exists_of_poly_lem)

private theorem polynomial_rings_le_lem_742 {r v : ℕ} (core_arithmetic_eq_lem_15176 : 0 < v) : ex r (IsSubmoduleIffPred r v) * matrix_linear_exists_of_poly_lem r v ≤ v := by
  unfold ex IsSubmoduleIffPred matrix_linear_exists_of_poly_lem
  split_ifs with h₁ h₂ <;> simp_all [Fin.ext_iff, Nat.mul_div_le]

private theorem polynomial_rings_le_lem_1594 {r v : ℕ} (hr : 1 ≤ r) (core_arithmetic_eq_lem_15176 : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (IsSubmoduleIffPred r v) : ℝ) - 1) * matrix_linear_exists_of_poly_lem r v := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  unfold ex IsSubmoduleIffPred matrix_linear_exists_of_poly_lem
  split_ifs with h₁ h₂
  · simp_all [Fin.ext_iff]
  · simp only [Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · have h₃ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₄ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast (not_le.1 h₁).le
    have h₅ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith [(Nat.cast_div_le : ((v / r : ℕ) : ℝ) ≤ v / r)]
  · simp_all

private theorem ideal_norm_ideal_log_mem_lem_4 {F : Type} [Field F] [NumberField F]
    (t : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ) (ht : ∀ P ∈ t, P ≠ ⊥) :
    Real.log (Ideal.absNorm (∏ P ∈ t, P ^ e P) : ℝ) =
      ∑ P ∈ t, (e P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod fun P hP ↦ pow_ne_zero _ (by simpa [Ideal.absNorm_eq_zero_iff] using ht P hP)]
  simp [Real.log_pow]

theorem ideal_norm_ideal_log_le_lem_6 {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 2 ≤ r)
    (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ U : Fin (r ^ 2 + 1) → Ideal (𝓞 F), (∏ j, U j ^ ex r j) ∣ I ∧
      (1 - 2 / (r : ℝ)) * Real.log (Ideal.absNorm I : ℝ) - idealNormIdealLogDef_6 I ≤
        ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (U j) : ℝ) := by
  classical
  set s := (normalizedFactors I).toFinset with hs
  set v : Ideal (𝓞 F) → ℕ := fun P ↦ (normalizedFactors I).count P
  have core_arithmetic_eq_lem_15176 : ∀ P ∈ s, 0 < v P := fun P hP ↦ Multiset.count_pos.2 (Multiset.mem_toFinset.1 hP)
  have hs0 : ∀ P ∈ s, P ≠ ⊥ := fun P hP ↦
    (prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP)).ne_zero
  have h_step_hyp_59778 : ∏ P ∈ s, P ^ v P = I := by
    rw [← Finset.prod_multiset_count]
    exact associated_iff_eq.1 (prod_normalizedFactors hI)
  refine ⟨fun j ↦ ∏ P ∈ s with IsSubmoduleIffPred r (v P) = j, P ^ matrix_linear_exists_of_poly_lem r (v P), ?_, ?_⟩
  · calc ∏ j, (∏ P ∈ s with IsSubmoduleIffPred r (v P) = j, P ^ matrix_linear_exists_of_poly_lem r (v P)) ^ ex r j
        = ∏ P ∈ s, P ^ (ex r (IsSubmoduleIffPred r (v P)) * matrix_linear_exists_of_poly_lem r (v P)) := by
          rw [← Finset.prod_fiberwise s (fun P ↦ IsSubmoduleIffPred r (v P))]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun P hP ↦ ?_
          rw [(Finset.mem_filter.1 hP).2, ← pow_mul, mul_comm]
      _ ∣ ∏ P ∈ s, P ^ v P :=
          Finset.prod_dvd_prod_of_dvd _ _ fun P hP ↦ pow_dvd_pow _ (polynomial_rings_le_lem_742 (core_arithmetic_eq_lem_15176 P hP))
      _ = I := h_step_hyp_59778
  · have h_log_hyp_340 : Real.log (Ideal.absNorm I : ℝ) =
        ∑ P ∈ s, (v P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
      rw [← ideal_norm_ideal_log_mem_lem_4 s v hs0, h_step_hyp_59778]
    have h_log_le_hyp_1198 : ∑ j, ((ex r j : ℝ) - 1) *
        Real.log (Ideal.absNorm (∏ P ∈ s with IsSubmoduleIffPred r (v P) = j, P ^ matrix_linear_exists_of_poly_lem r (v P)) : ℝ) =
        ∑ P ∈ s, ((ex r (IsSubmoduleIffPred r (v P)) : ℝ) - 1) *
          ((matrix_linear_exists_of_poly_lem r (v P) : ℝ) * Real.log (Ideal.absNorm P : ℝ)) := by
      rw [← Finset.sum_fiberwise s (fun P ↦ IsSubmoduleIffPred r (v P))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ideal_norm_ideal_log_mem_lem_4 _ _ fun P hP ↦ hs0 P (Finset.mem_filter.1 hP).1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      rw [(Finset.mem_filter.1 hP).2]
    rw [h_log_le_hyp_1198, h_log_hyp_340, idealNormIdealLogDef_6, ← hs, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP ↦ ?_
    have h₁ := polynomial_rings_le_lem_1594 (by omega : 1 ≤ r) (core_arithmetic_eq_lem_15176 P hP)
    have h₂ : 0 ≤ Real.log (Ideal.absNorm P : ℝ) := Real.log_natCast_nonneg _
    linarith [mul_le_mul_of_nonneg_right h₁ h₂]

end ExplicitBounds.WittSubspaceComplexNs
