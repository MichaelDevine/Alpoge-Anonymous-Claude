import Proofs.CoreArithmetic.WittSubspaceNs1058

open MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

namespace ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
open Arithmetic2

private theorem matrix_linear_eq_of_prime_lem_46 (p : ℕ) [Fact p.Prime] (n : ℕ) (ω : Fin 2 → ℝ) (x : CombinatoricsGraphNs4 (primeDef_54 2 n)) :
    deg_ne_lem p ω x = ω 0 * deg_ne_lem p (wittSubspaceDef_564 {0}) x + ω 1 * deg_ne_lem p (wittSubspaceDef_564 {1}) x := by
  simp [sum_eq_lem_1924, Fin.sum_univ_two, wittSubspaceDef_564]

private theorem matrix_linear_le_lem_1676 {t₀ t₁ x₀ x₁ D N : ℝ} (ht₀ : 0 ≤ t₀) (h_le_hyp_8510 : t₀ ≤ 1 / 4) (ht₁ : 0 ≤ t₁)
    (h_le_hyp_1500 : t₁ ≤ 1 / 4) (hx₀ : x₀ ≤ N - D) (hx₁ : x₁ ≤ N - D) (hx : x₀ + x₁ ≤ N) (hDN : 2 * D ≤ N) :
    t₀ * x₀ + t₁ * x₁ ≤ (t₀ + t₁) * D + (N - 2 * D) / 4 := by
  rcases le_total x₀ D with h₀ | h₀ <;> rcases le_total x₁ D with h₁ | h₁
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg ht₁ (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 h_le_hyp_1500) (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₁ (sub_nonneg.2 h₁), mul_nonneg (sub_nonneg.2 h_le_hyp_8510) (sub_nonneg.2 h₀)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h_le_hyp_8510) (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 h_le_hyp_1500)
      (sub_nonneg.2 h₁)]

private theorem matrix_linear_le_lem_536 {e m D : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e)
    (hG : 4 * (m + 1) ^ 2 * (e + 1) ≤ e * D) :
    ((e * D - 4 * (m + 1) ^ 2 * (e + 1) : ℕ) : ℝ) + (e + m + 2) ≤
      (((e + 1 : ℕ) : ℝ) - 1) * D - (((e + 1 : ℕ) : ℝ) + m + 1) * (4 * m + 3) := by
  rw [Nat.cast_sub hG]
  push_cast
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have matrix_linear_eq_zero_lem_1192 : (1 : ℝ) ≤ e := by exact_mod_cast he
  nlinarith [mul_le_mul hm' matrix_linear_eq_zero_lem_1192 zero_le_one (by linarith)]

theorem witt_subspace_eq_lem_1622 : WittSubspaceNs244 := by
  intro h_step_hyp_53834 h_step_hyp_56208 p _ K _ r m D N κ k τ hm hDN hk hτ P hP
  simp only [IsSubmoduleLePred, Submodule.mem_inf, Submodule.mem_iInf] at hP
  obtain ⟨⟨hPN, hPi⟩, h_step_hyp_25710⟩ := hP
  have hk' : (r + 2) ^ 3 * (N + 1) ≤ k := le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) hk)
  have h_le_hyp_9864 : (N : ℝ) ≤ k := by
    have : N ≤ k := le_trans (le_trans (Nat.le_succ N)
        (Nat.le_mul_of_pos_left (N + 1) (by positivity))) hk'
    exact_mod_cast this
  have h_coeff_mem_hyp_6 : matrixLinearDef_654 p K r m P ∈ IsSubmoduleAbsLePred p _ K 1 k :=
    supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 ((h_step_hyp_53834 p K r m).1 1 N P hPN) a ha).trans h_le_hyp_9864
  have h_mem_hyp_746 : matrixLinearDef_654 p K r m P ∈ IsSubmoduleAbsLePred p _ K τ (absDef_528 D N κ τ 0) := by
    refine (h_step_hyp_53834 p K r m).1 τ _ P (supp_iff_lem_50.2 fun a ha => ?_)
    have h1 := supp_iff_lem_50.1 hPN a ha
    have h0 := supp_iff_lem_50.1 (hPi 0) a ha
    have h_eq_hyp_8490 := supp_iff_lem_50.1 (hPi 1) a ha
    rw [matrix_linear_eq_of_prime_lem_46] at h1 ⊢
    rw [absDef_528]
    exact matrix_linear_le_lem_1676 (hτ _).1 (hτ _).2 (hτ _).1 (hτ _).2 (by simpa using h0) (by simpa using h_eq_hyp_8490)
      (by simpa using h1) (by exact_mod_cast hDN)
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_coeff_mem_hyp_6, h_mem_hyp_746⟩, ?_⟩)
  refine Submodule.mem_iInf _ |>.2 fun f => ?_
  beta_reduce
  simp only [null, sup_bot_eq]
  by_cases h0 : combinatoricsGraphDef_18 r m D κ 0 f = 0
  · rw [h0, pow_zero, ← one_mul (matrixLinearDef_654 p K r m P)]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) h_coeff_mem_hyp_6
  obtain ⟨v, e⟩ | i := f
  swap
  · exact absurd rfl h0
  have hG : 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) ≤ (e : ℕ) * D := by
    simp only [combinatoricsGraphDef_18] at h0; omega
  have he : 1 ≤ (e : ℕ) := by
    rcases Nat.eq_zero_or_pos (e : ℕ) with h | h
    · rw [h] at hG; simp at hG
    · exact h
  have core_arithmetic_eq_lem_15176 := h_step_hyp_25710 v ((e : ℕ) + 1) (by omega) (by omega)
  have log_height_le_lem_26 := h_step_hyp_56208 p K r m N (combinatoricsGraphDef_18 r m D κ 0 (.inl (v, e))) k v e _ P
    hk' hPN core_arithmetic_eq_lem_15176
    (by simpa [combinatoricsGraphDef_18] using matrix_linear_le_lem_536 hm he hG)
  simpa [norm_iff_lem] using log_height_le_lem_26

end ExplicitBounds.WittSubspaceNs330.WittSubspaceNs1058
