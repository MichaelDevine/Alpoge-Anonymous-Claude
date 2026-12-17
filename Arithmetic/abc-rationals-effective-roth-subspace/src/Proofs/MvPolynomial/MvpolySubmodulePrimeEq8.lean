import Proofs.General.AuxModule143

open MvPolynomial
open aux_sym_4249.AuxNs4096.aux_sym_9450

namespace aux_sym_4781.AuxNs2032.AuxNs5978
open aux_sym_5167

private theorem eq_of_prime_lem_86 (p : ℕ) [Fact p.Prime] (n : ℕ) (ω : Fin 2 → ℝ) (x : aux_sym_87 (auxDef_2553 2 n)) :
    aux_sym_377 p ω x = ω 0 * aux_sym_377 p (aux_sym_5845 {0}) x + ω 1 * aux_sym_377 p (aux_sym_5845 {1}) x := by
  simp [sum_eq_lem_677, Fin.sum_univ_two, aux_sym_5845]

private theorem aux_le_lem_7218 {t₀ t₁ x₀ x₁ D N : ℝ} (ht₀ : 0 ≤ t₀) (h_step_30439 : t₀ ≤ 1 / 4) (ht₁ : 0 ≤ t₁)
    (h_step_5523 : t₁ ≤ 1 / 4) (hx₀ : x₀ ≤ N - D) (hx₁ : x₁ ≤ N - D) (hx : x₀ + x₁ ≤ N) (hDN : 2 * D ≤ N) :
    t₀ * x₀ + t₁ * x₁ ≤ (t₀ + t₁) * D + (N - 2 * D) / 4 := by
  rcases le_total x₀ D with h₀ | h₀ <;> rcases le_total x₁ D with h₁ | h₁
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg ht₁ (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 h_step_5523) (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₁ (sub_nonneg.2 h₁), mul_nonneg (sub_nonneg.2 h_step_30439) (sub_nonneg.2 h₀)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h_step_30439) (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 h_step_5523)
      (sub_nonneg.2 h₁)]

private theorem aux_sym_2476 {e m D : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e)
    (hG : 4 * (m + 1) ^ 2 * (e + 1) ≤ e * D) :
    ((e * D - 4 * (m + 1) ^ 2 * (e + 1) : ℕ) : ℝ) + (e + m + 2) ≤
      (((e + 1 : ℕ) : ℝ) - 1) * D - (((e + 1 : ℕ) : ℝ) + m + 1) * (4 * m + 3) := by
  rw [Nat.cast_sub hG]
  push_cast
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have aux_sym_7719 : (1 : ℝ) ≤ e := by exact_mod_cast he
  nlinarith [mul_le_mul hm' aux_sym_7719 zero_le_one (by linarith)]

theorem aux_lem_15182 : AuxNs1623 := by
  intro h_step_47652 h_step_49761 p _ K _ r m D N κ k τ hm hDN hk hτ P hP
  simp only [submoduleIInfDef, Submodule.mem_inf, Submodule.mem_iInf] at hP
  obtain ⟨⟨hPN, hPi⟩, h_step_22719⟩ := hP
  have hk' : (r + 2) ^ 3 * (N + 1) ≤ k := le_trans (Nat.le_add_right _ _)
    (le_trans (Nat.le_add_right _ _) hk)
  have h_step_35146 : (N : ℝ) ≤ k := by
    have : N ≤ k := le_trans (le_trans (Nat.le_succ N)
        (Nat.le_mul_of_pos_left (N + 1) (by positivity))) hk'
    exact_mod_cast this
  have h_step_17065 : auxDef_5853 p K r m P ∈ submoduleDef_45 p _ K 1 k :=
    aux_sym_6919.2 fun a ha => (aux_sym_6919.1 ((h_step_47652 p K r m).1 1 N P hPN) a ha).trans h_step_35146
  have h_step_9247 : auxDef_5853 p K r m P ∈ submoduleDef_45 p _ K τ (auxDef_13068 D N κ τ 0) := by
    refine (h_step_47652 p K r m).1 τ _ P (aux_sym_6919.2 fun a ha => ?_)
    have h1 := aux_sym_6919.1 hPN a ha
    have h0 := aux_sym_6919.1 (hPi 0) a ha
    have h_step_48525 := aux_sym_6919.1 (hPi 1) a ha
    rw [eq_of_prime_lem_86] at h1 ⊢
    rw [auxDef_13068]
    exact aux_le_lem_7218 (hτ _).1 (hτ _).2 (hτ _).1 (hτ _).2 (by simpa using h0) (by simpa using h_step_48525)
      (by simpa using h1) (by exact_mod_cast hDN)
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_step_17065, h_step_9247⟩, ?_⟩)
  refine Submodule.mem_iInf _ |>.2 fun f => ?_
  beta_reduce
  simp only [null, sup_bot_eq]
  by_cases h0 : aux_sym_203 r m D κ 0 f = 0
  · rw [h0, pow_zero, ← one_mul (auxDef_5853 p K r m P)]
    exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) h_step_17065
  obtain ⟨v, e⟩ | i := f
  swap
  · exact absurd rfl h0
  have hG : 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) ≤ (e : ℕ) * D := by
    simp only [aux_sym_203] at h0; omega
  have he : 1 ≤ (e : ℕ) := by
    rcases Nat.eq_zero_or_pos (e : ℕ) with h | h
    · rw [h] at hG; simp at hG
    · exact h
  have aux_sym_6589 := h_step_22719 v ((e : ℕ) + 1) (by omega) (by omega)
  have aux_sym_2075 := h_step_49761 p K r m N (aux_sym_203 r m D κ 0 (.inl (v, e))) k v e _ P
    hk' hPN aux_sym_6589
    (by simpa [aux_sym_203] using aux_sym_2476 hm he hG)
  simpa [aux_sym_195] using aux_sym_2075

end aux_sym_4781.AuxNs2032.AuxNs5978
