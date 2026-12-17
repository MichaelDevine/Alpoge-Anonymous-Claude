module
public import Proofs.WittVector.WittMvpolyPrimeNeZero2
public import Proofs.WittVector.WittMvpolySubmodule125

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

theorem aux_lem_21353 : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ),
      h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      aux_sym_2528 p _ K h ∈ submoduleDef_110 p K m r l (8 * (m + 1) ^ 2 : ℕ) s₀ δ := by
  obtain ⟨s, hs⟩ := aux_lem_1238
  refine ⟨s + 1, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hs l
  have h_step_32633 : ∀ i : Fin 2, 1 ≤ auxDef_2553 2 (m + 1) i := fun _ => Nat.succ_pos m
  obtain ⟨κ, hκ⟩ := mvpoly_prime_ne_zero_lem (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s)))
  refine ⟨m, κ, fun p _ K _ _ _ r hr h_step_27824 => ?_⟩
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨Q, γ, h_step_17208, hQ, h_step_50742⟩ := aux_ne_zero_lem_226 hP hP0
  have hγ : γ ≤ ((2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h_step_17208
    have hle := aux_sym_6919.1 (aux_le_lem_4791 hQ) a ha
    have heq := aux_iff_lem_956.1 h_step_50742 a ha
    push_cast at hle ⊢
    linarith
  obtain ⟨h, δ, aux_sym_8602, hh, hδ, hI⟩ :=
    hκ p h_step_27824 K (Fin 2) (auxDef_2553 2 (m + 1)) Q γ h_step_32633 (by simp) h_step_17208 h_step_50742 hγ
  refine ⟨h, δ, aux_sym_8602, hh, hδ, Submodule.span_mono ?_ (submodule_le_lem_8 h_step_50742 (mem_of_mvpoly_lem_114 h_step_32633 hh) hI)⟩
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  have hI' : 2 * (m + 1) * aux_sym_377 p 1 I ≤ ((8 * (m + 1) ^ 2 : ℕ) : ℝ) := by
    push_cast at hIc ⊢
    have hm0 : (0 : ℝ) ≤ 2 * (m + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hIc hm0]
  have hD := aux_mem_lem_893 hQ hI'
  exact ⟨_, by exact_mod_cast hD, A, hA, rfl⟩

end aux_sym_4249.AuxNs4096.aux_sym_9450
