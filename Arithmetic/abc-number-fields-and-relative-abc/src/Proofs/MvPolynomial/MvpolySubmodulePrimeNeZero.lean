module
public import Proofs.WittVector.WittMvpolyPrimeNeZero
public import Proofs.WittVector.WittMvpolySubmodule34

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

theorem aux_lem_21353 : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r : ℕ), r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      aux_sym_2528 p _ K h ∈ submoduleDef_110 p K m r l (8 * (m + 1) ^ 2 : ℕ) s₀ δ := by
  obtain ⟨s₀, hs⟩ := aux_lem_1238
  refine ⟨s₀ + 1, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hs l
  obtain ⟨κ, hκ⟩ := mvpoly_prime_ne_zero_lem (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s₀)))
  refine ⟨m, κ, fun p _ K _ _ _ r hr hp => ?_⟩
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := aux_ne_zero_lem_226 hP hP0
  have h_step_3007 : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s₀)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := aux_sym_6919.1 (aux_le_lem_4791 h1) a ha
    rw [aux_iff_lem_956.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, aux_sym_8602, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (auxDef_2553 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ h_step_3007
  refine ⟨h, δ, aux_sym_8602, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (submodule_le_lem_8 hγ (mem_of_mvpoly_lem_114 (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := aux_mem_lem_893 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end aux_sym_4249.AuxNs4096.aux_sym_9450
