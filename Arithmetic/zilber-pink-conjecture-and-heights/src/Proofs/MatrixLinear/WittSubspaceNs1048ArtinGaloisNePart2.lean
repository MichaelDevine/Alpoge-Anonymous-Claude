module
public import Proofs.WittSubspace.WittSubspaceNs1048PrimeExists6Part2
public import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

theorem artin_galois_ne_zero_lem_574 : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ),
      h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      IsPolynomialRingsExistsPred102 p _ K h ∈ IsSubmoduleAbsIffPred14 p K m r l (8 * (m + 1) ^ 2 : ℕ) s₀ δ := by
  obtain ⟨s, hs⟩ := prime_exists_lem_6
  refine ⟨s + 1, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hs l
  have h_lin_indep_not_hyp : ∀ i : Fin 2, 1 ≤ primeDef_54 2 (m + 1) i := fun _ => Nat.succ_pos m
  obtain ⟨κ, hκ⟩ := mvpoly_poly_prime_exists_lem_6 (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s)))
  refine ⟨m, κ, fun p _ K _ _ _ r hr h_step_hyp_31548 => ?_⟩
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨Q, γ, h_ne_zero_hyp_604, hQ, h_step_hyp_57330⟩ := witt_subspace_exists_lem_40 hP hP0
  have hγ : γ ≤ ((2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) : ℝ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h_ne_zero_hyp_604
    have hle := supp_iff_lem_50.1 (witt_subspace_le_lem_594 hQ) a ha
    have heq := supp_iff_lem_32.1 h_step_hyp_57330 a ha
    push_cast at hle ⊢
    linarith
  obtain ⟨h, δ, infPlaceFinPlaceDiscrDef, hh, hδ, hI⟩ :=
    hκ p h_step_hyp_31548 K (Fin 2) (primeDef_54 2 (m + 1)) Q γ h_lin_indep_not_hyp (by simp) h_ne_zero_hyp_604 h_step_hyp_57330 hγ
  refine ⟨h, δ, infPlaceFinPlaceDiscrDef, hh, hδ, Submodule.span_mono ?_ (submodule_abs_exists_lem_22 h_step_hyp_57330 (witt_subspace_mem_of_mvpoly_poly_lem_142 h_lin_indep_not_hyp hh) hI)⟩
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  have hI' : 2 * (m + 1) * deg_ne_lem p 1 I ≤ ((8 * (m + 1) ^ 2 : ℕ) : ℝ) := by
    push_cast at hIc ⊢
    have hm0 : (0 : ℝ) ≤ 2 * (m + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hIc hm0]
  have hD := witt_subspace_mem_lem_202 hQ hI'
  exact ⟨_, by exact_mod_cast hD, A, hA, rfl⟩

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
