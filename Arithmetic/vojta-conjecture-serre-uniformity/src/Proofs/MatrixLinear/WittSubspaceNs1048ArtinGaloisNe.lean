module
public import Proofs.WittSubspace.WittSubspaceNs1048PrimeExists6
public import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

theorem artin_galois_ne_zero_lem_574 : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r : ℕ), r < p → κ < p → ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      IsPolynomialRingsExistsPred102 p _ K h ∈ IsSubmoduleAbsIffPred14 p K m r l (8 * (m + 1) ^ 2 : ℕ) s₀ δ := by
  obtain ⟨s₀, hs⟩ := prime_exists_lem_6
  refine ⟨s₀ + 1, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hs l
  obtain ⟨κ, hκ⟩ := mvpoly_poly_prime_exists_lem_6 (2 * m) (2 * (8 * (m + 1) ^ 2 * (l + s₀)))
  refine ⟨m, κ, fun p _ K _ _ _ r hr hp => ?_⟩
  obtain ⟨P, hP0, hP⟩ := hm p K r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := witt_subspace_exists_lem_40 hP hP0
  have h_le_hyp_838 : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s₀)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := supp_iff_lem_50.1 (witt_subspace_le_lem_594 h1) a ha
    rw [supp_iff_lem_32.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, infPlaceFinPlaceDiscrDef, hh, hδ, hI⟩ := hκ p hp K (Fin 2) (primeDef_54 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ h_le_hyp_838
  refine ⟨h, δ, infPlaceFinPlaceDiscrDef, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (submodule_abs_exists_lem_22 hγ (witt_subspace_mem_of_mvpoly_poly_lem_142 (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hI, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have := witt_subspace_mem_lem_202 h1 (I := I) (by
    push_cast at hI ⊢
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith)
  simpa using this

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
