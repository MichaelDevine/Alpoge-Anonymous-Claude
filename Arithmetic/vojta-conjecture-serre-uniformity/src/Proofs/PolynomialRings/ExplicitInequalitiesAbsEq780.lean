module
public import Proofs.PolynomialRings.ExplicitInequalitiesMvpolyPolyPrime
import all Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

theorem abs_eq_lem_780 : IsMvpolyPolyPrimeExistsPred66 := by
  intro S
  induction S with
  | zero =>
    intro N₁ p _ _ K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, h_le_hyp_10204, rfl⟩ := mvpoly_poly_exists_lem_216 h1 hQ hγ
    exact ⟨h, δ, hh, hδ, Nat.cast_le.1 (h_le_hyp_10204.trans_le hN), PolynomialRingsNs1992.witt_subspace_mem_lem_512 (by positivity) _⟩
  | succ S ih =>
    intro N₁ p _ hp K _ _ _ ι _ _ dep Q γ h0 hS hQ hγ hN
    change max N₁ (absDef_42 S ((N₁ + 1) * N₁)) < p at hp
    change ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ max N₁ (absDef_42 S ((N₁ + 1) * N₁)) ∧ _
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, h_le_hyp_10204, rfl⟩ := mvpoly_poly_exists_lem_216 h1 hQ hγ
      exact ⟨h, δ, hh, hδ, le_max_of_le_left (Nat.cast_le.1 (h_le_hyp_10204.trans_le hN)), PolynomialRingsNs1992.witt_subspace_mem_lem_512 (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := witt_subspace_exists_lem_194 polynomial_rings_mem_of_mvpoly_poly_lem_170 hQ hγ hN ((le_max_left _ _).trans_lt hp)
    obtain ⟨hle, h_deriv_hyp_28, hS'⟩ := PolynomialRingsNs1992.sum_le_lem_730 h0 polynomial_rings_mem_of_mvpoly_poly_lem_170 hS
    obtain ⟨h, δ, hh, hδ, h_step_hyp_25952, hb⟩ := ih ((N₁ + 1) * N₁) p ((le_max_right _ _).trans_lt hp) K ι _ Q' γ' h_deriv_hyp_28 hS' hQ'
      hγ' hN'
    refine ⟨h, δ, hh, hδ, le_max_of_le_right h_step_hyp_25952, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← witt_subspace_eq_of_mvpoly_poly_lem_432 hle h_deriv_hyp_28 h, h2]
    exact ideal_le_lem_6 hD (witt_subspace_mem_lem_618 hle hb)

end Arithmetic2.WittSubspaceWeightNs10.ExplicitInequalities
