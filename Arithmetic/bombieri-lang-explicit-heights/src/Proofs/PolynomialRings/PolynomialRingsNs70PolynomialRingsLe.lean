import Proofs.AbelianHeights.PolynomialRingsNs70MvpolyPoly92

namespace Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs70
open MvPolynomial

namespace PolynomialRingsNs2066

theorem polynomial_rings_le_lem_920 (e : ℕ → ℕ) (U j : ℕ) : abelianHeightsDef_772 e U (j + 1) = submodule_mem_lem_284 e (abelianHeightsDef_772 e U j) :=
  Function.iterate_succ_apply' _ _ _

theorem mvpoly_poly_abs_le_lem_32 (e : ℕ → ℕ) (U j : ℕ) : abelianHeightsDef_772 e U j ≤ abelianHeightsDef_772 e U (j + 1) := by
  rw [polynomial_rings_le_lem_920]
  exact Nat.le_add_right _ _

theorem polynomial_rings_prop_of_mvpoly_poly_lem_582 (e : ℕ → ℕ) (U : ℕ) : ∀ j, U ≤ abelianHeightsDef_772 e U j
  | 0 => le_rfl
  | j + 1 => (polynomial_rings_prop_of_mvpoly_poly_lem_582 e U j).trans (mvpoly_poly_abs_le_lem_32 e U j)

theorem core_arithmetic_le_lem_6308 {ι B : Type} [DecidableEq B] {β : ι → B} {n n' : ℕ} {G : MvPolynomial ι ℤ} (h : n ≤ n')
    (hG : WittSubspaceNs424.ConvexMeasurePermNs β n G) : WittSubspaceNs424.ConvexMeasurePermNs β n' G :=
  ⟨hG.1, hG.2.1.trans h, fun α => (hG.2.2 α).trans h⟩

end PolynomialRingsNs2066

open PolynomialRingsNs2066 in
theorem polynomial_rings_eq_lem_532 : PolynomialRingsNs2066 := by
  intro hAdd h_step_hyp_15928 τ F _ _ _ _ β x e U j S v ι ρ core_arithmetic_eq_lem_15176 hcard hmax h_step_hyp_47216 witt_subspace_eq_zero_lem_174
  refine ⟨fun s hs hβ i => ?_, ?_⟩
  · by_contra coeff_ne_zero_of_val_lem
    obtain ⟨S', hS'⟩ := hAdd τ F β x _ _ S v (ρ i) s core_arithmetic_eq_lem_15176 (mvpoly_poly_abs_le_lem_32 e U j)
      (core_arithmetic_le_lem_6308 (polynomial_rings_prop_of_mvpoly_poly_lem_582 e U (j + 1)) (h_step_hyp_47216 i)) (witt_subspace_eq_zero_lem_174 i) hs coeff_ne_zero_of_val_lem (fun h => by simp [hβ] at h)
    exact hmax S' (by rw [hS', Finset.card_insert_of_notMem hs, hcard])
  · rintro ⟨H, hH, hHs, h_step_hyp_55882, h_step_hyp_45232⟩
    obtain ⟨s, hs, S', hS'⟩ := h_step_hyp_15928 τ F β x _ _ S v H core_arithmetic_eq_lem_15176 hH hHs h_step_hyp_55882 h_step_hyp_45232
    rw [polynomial_rings_le_lem_920] at hmax
    exact hmax S' (by rw [hS', Finset.card_insert_of_notMem hs, hcard])

end Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs70
