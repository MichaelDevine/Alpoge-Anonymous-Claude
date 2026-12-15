import Proofs.AbelianHeights.PolynomialRingsNs70MvpolyPoly92

namespace Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs70
open MvPolynomial WittSubspaceNs424

namespace PolynomialRingsNs540

theorem convex_measure_le_lem_1580 {ι B : Type} [DecidableEq B] {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (hmn : m ≤ n)
    (hG : ConvexMeasurePermNs β m G) : ConvexMeasurePermNs β n G :=
  ⟨hG.1, hG.2.1.trans hmn, fun α => (hG.2.2 α).trans hmn⟩

theorem deriv_sum_eq_of_mvpoly_poly_lem_114 {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F] {β : τ → Bool} {x : τ → F} {n : ℕ}
    {S : MatrixLinearStateNs β x n} {v : τ → τ → F} (core_arithmetic_eq_lem_15176 : S.Dual v) {s : τ} (hs : s ∉ S.D) {G : MvPolynomial τ ℤ}
    (hG : ∀ l ∈ G.vars, l ∉ S.D) :
    ∑ l, v s l * aeval x (pderiv l G) = aeval x (pderiv s G) := by
  rw [Finset.sum_eq_single s]
  · simp [(core_arithmetic_eq_lem_15176 s hs).1 s hs]
  · intro l _ hls
    by_cases hl : l ∈ G.vars
    · simp [(core_arithmetic_eq_lem_15176 s hs).1 l (hG l hl), Ne.symm hls]
    · rw [pderiv_eq_zero_of_notMem_vars hl, map_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ s) h

end PolynomialRingsNs540

open PolynomialRingsNs540 in
theorem polynomial_rings_eq_lem_610 : PolynomialRingsNs540 := by
  intro hAdd h_step_hyp_55670 τ F _ _ _ _ β x N E S v H core_arithmetic_eq_lem_15176 hH hHs h_supp_mem_hyp_54 hx
  obtain ⟨H', s, hs, h_ne_zero_hyp_400, h_step_hyp_324, hx', hd, hbase⟩ := h_step_hyp_55670 τ F β x E H hH hHs hx
  have h_eq_hyp_5872 : s ∉ S.D := h_supp_mem_hyp_54 s hs
  refine ⟨s, h_eq_hyp_5872, hAdd τ F β x N _ S v H' s core_arithmetic_eq_lem_15176 (Nat.le_add_right _ _) (convex_measure_le_lem_1580 (Nat.le_add_left _ _) h_step_hyp_324) hx'
    h_eq_hyp_5872 ?_ hbase⟩
  rw [deriv_sum_eq_of_mvpoly_poly_lem_114 core_arithmetic_eq_lem_15176 h_eq_hyp_5872 fun l hl => h_supp_mem_hyp_54 l (h_ne_zero_hyp_400 hl)]
  exact hd

end Arithmetic2.AbelianHeightsStateNs.PolynomialRingsNs70
