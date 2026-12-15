import Mathlib
import Proofs.WittSubspace.AbelianHeightsNs16PolynomialRingsNs244
import Proofs.CombinatoricsGraph.MatrixLinearNs184ArtinGaloisNs714

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

open Polynomial

namespace C

theorem combinatorics_graph_eq_lem_5000 : MatrixLinearNs184.AbelianHeightsNs16.ArtinGaloisNs714 := by
  intro L _ _ m towerBound h_submodule_mem_hyp_12
  classical
  obtain ⟨⟨hfin, hcard⟩, h_step_hyp_26934⟩ := MatrixLinearNs184.ArtinGaloisNs714 h_submodule_mem_hyp_12
  have coeff_ne_zero_of_val_lem : towerBound ≠ 0 := h_submodule_mem_hyp_12.1.ne_zero
  have hlc : towerBound.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 coeff_ne_zero_of_val_lem
  refine ⟨towerBound.leadingCoeff.roots.toFinset ∪ hfin.toFinset.image Prod.fst, ?_, ?_⟩
  · have h1 : towerBound.leadingCoeff.roots.toFinset.card ≤ m :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        ((C.coeff_nat_deg_iff_lem_6.mp le_rfl towerBound.natDegree).trans h_submodule_mem_hyp_12.2.2.1))
    have h2 : (hfin.toFinset.image Prod.fst).card ≤ 2 * m ^ 3 :=
      Finset.card_image_le.trans (by rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard)
    have := Finset.card_union_le towerBound.leadingCoeff.roots.toFinset (hfin.toFinset.image Prod.fst)
    omega
  · intro x hx mvpoly_poly_submodule_exists_lem_6
    rw [Finset.mem_union, not_or] at hx
    have h_step_hyp_15620 : towerBound.leadingCoeff.eval x ≠ 0 := fun h0 =>
      hx.1 (Multiset.mem_toFinset.2 ((mem_roots hlc).2 h0))
    have hno : ∀ y, (x, y) ∈ polyAbsDef towerBound → (x, y) ∉ polyAbsDef (derivative towerBound) := fun y h1 h2 =>
      hx.2 (Finset.mem_image.2 ⟨(x, y), (Set.Finite.mem_toFinset hfin).2 ⟨h1, h2⟩, rfl⟩)
    have hfne : convex_measure_eq_lem_120 towerBound x ≠ 0 := C.matrix_linear_ne_zero_lem_60 h_submodule_mem_hyp_12 x
    have h_closed_hyp_32 : (↑(matrix_linear_nonempty_lem_12 towerBound x) : Set L) = {y : L | (x, y) ∈ polyAbsDef towerBound} := by
      ext y
      rw [Finset.mem_coe]
      unfold matrix_linear_nonempty_lem_12
      rw [Multiset.mem_toFinset, mem_roots hfne, IsRoot.def]
      unfold convex_measure_eq_lem_120
      rw [map_evalRingHom_eval]
      exact Iff.rfl
    rw [← Set.ncard_coe_finset, h_closed_hyp_32]
    exact h_step_hyp_26934 x h_step_hyp_15620 mvpoly_poly_submodule_exists_lem_6 hno

end C

end MatrixLinearNs184
