module
public import Proofs.WittSubspace.PolynomialRingsNs106System

@[expose] public section

noncomputable section
namespace Arithmetic2.V.PolynomialRingsNs106
open WittSubspaceNs424 MvPolynomial

theorem supp_coeff_eq_of_mvpoly_poly_lem_8 {ι B : Type} [DecidableEq B] (β : ι → B) (H : MvPolynomial ι ℤ)
    (h : ∃ k : B → ℕ, H.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) :
    ConvexMeasurePermNs β (H.totalDegree + H.support.sup fun α => (H.coeff α).natAbs) H := by
  refine ⟨h, Nat.le_add_right _ _, fun α => ?_⟩
  by_cases hα : α ∈ H.support
  · exact (Finset.le_sup (f := fun α => (H.coeff α).natAbs) hα).trans (Nat.le_add_left _ _)
  · rw [MvPolynomial.notMem_support_iff.mp hα]
    simp

theorem witt_subspace_eq_lem_240 : IsWittSubspaceEqPred258 := by
  intro components exit S lead hlead
  obtain ⟨k, M, hM⟩ := components S lead hlead
  refine ⟨k, M, fun G => ?_⟩
  choose e H h_ne_zero_hyp_280 hHs h_mem_hyp_2294 using fun j => exit S lead hlead (M j) (G j)
  choose w hw using fun j => (hHs j).1
  refine ⟨_, ∏ j, H j, Finset.prod_ne_zero_iff.mpr fun j _ => h_ne_zero_hyp_280 j,
    supp_coeff_eq_of_mvpoly_poly_lem_8 _ _
      ⟨∑ j, w j, IsWeightedHomogeneous.prod _ _ _ fun j _ => hw j⟩, ?_⟩
  intro F _ _ x v hx hn hH
  obtain ⟨j, φ, hφ⟩ := hM F x v hx hn
  have hxj : aeval (x ∘ Sum.inl) (H j) ≠ 0 := by
    rw [map_prod] at hH
    exact Finset.prod_ne_zero_iff.mp hH j (Finset.mem_univ j)
  have zmodDef_48 : (fun s => φ ((M j).gen (.inl s))) = x ∘ Sum.inl := funext fun s => hφ (.inl s)
  obtain ⟨z, hG, hq, hX⟩ := h_mem_hyp_2294 j F φ (zmodDef_48 ▸ hxj)
  exact ⟨j, z, hG, hq, fun l => (hX l).imp fun _ h => h.trans (hφ l)⟩

end Arithmetic2.V.PolynomialRingsNs106
