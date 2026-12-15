import Proofs.ConvexMeasure.MatrixLinearNs110WittSubspaceEq

open MeasureTheory Set Filter Topology

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

private theorem convex_measure_prop_lem_1252 {Y : Type} [TopologicalSpace Y] {N : ℕ} (D : Fin N → Set Y)
    (hopen : ∀ γ, IsOpen (D γ)) (h_cont_eq_hyp : ∀ γ, Dense (D γ)) : Dense (⋂ γ, D γ) := by
  have key : ∀ s : Finset (Fin N), IsOpen (⋂ γ ∈ s, D γ) ∧ Dense (⋂ γ ∈ s, D γ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.set_biInter_insert]
      exact ⟨(hopen a).inter ih.1, (h_cont_eq_hyp a).inter_of_isOpen_left ih.2 (hopen a)⟩
  simpa using (key Finset.univ).2

theorem convex_measure_eq_lem_2838 : IsConvexMeasureEqPred246 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 n N X _ U V J hU hV
  obtain ⟨h_eq_hyp_6454, hconn⟩ := hU
  obtain ⟨-, -, -, -, -, hcont, hident, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X U h_eq_hyp_6454
  choose h absDef_164 h_step_hyp_61992 _ using fun γ => (hV γ).2.2.1
  have coeff_ne_zero_of_val_lem : ∀ γ, ∃ x ∈ U.Ω, h γ x ≠ 0 := fun γ => by
    obtain ⟨x, hx⟩ := (hV γ).2.1
    rw [h_step_hyp_61992 γ] at hx
    exact ⟨x, hx⟩
  have witt_subspace_eq_zero_lem_174 : ∀ γ, U.Ω ⊆ closure {x ∈ U.Ω | h γ x ≠ 0} ∧ volume (U.p '' {x ∈ U.Ω | h γ x = 0}) = 0 :=
    fun γ => hident hconn.isPreconnected (h γ) (absDef_164 γ).1 (coeff_ne_zero_of_val_lem γ)
  have hc : ∀ γ, ContinuousOn (h γ) U.Ω := fun γ => hcont _ (absDef_164 γ).1
  refine ⟨?_, ?_, ?_⟩
  · refine measure_mono_null ?_ (measure_iUnion_null fun γ => (witt_subspace_eq_zero_lem_174 γ).2)
    rintro _ ⟨x, ⟨hx, γ, h_mem_hyp_1456⟩, rfl⟩
    refine mem_iUnion.2 ⟨γ, x, ⟨hx, ?_⟩, rfl⟩
    by_contra h0
    exact h_mem_hyp_1456 (by rw [h_step_hyp_61992 γ]; exact ⟨hx, h0⟩)
  · intro γ x hx
    rw [h_step_hyp_61992 γ] at hx ⊢
    filter_upwards [self_mem_nhdsWithin, (hc γ x hx.1).eventually_ne hx.2] with y hy hy' using ⟨hy, hy'⟩
  · intro X' _ π e hπ z hz
    let D : Fin N → Set U.Ω := fun γ => {y | h γ y ≠ 0}
    have hopen : ∀ γ, IsOpen (D γ) := fun γ => isOpen_ne_fun (hc γ).domRestrict continuous_const
    have h_cont_eq_hyp : ∀ γ, Dense (D γ) := fun γ =>
      Subtype.dense_iff.2 ((witt_subspace_eq_zero_lem_174 γ).1.trans (closure_mono fun x hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩))
    have h_step_hyp_2104 : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (V γ).Ω} := by
      refine (Subtype.dense_iff.1 (convex_measure_prop_lem_1252 D hopen h_cont_eq_hyp)).trans (closure_mono ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y.2, fun γ => by rw [h_step_hyp_61992 γ]; exact ⟨y.2, mem_iInter.1 hy γ⟩⟩
    have mvpoly_poly_coeff_eq_lem_106 := hπ.1.isLocalHomeomorphOn.map_nhds_eq hz
    have h_frequently_hyp := mem_closure_iff_frequently.1 (h_step_hyp_2104 hz)
    rw [← mvpoly_poly_coeff_eq_lem_106] at h_frequently_hyp
    exact mem_closure_iff_frequently.2 (frequently_map.1 h_frequently_hyp)

end Arithmetic2.MilnorWood.MatrixLinearNs110
