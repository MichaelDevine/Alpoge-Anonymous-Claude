import Proofs.Convex.ConvexMeasureIntegral2

open MeasureTheory Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.aux_sym_279

private theorem i_inter_lem_3 {Y : Type} [TopologicalSpace Y] {N : ℕ} (D : Fin N → Set Y)
    (hopen : ∀ γ, IsOpen (D γ)) (h_step_39047 : ∀ γ, Dense (D γ)) : Dense (⋂ γ, D γ) := by
  have key : ∀ s : Finset (Fin N), IsOpen (⋂ γ ∈ s, D γ) ∧ Dense (⋂ γ ∈ s, D γ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s _ ih =>
      rw [Finset.set_biInter_insert]
      exact ⟨(hopen a).inter ih.1, (h_step_39047 a).inter_of_isOpen_left ih.2 (hopen a)⟩
  simpa using (key Finset.univ).2

theorem aux_lem_12407 : auxDef_13692 := by
  intro aux_sym_8186 n N X _ U V J hU hV
  obtain ⟨h_step_37212, hconn⟩ := hU
  obtain ⟨-, -, -, -, -, hcont, hident, -⟩ := aux_sym_8186.aux_sym_8886 n X U h_step_37212
  choose h aux_sym_3024 h_step_54887 _ using fun γ => (hV γ).2.2.1
  have aux_sym_8036 : ∀ γ, ∃ x ∈ U.Ω, h γ x ≠ 0 := fun γ => by
    obtain ⟨x, hx⟩ := (hV γ).2.1
    rw [h_step_54887 γ] at hx
    exact ⟨x, hx⟩
  have aux_sym_6647 : ∀ γ, U.Ω ⊆ closure {x ∈ U.Ω | h γ x ≠ 0} ∧ volume (U.p '' {x ∈ U.Ω | h γ x = 0}) = 0 :=
    fun γ => hident hconn.isPreconnected (h γ) (aux_sym_3024 γ).1 (aux_sym_8036 γ)
  have hc : ∀ γ, ContinuousOn (h γ) U.Ω := fun γ => hcont _ (aux_sym_3024 γ).1
  refine ⟨?_, ?_, ?_⟩
  · refine measure_mono_null ?_ (measure_iUnion_null fun γ => (aux_sym_6647 γ).2)
    rintro _ ⟨x, ⟨hx, γ, h_step_17966⟩, rfl⟩
    refine mem_iUnion.2 ⟨γ, x, ⟨hx, ?_⟩, rfl⟩
    by_contra h0
    exact h_step_17966 (by rw [h_step_54887 γ]; exact ⟨hx, h0⟩)
  · intro γ x hx
    rw [h_step_54887 γ] at hx ⊢
    filter_upwards [self_mem_nhdsWithin, (hc γ x hx.1).eventually_ne hx.2] with y hy hy' using ⟨hy, hy'⟩
  · intro X' _ π e hπ z hz
    let D : Fin N → Set U.Ω := fun γ => {y | h γ y ≠ 0}
    have hopen : ∀ γ, IsOpen (D γ) := fun γ => isOpen_ne_fun (hc γ).domRestrict continuous_const
    have h_step_39047 : ∀ γ, Dense (D γ) := fun γ =>
      Subtype.dense_iff.2 ((aux_sym_6647 γ).1.trans (closure_mono fun x hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩))
    have h_step_1821 : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (V γ).Ω} := by
      refine (Subtype.dense_iff.1 (i_inter_lem_3 D hopen h_step_39047)).trans (closure_mono ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y.2, fun γ => by rw [h_step_54887 γ]; exact ⟨y.2, mem_iInter.1 hy γ⟩⟩
    have aux_sym_5060 := hπ.1.isLocalHomeomorphOn.map_nhds_eq hz
    have h_step_25427 := mem_closure_iff_frequently.1 (h_step_1821 hz)
    rw [← aux_sym_5060] at h_step_25427
    exact mem_closure_iff_frequently.2 (frequently_map.1 h_step_25427)

end aux_sym_5167.aux_sym_7962.aux_sym_279
