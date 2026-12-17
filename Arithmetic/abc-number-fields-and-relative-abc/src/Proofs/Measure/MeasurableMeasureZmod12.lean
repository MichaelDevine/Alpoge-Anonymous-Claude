import Proofs.Measure.MeasureZmodExp4

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_384
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs594 aux_sym_5167.E

theorem aux_lem_7088 : auxDef_9197 := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := aux_sym_4249.AuxNs1028.AuxNs594.measure_zmod_le_lem_2 (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩

theorem aux_lem_14631 : zmodFinsetDef_23 := by
  intro σ _ _ q _ Z I K π aux_sym_5944 hR
  obtain ⟨E₀, J, hd, h_step_35869, aux_sym_5952⟩ := aux_sym_4249.aux_sym_1256.aux_lem_31689 (σ → ZMod q) (I ∪ K)
  have h_step_4989 : DependsOn E₀ ((I ∪ J : Finset aux_sym_247) : Set aux_sym_247) :=
    (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_10659 aux_sym_5952).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset aux_sym_247) : Set aux_sym_247) := by
    intro ω ω' e
    funext α
    exact congrArg (fun z : ℤ => (z : ZMod q)) (aux_sym_5944 α fun i hi => e i (by simp [hi]))
  have l : ∀ α, Loc (Z α) := fun α => ⟨I, aux_sym_5944 α⟩
  have aux_sym_8942 : Loc fun ω α => Z α ω % (q : ℤ) := (aux_sym_4249.aux_sym_1256.Loc.aux_decl_151 l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := h_step_35869.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := aux_sym_4249.aux_sym_1256.le_of_finset_lem_128 h_step_4989 hZc
    (ε := aux_sym_5955 (aux_sym_7730.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => measureDef_15 q)) fun A => by
      rw [← measure_eq_of_zmod_lem h_step_35869, eq_of_measure_lem_4]
      have h := (abs_sub_le_iff.1 (aux_le_lem_4699 (aux_sym_7730.map fun ω α => ((E₀ ω α).val : ℤ))
        (aux_sym_7730.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (measurable_lem_45 lv) MeasurableSet.of_discrete,
        map_measureReal_apply (measurable_lem_45 aux_sym_8942) MeasurableSet.of_discrete] at h
      simpa [aux_sym_297] using h
  have aux_sym_6589 := aux_sym_4249.aux_sym_1256.aux_sym_1069.of_finset_lem_187 hg h_step_4989
  refine ⟨fun α ω => aux_decl_574 g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ =>
        Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (aux_sym_6589 fun i hi => e i (by simpa using hi)) α,
    h_step_35869.aux_decl_574 g, (aux_le_lem_3747 fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩

end aux_sym_5167.E.aux_sym_384
