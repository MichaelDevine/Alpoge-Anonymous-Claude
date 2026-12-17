import Proofs.Measure.MeasureZmodExp2

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_384
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_5167.E

theorem of_measurable_measure_lem_8 {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → β} (hg : Measurable g) :
    IsProbabilityMeasure (μ.map g) :=
  ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

theorem aux_lem_28341 {σ : Type} [Fintype σ] {Z : σ → auxDef_263} (l : ∀ α, Loc (Z α)) :
    IsProbabilityMeasure (aux_decl_3 Z) :=
  of_measurable_measure_lem_8 (measurable_lem_114 l)

theorem aux_sym_488 : auxDef_11694 := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have hl := measurable_lem_114 h.1
  have h1 : aux_decl_3 (Z ∘ e) = (aux_decl_3 Z).map (fun x b => x (e b)) := by
    unfold aux_decl_3
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : (Measure.pi fun b => aux_decl_805 ((z ∘ e) b)) =
      (Measure.pi fun α => aux_decl_805 (z α)).map (fun x b => x (e b)) :=
    (measure_eq_lem_5 (fun α => aux_decl_805 (z α)) e).symm
  rw [h1, h2]
  have := aux_lem_28341 h.1
  exact (aux_le_lem_1140 _ _ _).trans h.2

theorem aux_sym_5703 : auxDef_3383 := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have hl := measurable_lem_114 h.1
  have h1 : aux_sym_7730.map (Z α) = (aux_decl_3 Z).map (fun x => x α) := by
    unfold aux_decl_3
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : aux_decl_805 (z α) = (Measure.pi fun α => aux_decl_805 (z α)).map (fun x => x α) :=
    ((measurePreserving_eval (fun α => aux_decl_805 (z α)) α).map_eq).symm
  rw [h1, h2]
  have := aux_lem_28341 h.1
  exact (aux_le_lem_1140 _ _ _).trans h.2

theorem aux_sym_4245 : auxDef_7288 := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).aux_decl_574 g, ?_⟩
  have e : aux_decl_3 (auxDef_1178 g Z) = aux_decl_3 Z := by
    have h' := Measure.map_map (μ := aux_sym_7730) (measurable_lem_114 h.1) (measurable_lem_42 g⁻¹)
    rw [aux_eq_lem_6480] at h'
    exact h'.symm
  rw [e]
  exact h.2

theorem aux_lem_27677 : auxDef_291 := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := aux_lem_28341 h.1
  have := aux_lem_28341 l'
  have h1 : aux_sym_5955 (aux_decl_3 Z') (aux_decl_3 Z) ≤ π' := by
    refine (aux_le_lem_6903 (aux_sym_1256.Loc.aux_decl_151 l') (aux_sym_1256.Loc.aux_decl_151 h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono (fun ω hω => ?_)
    by_contra hc
    simp only [Set.mem_setOf_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  have h2 := aux_le_lem_5041 (aux_decl_3 Z') (aux_decl_3 Z) (Measure.pi fun α => aux_decl_805 (z α))
  linarith [h.2]

end aux_sym_5167.E.aux_sym_384
