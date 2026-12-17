import Proofs.Measure.MeasureZmodExp4
import Proofs.Measure.MeasurableMeasureNnreal
import Proofs.Measure.MeasurableMeasureZmod5

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_384
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_5167.E

private theorem aux_iff_lem_1777 {σ : Type} (g : aux_sym_4202) (Z Z' : σ → auxDef_263) (ω : aux_sym_1797) :
    (aux_decl_574 g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω) ↔ ∃ α, auxDef_1178 g Z α ω ≠ Z' α ω := by
  rw [Ne, funext_iff, not_forall]
  rfl

private theorem aux_lem_28550 {σ : Type} [Fintype σ] (g : aux_sym_4202) (Z Z' : σ → auxDef_263) (π : ℝ)
    (h : aux_sym_7730.real {ω | aux_decl_574 g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) : aux_sym_10349 (auxDef_1178 g Z) Z' π := by
  unfold aux_sym_10349 aux_sym_297
  have e : {ω | ∃ α, auxDef_1178 g Z α ω ≠ Z' α ω} = {ω | aux_decl_574 g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} :=
    Set.ext fun ω => (aux_iff_lem_1777 g Z Z' ω).symm
  rw [e]
  exact h

theorem aux_lem_6706 : finsetDef_353 := by
  intro σ _ Z Z' I π aux_sym_5944 hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set aux_sym_247) := fun ω ω' e => funext fun α => aux_sym_5944 α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set aux_sym_247) := fun ω ω' e => funext fun α => hZ' α e
  have m := measurable_lem_45 (⟨I, d⟩ : Loc fun ω α => Z α ω)
  have m' := measurable_lem_45 (⟨I, d'⟩ : Loc fun ω α => Z' α ω)
  haveI : IsProbabilityMeasure (aux_decl_3 Z) := of_measurable_measure_lem_8 m
  haveI : IsProbabilityMeasure (aux_decl_3 Z') := of_measurable_measure_lem_8 m'
  obtain ⟨g, hg, hoff⟩ := aux_sym_1256.le_of_finset_lem_128 d d' (ε := π) fun A => by
    have := aux_le_lem_4699 (aux_decl_3 Z) (aux_decl_3 Z') A
    unfold aux_decl_3 at this
    rw [map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, aux_lem_28550 g Z Z' π hoff⟩

theorem aux_lem_24407 : auxDef_6988 := by
  intro σ _ Z Z' π aux_sym_5944 hZ' hπ
  obtain ⟨g, hg⟩ := le_of_measurable_lem_5 (aux_sym_1256.Loc.aux_decl_151 aux_sym_5944) (aux_sym_1256.Loc.aux_decl_151 hZ')
  exact ⟨g, aux_lem_28550 g Z Z' π (hg.trans hπ)⟩

theorem aux_sym_1163 : auxDef_9678 := by
  intro σ _ Z Z' z π π' aux_sym_5944 hZ'
  have m := measurable_lem_45 (aux_sym_1256.Loc.aux_decl_151 aux_sym_5944.1)
  have m' := measurable_lem_45 (aux_sym_1256.Loc.aux_decl_151 hZ'.1)
  haveI : IsProbabilityMeasure (aux_decl_3 Z) := of_measurable_measure_lem_8 m
  haveI : IsProbabilityMeasure (aux_decl_3 Z') := of_measurable_measure_lem_8 m'
  have ht : aux_sym_5955 (aux_decl_3 Z) (aux_decl_3 Z') ≤ π + π' := by
    refine (aux_le_lem_5041 (aux_decl_3 Z) (Measure.pi fun α => aux_decl_805 (z α)) (aux_decl_3 Z')).trans ?_
    rw [eq_of_measure_lem_4 (Measure.pi fun α => aux_decl_805 (z α)) (aux_decl_3 Z')]
    exact add_le_add aux_sym_5944.2 hZ'.2
  exact aux_lem_24407 Z Z' (π + π') aux_sym_5944.1 hZ'.1 ht

theorem aux_lem_27034 : auxDef_11133 := by
  intro X x π hX hx
  have aux_sym_7933 := AuxNs5013.aux_lem_12930 x
  have m0 := measurable_lem_45 aux_sym_7933
  have aux_sym_1718 := measurable_lem_45 hX.1
  haveI : IsProbabilityMeasure (aux_sym_7730.map (aux_sym_1256.aux_decl_140 x 0)) :=
      of_measurable_measure_lem_8 m0
  haveI : IsProbabilityMeasure (aux_sym_7730.map X) := of_measurable_measure_lem_8 aux_sym_1718
  obtain ⟨g, hg⟩ := le_of_measurable_lem_5 aux_sym_7933 hX.1
  refine ⟨g, ?_⟩
  have ht : aux_sym_5955 (aux_sym_7730.map (aux_sym_1256.aux_decl_140 x 0)) (aux_sym_7730.map X) ≤ π := by
    refine (aux_le_lem_5041 _ (aux_decl_805 x) _).trans ?_
    rw [eq_of_measure_lem_4 (aux_decl_805 x) (aux_sym_7730.map X)]
    linarith [AuxNs5013.aux_le_lem_8693 hx, hX.2]
  exact hg.trans ht

end aux_sym_5167.E.aux_sym_384
