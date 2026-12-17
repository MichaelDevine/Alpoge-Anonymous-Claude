import Proofs.Measure.MeasureZmodNnreal
import Proofs.Measure.MeasureZmodPrime48
import Proofs.Measure.MeasurableMeasureZmod5

open MeasureTheory
noncomputable section
namespace aux_sym_4781
open aux_sym_4249 aux_sym_4249.AuxNs1028

def finsetDef_234 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → auxDef_3536) (I : Finset aux_sym_247)
  (π : ℝ), (∀ α, DependsOn (Z α) (I : Set aux_sym_247)) → (∀ α, DependsOn (Z' α) (I : Set aux_sym_247)) →
  aux_sym_5955 (measureDef_5 Z) (measureDef_5 Z') ≤ π →
  ∃ g : aux_sym_4202, Renaming g.1 I ∧ auxDef_8549 (auxDef_14037 g Z) Z' π

def auxDef_2645 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → auxDef_3536) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → aux_sym_5955 (measureDef_5 Z) (measureDef_5 Z') ≤ π →
  ∃ g : aux_sym_4202, auxDef_8549 (auxDef_14037 g Z) Z' π

def auxDef_6714 : Prop := ∀ (X : auxDef_3536) (x π : ℝ), aux_decl_627 X x π → 0 ≤ x →
  ∃ g : aux_sym_4202, aux_sym_297 (fun ω => aux_decl_574 g (aux_sym_1256.aux_decl_140 x 0) ω ≠ X ω) ≤ π

def auxDef_3537 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → auxDef_3536)
  (z : σ → ℝ) (π π' : ℝ), measureDef_6 Z z π → measureDef_6 Z' z π' →
  ∃ g : aux_sym_4202, auxDef_8549 (auxDef_14037 g Z) Z' (π + π')

private theorem aux_lem_12854 {σ : Type} (g : aux_sym_4202) (Z Z' : σ → auxDef_3536) (π : ℝ)
    (h : aux_sym_7730.real {ω | aux_decl_574 g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) :
    auxDef_8549 (auxDef_14037 g Z) Z' π := by
  unfold auxDef_8549 aux_sym_297
  refine le_of_eq_of_le (congrArg aux_sym_7730.real (Set.ext fun ω => ?_)) h
  simp only [Set.mem_ofPred_eq, Ne, funext_iff, not_forall]
  rfl

private instance aux_lem_3023 {σ : Type} (Z : σ → auxDef_3536) :
    IsProbabilityMeasure (measureDef_5 Z) := by
  unfold measureDef_5
  infer_instance

theorem aux_lem_5779 : finsetDef_234 := by
  intro σ _ Z Z' I π aux_sym_5944 hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set aux_sym_247) := fun _ _ e => funext fun α => aux_sym_5944 α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set aux_sym_247) := fun _ _ e => funext fun α => hZ' α e
  have m := measurable_lem_45 ⟨I, d⟩
  have m' := measurable_lem_45 ⟨I, d'⟩
  obtain ⟨g, hg, hoff⟩ := aux_sym_1256.le_of_finset_lem_128 d d' (ε := π) fun A => by
    have := aux_le_lem_4699 (measureDef_5 Z) (measureDef_5 Z') A
    rw [measureDef_5, measureDef_5, map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, aux_lem_12854 g Z Z' π hoff⟩

theorem aux_lem_16425 : auxDef_2645 := by
  intro σ _ Z Z' π aux_sym_5944 hZ' hπ
  obtain ⟨g, hg⟩ := le_of_measurable_lem_5 (aux_sym_1256.Loc.aux_decl_151 aux_sym_5944) (aux_sym_1256.Loc.aux_decl_151 hZ')
  exact ⟨g, aux_lem_12854 g Z Z' π (hg.trans hπ)⟩

theorem aux_lem_21625 : auxDef_6714 := by
  intro X x π hX hx
  have aux_sym_7933 := AuxNs5013.aux_lem_12930 x
  obtain ⟨g, hg⟩ := le_of_measurable_lem_5 aux_sym_7933 hX.1
  refine ⟨g, hg.trans ?_⟩
  refine (aux_le_lem_5041 _ (aux_decl_805 x) _).trans ?_
  rw [eq_of_measure_lem_4 (aux_decl_805 x)]
  linarith [AuxNs5013.aux_le_lem_8693 hx, hX.2]

theorem aux_lem_14507 : auxDef_3537 := by
  intro σ _ Z Z' z π π' aux_sym_5944 hZ'
  refine aux_lem_16425 Z Z' (π + π') aux_sym_5944.1 hZ'.1 ?_
  refine (aux_le_lem_5041 _ (Measure.pi fun α => aux_decl_805 (z α)) _).trans ?_
  rw [eq_of_measure_lem_4 (Measure.pi fun α => aux_decl_805 (z α))]
  exact add_le_add aux_sym_5944.2 hZ'.2

end aux_sym_4781
