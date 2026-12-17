import Proofs.Measure.MeasureZmodExp4
import Proofs.Measure.MeasurableMeasureFilterEq6
import Proofs.Measure.MeasureFilterDistEq5

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_384
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_5167.E

open Classical in
theorem measure_eq_lem_3 {τ : Type} [Fintype τ] {w : τ → ℝ}
    {E : aux_sym_1797 → ∀ β, AuxNs4295.box (w β)}
    (hE : aux_sym_4249.aux_sym_1256.AuxNs2909 E) :
    aux_sym_7730.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => aux_decl_805 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := measurable_lem_45 (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [AuxNs4295.ennreal_nnreal_eq_lem_14]
  by_cases hx : ∀ β, x β ∈ AuxNs4295.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : aux_sym_7730.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

open Classical in
theorem aux_sym_1449 : finsetDef_286 := by
  intro τ _ I w
  have : Nonempty (∀ β, AuxNs4295.box (w β)) := ⟨fun β => ⟨0, AuxNs4295.aux_mem_lem_2365 _⟩⟩
  obtain ⟨E, J, hd, hE, h_step_32633⟩ := aux_sym_4249.aux_sym_1256.AuxNs4126.finset_exists_lem_20 (∀ β, AuxNs4295.box (w β)) I
  refine ⟨fun β ω => (E ω β : ℤ), J, hd, fun β => ?_, measure_eq_lem_3 hE⟩
  intro ω ω' h
  exact congrArg (fun e => ((e β : AuxNs4295.box (w β)) : ℤ)) (h_step_32633 h)

end aux_sym_5167.E.aux_sym_384
