import Proofs.Measure.MeasureZmodNnreal
import Proofs.Measure.MeasureZmodPrime48
import Proofs.Measure.MeasurableMeasureFilterEq6
import Proofs.Measure.MeasureFilterDistEq5
import Proofs.Measure.MeasurableMeasureFinset2

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781
open aux_sym_4249 aux_sym_4249.AuxNs1028

def finsetDef_226 : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset aux_sym_247) (w : τ → ℝ),
  ∃ (V : τ → auxDef_3536) (I' : Finset aux_sym_247), Disjoint I I' ∧ measureFinsetDef V w I'

def expFinsetSumDef : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → auxDef_3536)
  (z : σ → ℝ) (π π' : ℝ) (V Y : τ → auxDef_3536) (w N : τ → ℝ) (I I' : Finset aux_sym_247),
  measureFinsetDef V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set aux_sym_247)) →
  (∀ α, DependsOn (Z α) (I : Set aux_sym_247)) → measureDef_6 Z z π → (∀ β, 0 ≤ N β) →
  aux_sym_297 (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  measureDef_6 (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w)
    (π + π' + ∑ β, 2 * N β / Real.exp (w β))

open Classical in
private theorem measure_eq_lem_3 {τ : Type} [Fintype τ] {w : τ → ℝ}
    {E : aux_sym_1797 → ∀ β, AuxNs4295.box (w β)} (hE : aux_sym_1256.AuxNs2909 E) :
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
theorem aux_lem_26734 : finsetDef_226 := by
  intro τ _ I w
  have : Nonempty (∀ β, AuxNs4295.box (w β)) := ⟨fun β => ⟨0, AuxNs4295.aux_mem_lem_2365 _⟩⟩
  obtain ⟨E, J, hd, hE, h_step_32633⟩ := aux_sym_1256.AuxNs4126.finset_exists_lem_20 (∀ β, AuxNs4295.box (w β)) I
  exact ⟨fun β ω => (E ω β : ℤ), J, hd,
    fun β _ _ h => congrArg (fun e => ((e β : AuxNs4295.box (w β)) : ℤ)) (h_step_32633 h),
    measure_eq_lem_3 hE⟩

private theorem measure_exp_le_lem_3 {α τ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable α] [Fintype τ] (μ : Measure (α × (τ → ℤ))) [IsProbabilityMeasure μ] (w N : τ → ℝ)
    (hN : ∀ β, 0 ≤ N β) :
    aux_sym_5955 (((Measure.pi fun β => aux_decl_805 (w β)).prod μ).map fun c => (c.1 + c.2.2, c.2))
             ((Measure.pi fun β => aux_decl_805 (w β)).prod μ) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|} := by
  refine prod_le_of_measure_lem_5 (Measure.pi fun β => aux_decl_805 (w β)) (Measure.pi fun β => aux_decl_805 (w β)) μ
    (fun v x => x + v.2) _
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v aux_sym_6589 => ?_
  have e : (Measure.pi fun β => aux_decl_805 (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (aux_decl_805 (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β)
      fun _ => Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (measure_sum_le_lem_4 _ _).trans
    (Finset.sum_le_sum fun β _ => (exp_le_lem_349 (w β) (v.2 β)).trans ?_)
  gcongr
  exact not_lt.1 fun h => aux_sym_6589 ⟨β, h⟩

theorem aux_lem_21710 : expFinsetSumDef := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY aux_sym_5944 hc hN h_step_21078
  set aux_sym_2361 : aux_sym_1797 → σ → ℤ := fun ω α => Z α ω
  set aux_sym_9424 : aux_sym_1797 → τ → ℤ := fun ω β => Y β ω
  set aux_sym_7438 : aux_sym_1797 → τ → ℤ := fun ω β => V β ω
  set P := Measure.pi fun β => aux_decl_805 (w β)
  set μ := aux_sym_7730.map fun ω => (aux_sym_2361 ω, aux_sym_9424 ω)
  have aux_sym_5989 : DependsOn aux_sym_2361 (I : Set aux_sym_247) := fun _ _ h => funext fun α => aux_sym_5944 α h
  have aux_sym_5730 : DependsOn aux_sym_9424 (I : Set aux_sym_247) := fun _ _ h => funext fun β => hY β h
  have aux_sym_3480 : DependsOn aux_sym_7438 (I' : Set aux_sym_247) := fun _ _ h => funext fun β => hV.1 β h
  have dA : DependsOn (fun ω => (aux_sym_2361 ω, aux_sym_9424 ω)) (I : Set aux_sym_247) := fun _ _ h =>
    Prod.ext (aux_sym_5989 h) (aux_sym_5730 h)
  have aux_sym_966 : Loc fun ω => (aux_sym_2361 ω, aux_sym_9424 ω) := ⟨I, dA⟩
  have hind : aux_sym_7730.map (fun ω => (aux_sym_7438 ω, (aux_sym_2361 ω, aux_sym_9424 ω))) = P.prod μ := by
    rw [(of_measurable_lem_26 (aux_sym_1256.of_finset_lem_76 aux_sym_3480 dA hd.symm)).map_prod_eq_prod_map_map
      (measurable_lem_45 ⟨I', aux_sym_3480⟩).aemeasurable (measurable_lem_45 aux_sym_966).aemeasurable]
    exact congrArg (·.prod μ) hV.2
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (aux_sym_1256.Loc.aux_sym_352 ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2
  have h_step_35825 : Measurable fun ω => (aux_sym_7438 ω, (aux_sym_2361 ω, aux_sym_9424 ω)) :=
    measurable_lem_45 (aux_sym_1256.Loc.aux_sym_352 ⟨I', aux_sym_3480⟩ aux_sym_966)
  have e1 : measureDef_5 (Sum.elim Z fun β ω => V β ω + Y β ω) =
      ((P.prod μ).map fun c => (c.1 + c.2.2, c.2)).map g := by
    rw [← hind, Measure.map_map Measurable.of_discrete h_step_35825,
      Measure.map_map Measurable.of_discrete (Measurable.of_discrete.comp h_step_35825)]
    unfold measureDef_5
    congr 1
    funext ω i
    cases i <;> rfl
  have e2 : (P.prod μ).map g = ((aux_sym_7730.map aux_sym_2361).prod P).map h := by
    have h_step_15310 : aux_sym_7730.map aux_sym_2361 = μ.map Prod.fst := by
      rw [Measure.map_map measurable_fst (measurable_lem_45 aux_sym_966)]
      rfl
    have hfst := Measure.map_prod_map μ P measurable_fst measurable_id
    rw [Measure.map_id] at hfst
    rw [h_step_15310, hfst, ← Measure.prod_swap, Measure.map_map Measurable.of_discrete
      Measurable.of_discrete, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have aux_sym_7858 : Measure.pi (fun i => aux_decl_805 (Sum.elim z w i)) =
      ((Measure.pi fun α => aux_decl_805 (z α)).prod P).map h := by
    rw [AuxNs4295.measure_prod_eq_lem_3]
    congr 1
    funext i
    cases i <;> rfl
  have h4 := prod_le_of_measure_lem (aux_sym_7730.map aux_sym_2361) (Measure.pi fun α => aux_decl_805 (z α)) P P
  rw [eq_zero_of_measure_lem_2, add_zero] at h4
  have h_step_12357 : μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|} ≤ π' := by
    rw [map_measureReal_apply (measurable_lem_45 aux_sym_966) MeasurableSet.of_discrete]
    exact h_step_21078
  rw [e1, aux_sym_7858]
  calc _ ≤ _ := aux_le_lem_5041 _ ((P.prod μ).map g) _
    _ ≤ (∑ β, 2 * N β / Real.exp (w β) + μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|}) + π := by
      refine add_le_add ((aux_le_lem_1140 _ _ g).trans (measure_exp_le_lem_3 μ w N hN)) ?_
      rw [e2]
      exact (aux_le_lem_1140 _ _ h).trans (h4.trans hc.2)
    _ ≤ _ := by linarith

end aux_sym_4781
