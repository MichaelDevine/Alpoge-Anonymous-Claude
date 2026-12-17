module

public import Proofs.Measure.MeasurableMeasureIntegralLe8

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs594
open AuxNs6363

theorem of_eventually_filter_lem_45 {ι : Type} {l : Filter ι} {f a g : ι → ℝ} (ha : a =O[l] g) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ᶠ i in l, f i ≤ a i) : f =O[l] g :=
  (IsBigO.of_bound' (h.mono fun i hi => by
    rw [Real.norm_of_nonneg (h0 i)]; exact hi.trans (le_abs_self _))).trans ha

variable {R : AuxNs6363} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem aux_lem_21035 (C : ℝ) : R.AuxNs803 fun i => C / R.J i := by
  simpa only [mul_one_div, AuxNs803] using (isBigO_refl (fun i => 1 / R.J i) (R.U : Filter ℕ)).const_mul_left C

theorem eventually_filter_lt_lem_3 : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i := tendsto_filter_lem_9.eventually_gt_atTop 0

theorem exp_of_eventually_filter_lem {z : ℕ → ℝ} {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i ≤ Real.exp (z i)) :
    R.AuxNs803 fun i => 2 * u i / Real.exp (z i) := by
  refine of_eventually_filter_lem_45 (aux_lem_21035 2) (fun i => by positivity) ?_
  filter_upwards [hu, eventually_filter_lt_lem_3] with i h aux_sym_5952
  rw [div_le_div_iff₀ (Real.exp_pos _) aux_sym_5952]
  linarith

theorem eq_of_measurable_lem {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] {Z : aux_sym_1797 → α}
    (l : Loc Z) (f : α → β) : (aux_sym_7730.map Z).map f = aux_sym_7730.map fun ω => f (Z ω) :=
  Measure.map_map Measurable.of_discrete (measurable_lem_45 l)

theorem le_of_measurable_measure_lem_6 {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] {Z : aux_sym_1797 → α} (l : Loc Z) (f : α → β) (p : Measure α) [IsProbabilityMeasure p] :
    aux_sym_5955 (aux_sym_7730.map fun ω => f (Z ω)) (p.map f) ≤ aux_sym_5955 (aux_sym_7730.map Z) p := by
  rw [← eq_of_measurable_lem l]
  exact aux_le_lem_1140 _ _ _

theorem measure_eq_lem_11 {Z : aux_sym_1797 → ℤ} (l : Loc Z) (p : Measure ℤ) [IsProbabilityMeasure p] :
    aux_sym_5955 (aux_sym_7730.map fun ω (_ : Unit) => Z ω) (Measure.pi fun _ => p) = aux_sym_5955 (aux_sym_7730.map Z) p := by
  have e := measurePreserving_funUnique p Unit
  refine le_antisymm ?_ ?_
  · have h := le_of_measurable_measure_lem_6 l (MeasurableEquiv.funUnique Unit ℤ).symm p
    rwa [e.symm.map_eq] at h
  · have h := le_of_measurable_measure_lem_6 (l.comp fun x (_ : Unit) => x) (MeasurableEquiv.funUnique Unit ℤ) (Measure.pi fun _ => p)
    rwa [e.map_eq] at h

theorem aux_iff_lem_2029 {Z : auxDef_6683} {z} : R.AuxNs131 Z z ↔
    (∀ i, Loc (Z i)) ∧ R.AuxNs2477 z ∧ R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map (Z i)) (aux_decl_805 (z i)) := by
  constructor
  · rintro ⟨l, hz, h⟩
    exact ⟨l (), hz (), by simpa only [measure_eq_lem_11 (l () _)] using h⟩
  · rintro ⟨l, hz, h⟩
    exact ⟨fun _ => l, fun _ => hz, by simpa only [measure_eq_lem_11 (l _)] using h⟩

def AuxNs4045 (R : AuxNs6363) (Z : auxDef_6683) (z : ℕ → ℝ) (V : τ → auxDef_6683) : Prop :=
  R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, fun β => V β i ω)) ((aux_decl_805 (z i)).prod (aux_sym_7730.map fun ω β => V β i ω))

theorem aux_lem_19568 {Z : auxDef_6683} {z} {V : τ → auxDef_6683} (h : R.AuxNs131 Z z) (hi : R.AuxNs1655 Z V) : AuxNs4045 R Z z V := by
  refine of_eventually_filter_lem_45 (hi.add (aux_iff_lem_2029.1 h).2.2) (fun _ => le_of_measure_lem_10 _ _) (Eventually.of_forall fun i => ?_)
  refine (aux_le_lem_5041 _ ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map fun ω β => V β i ω)) _).trans (add_le_add le_rfl ?_)
  simpa using prod_le_of_measure_lem (aux_sym_7730.map (Z i)) (aux_decl_805 (z i)) (aux_sym_7730.map fun ω β => V β i ω) (aux_sym_7730.map fun ω β => V β i ω)

theorem AuxNs4045.aux_lem_9687 {Z : auxDef_6683} {z} {V : τ → auxDef_6683} (h : AuxNs4045 R Z z V) (l : ∀ i, Loc (Z i))
    (l' : ∀ β i, Loc (V β i)) (hz : R.AuxNs2477 z) : R.AuxNs131 Z z ∧ R.AuxNs1655 Z V := by
  have h₁ : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map (Z i)) (aux_decl_805 (z i)) := by
    refine of_eventually_filter_lem_45 h (fun _ => le_of_measure_lem_10 _ _) (Eventually.of_forall fun i => ?_)
    have := le_of_measurable_measure_lem_6 ((l i).aux_sym_352 (aux_sym_1256.Loc.aux_decl_151 fun β => l' β i)) Prod.fst
      ((aux_decl_805 (z i)).prod (aux_sym_7730.map fun ω β => V β i ω))
    rwa [Measure.map_fst_prod, measure_univ, one_smul] at this
  refine ⟨aux_iff_lem_2029.2 ⟨l, hz, h₁⟩,
    of_eventually_filter_lem_45 (IsBigO.add h h₁) (fun _ => le_of_measure_lem_10 _ _) (Eventually.of_forall fun i => ?_)⟩
  refine (aux_le_lem_5041 _ ((aux_decl_805 (z i)).prod (aux_sym_7730.map fun ω β => V β i ω)) _).trans (add_le_add le_rfl ?_)
  rw [eq_of_measure_lem_4 (aux_sym_7730.map (Z i))]
  simpa using prod_le_of_measure_lem (aux_decl_805 (z i)) (aux_sym_7730.map (Z i)) (aux_sym_7730.map fun ω β => V β i ω) (aux_sym_7730.map fun ω β => V β i ω)

section Index
variable {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β]

theorem exp_prod_le_lem_2 {Z : aux_sym_1797 → ℤ} {V : aux_sym_1797 → β} (l : Loc Z) (l' : Loc V) (z : ℝ) (f : β → ℤ) (N : ℝ) :
    aux_sym_5955 (aux_sym_7730.map fun ω => (Z ω + f (V ω), V ω)) ((aux_decl_805 z).prod (aux_sym_7730.map V)) ≤
      aux_sym_5955 (aux_sym_7730.map fun ω => (Z ω, V ω)) ((aux_decl_805 z).prod (aux_sym_7730.map V)) +
        (2 * |N| / Real.exp z + aux_sym_7730.real {ω | N < |(f (V ω) : ℝ)|}) := by
  refine (aux_le_lem_5041 _ _ _).trans (add_le_add
    (le_of_measurable_measure_lem_6 (l.aux_sym_352 l') (fun c => (c.1 + f c.2, c.2)) ((aux_decl_805 z).prod (aux_sym_7730.map V))) ?_)
  refine (prod_le_of_measure_lem_5 (aux_decl_805 z) (aux_decl_805 z) (aux_sym_7730.map V) (fun v x => x + f v) {v | N < |(f v : ℝ)|}
    (ε := 2 * |N| / Real.exp z) (by positivity) fun v aux_sym_6589 => ?_).trans ?_
  · refine (exp_le_lem_349 z (f v)).trans ?_
    have hN : |(f v : ℝ)| ≤ |N| := (not_lt.1 aux_sym_6589).trans (le_abs_self _)
    gcongr
  · rw [map_measureReal_apply (measurable_lem_45 l') MeasurableSet.of_discrete]
    rfl

theorem prod_le_of_measurable_measure_lem_2 {α γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [Countable γ] {Z : aux_sym_1797 → α} {V : aux_sym_1797 → β} (l : Loc Z) (l' : Loc V)
    (p : Measure α) [IsProbabilityMeasure p] (p' : Measure γ) [IsProbabilityMeasure p'] (f : α → γ) :
    aux_sym_5955 (aux_sym_7730.map fun ω => (f (Z ω), V ω)) (p'.prod (aux_sym_7730.map V)) ≤
      aux_sym_5955 (aux_sym_7730.map fun ω => (Z ω, V ω)) (p.prod (aux_sym_7730.map V)) + aux_sym_5955 (p.map f) p' := by
  refine (aux_le_lem_5041 _ _ _).trans (add_le_add (le_of_measurable_measure_lem_6 (l.aux_sym_352 l') (Prod.map f id) (p.prod (aux_sym_7730.map V))) ?_)
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  simpa using prod_le_of_measure_lem (p.map f) p' (aux_sym_7730.map V) (aux_sym_7730.map V)

theorem exp_prod_le_lem {W X : aux_sym_1797 → ℤ} {V : aux_sym_1797 → β} (aux_sym_3329 : Loc W) (l : Loc X) (l' : Loc V) (x : ℝ) {Q : ℕ}
    (hQ : 1 ≤ Q) (hi : IndepFun W (fun ω => (X ω, V ω)) aux_sym_7730) :
    aux_sym_5955 (aux_sym_7730.map fun ω => ((W ω / (Q : ℤ), X ω % (Q : ℤ)), V ω)) ((measureLogProdDef x Q).prod (aux_sym_7730.map V)) ≤
      (aux_sym_5955 (aux_sym_7730.map W) (aux_decl_805 x) + 2 * Q / Real.exp x) +
        (aux_sym_5955 (aux_sym_7730.map fun ω => (X ω, V ω)) ((aux_decl_805 x).prod (aux_sym_7730.map V)) + 2 * Q / Real.exp x) := by
  have := aux_lem_26072 (u := Q) (by exact_mod_cast hQ)
  have h_step_544 : Loc fun ω => W ω / (Q : ℤ) := aux_sym_3329.comp (· / (Q : ℤ))
  have h_step_13506 : Loc fun ω => (X ω % (Q : ℤ), V ω) := (l.comp (· % (Q : ℤ))).aux_sym_352 l'
  have hi' : IndepFun (fun ω => W ω / (Q : ℤ)) (fun ω => (X ω % (Q : ℤ), V ω)) aux_sym_7730 :=
    hi.comp (φ := (· / (Q : ℤ))) (ψ := Prod.map (· % (Q : ℤ)) id) Measurable.of_discrete Measurable.of_discrete
  have h₁ := le_of_measurable_measure_lem_6 (h_step_544.aux_sym_352 h_step_13506) MeasurableEquiv.prodAssoc.symm
    ((aux_decl_805 (x - Real.log Q)).prod ((measureDef_15 Q).prod (aux_sym_7730.map V)))
  rw [← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map, Measure.prodAssoc_prod] at h₁
  refine le_trans h₁ ?_
  rw [show aux_sym_7730.map (aux_sym_1256.aux_sym_352 _ _) = _ from hi'.map_prod_eq_prod_map_map (measurable_lem_45 h_step_544).aemeasurable
    (measurable_lem_45 h_step_13506).aemeasurable]
  refine (prod_le_of_measure_lem _ _ _ _).trans (add_le_add ?_ ?_)
  · exact (aux_le_lem_5041 _ _ _).trans (add_le_add (le_of_measurable_measure_lem_6 aux_sym_3329 (· / (Q : ℤ)) _) (exp_log_le_lem_68 x hQ))
  · exact (prod_le_of_measurable_measure_lem_2 l l' _ _ (· % (Q : ℤ))).trans (add_le_add le_rfl (exp_le_lem_286 x hQ))
end Index

theorem aux_lem_16904 {X Y : auxDef_6683} {x y} (hX : R.AuxNs131 X x) (hY : R.AuxNs131 Y y) (h : R.AuxNs1655 X fun _ : Unit => Y) :
    R.AuxNs212 ![X, Y] ![x, y] := by
  have := (AuxNs212.option hY hX h).comp ⟨![none, some ()], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

end aux_sym_4249.AuxNs1028.AuxNs594
