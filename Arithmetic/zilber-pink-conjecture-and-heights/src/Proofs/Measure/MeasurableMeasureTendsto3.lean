module

public import Proofs.Measure.MeasurableMeasureFilterLe3

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs594
open AuxNs6363

theorem of_eventually_filter_lem_45 {ι : Type} {l : Filter ι} {f a g : ι → ℝ} (ha : a =O[l] g) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ᶠ i in l, f i ≤ a i) : f =O[l] g := by
  have aux_sym_8343 : f =O[l] a := by
    refine IsBigO.of_bound' ?_
    filter_upwards [h] with i hi
    rw [Real.norm_of_nonneg (h0 i)]
    exact le_trans hi (le_abs_self _)
  exact aux_sym_8343.trans ha

variable {R : AuxNs6363} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem aux_lem_21035 (C : ℝ) : R.AuxNs803 fun i => C / R.J i := by
  have := (isBigO_refl (fun i => 1 / R.J i) (R.U : Filter ℕ)).const_mul_left C
  simpa only [mul_one_div, AuxNs803] using this

theorem eventually_filter_lt_lem_3 : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i :=
  Filter.Tendsto.eventually_gt_atTop tendsto_filter_lem_9 0

theorem exp_of_eventually_filter_lem {z : ℕ → ℝ} {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i ≤ Real.exp (z i)) :
    R.AuxNs803 fun i => 2 * u i / Real.exp (z i) := by
  apply of_eventually_filter_lem_45 (aux_lem_21035 2) (fun i => by positivity)
  filter_upwards [hu, eventually_filter_lt_lem_3] with i hi aux_sym_5952
  rw [div_le_div_iff₀ (Real.exp_pos _) aux_sym_5952]
  nlinarith

theorem eq_of_measurable_lem {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] {Z : aux_sym_1797 → α}
    (l : Loc Z) (f : α → β) : (aux_sym_7730.map Z).map f = aux_sym_7730.map fun ω => f (Z ω) := by
  rw [Measure.map_map Measurable.of_discrete (measurable_lem_45 l)]
  rfl

theorem le_of_measurable_measure_lem_6 {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] {Z : aux_sym_1797 → α} (l : Loc Z) (f : α → β) (p : Measure α) [IsProbabilityMeasure p] :
    aux_sym_5955 (aux_sym_7730.map fun ω => f (Z ω)) (p.map f) ≤ aux_sym_5955 (aux_sym_7730.map Z) p := by
  have := aux_le_lem_1140 (aux_sym_7730.map Z) p f
  rwa [eq_of_measurable_lem l] at this

theorem measure_eq_lem_11 {Z : aux_sym_1797 → ℤ} (l : Loc Z) (p : Measure ℤ) [IsProbabilityMeasure p] :
    aux_sym_5955 (aux_sym_7730.map fun ω (_ : Unit) => Z ω) (Measure.pi fun _ => p) = aux_sym_5955 (aux_sym_7730.map Z) p := by
  have e := measurePreserving_funUnique p Unit
  apply le_antisymm
  · have h := le_of_measurable_measure_lem_6 l (MeasurableEquiv.funUnique Unit ℤ).symm p
    rw [e.symm.map_eq] at h
    exact h
  · have h := le_of_measurable_measure_lem_6 (l.comp fun x (_ : Unit) => x) (MeasurableEquiv.funUnique Unit ℤ) (Measure.pi fun _ => p)
    rw [e.map_eq] at h
    exact h

theorem aux_iff_lem_2029 {Z : auxDef_6683} {z} : R.AuxNs131 Z z ↔
    (∀ i, Loc (Z i)) ∧ R.AuxNs2477 z ∧ R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map (Z i)) (aux_decl_805 (z i)) := by
  refine ⟨fun ⟨l, hz, h⟩ => ⟨l (), hz (), ?_⟩, fun ⟨l, hz, h⟩ => ⟨fun _ => l, fun _ => hz, ?_⟩⟩
  · simpa only [measure_eq_lem_11 (l () _)] using h
  · simpa only [measure_eq_lem_11 (l _)] using h

def AuxNs4045 (R : AuxNs6363) (Z : auxDef_6683) (z : ℕ → ℝ) (V : τ → auxDef_6683) : Prop :=
  R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, fun β => V β i ω)) ((aux_decl_805 (z i)).prod (aux_sym_7730.map fun ω β => V β i ω))

theorem aux_lem_19568 {Z : auxDef_6683} {z} {V : τ → auxDef_6683} (h : R.AuxNs131 Z z) (hi : R.AuxNs1655 Z V) : AuxNs4045 R Z z V := by
  have hs := (aux_iff_lem_2029.1 h).2.2
  apply of_eventually_filter_lem_45 (hi.add hs) (fun _ => le_of_measure_lem_10 _ _) (Eventually.of_forall fun i => ?_)
  set aux_sym_9621 := aux_sym_7730.map fun ω β => V β i ω
  have step := aux_le_lem_5041 (aux_sym_7730.map fun ω => (Z i ω, fun β => V β i ω)) ((aux_sym_7730.map (Z i)).prod aux_sym_9621)
    ((aux_decl_805 (z i)).prod aux_sym_9621)
  have aux_sym_8200 : aux_sym_5955 ((aux_sym_7730.map (Z i)).prod aux_sym_9621) ((aux_decl_805 (z i)).prod aux_sym_9621) ≤ aux_sym_5955 (aux_sym_7730.map (Z i)) (aux_decl_805 (z i)) := by
    simpa using prod_le_of_measure_lem (aux_sym_7730.map (Z i)) (aux_decl_805 (z i)) aux_sym_9621 aux_sym_9621
  exact step.trans (add_le_add le_rfl aux_sym_8200)

theorem AuxNs4045.aux_lem_9687 {Z : auxDef_6683} {z} {V : τ → auxDef_6683} (h : AuxNs4045 R Z z V) (l : ∀ i, Loc (Z i))
    (l' : ∀ β i, Loc (V β i)) (hz : R.AuxNs2477 z) : R.AuxNs131 Z z ∧ R.AuxNs1655 Z V := by
  have aux_sym_5944 : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map (Z i)) (aux_decl_805 (z i)) := by
    apply of_eventually_filter_lem_45 h (fun _ => le_of_measure_lem_10 _ _) (Eventually.of_forall fun i => ?_)
    have hf := le_of_measurable_measure_lem_6 ((l i).aux_sym_352 (aux_sym_1256.Loc.aux_decl_151 fun β => l' β i)) Prod.fst
      ((aux_decl_805 (z i)).prod (aux_sym_7730.map fun ω β => V β i ω))
    rw [Measure.map_fst_prod, measure_univ, one_smul] at hf
    exact hf
  refine ⟨aux_iff_lem_2029.2 ⟨l, hz, aux_sym_5944⟩, ?_⟩
  apply of_eventually_filter_lem_45 (h.add aux_sym_5944) (fun _ => le_of_measure_lem_10 _ _) (Eventually.of_forall fun i => ?_)
  set aux_sym_9621 := aux_sym_7730.map fun ω β => V β i ω
  have step := aux_le_lem_5041 (aux_sym_7730.map fun ω => (Z i ω, fun β => V β i ω)) ((aux_decl_805 (z i)).prod aux_sym_9621)
    ((aux_sym_7730.map (Z i)).prod aux_sym_9621)
  have aux_sym_8200 : aux_sym_5955 ((aux_decl_805 (z i)).prod aux_sym_9621) ((aux_sym_7730.map (Z i)).prod aux_sym_9621) ≤ aux_sym_5955 (aux_sym_7730.map (Z i)) (aux_decl_805 (z i)) := by
    rw [eq_of_measure_lem_4 (aux_sym_7730.map (Z i))]
    simpa using prod_le_of_measure_lem (aux_decl_805 (z i)) (aux_sym_7730.map (Z i)) aux_sym_9621 aux_sym_9621
  exact step.trans (add_le_add le_rfl aux_sym_8200)

section Index
variable {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β]

theorem exp_prod_le_lem_2 {Z : aux_sym_1797 → ℤ} {V : aux_sym_1797 → β} (l : Loc Z) (l' : Loc V) (z : ℝ) (f : β → ℤ) (N : ℝ) :
    aux_sym_5955 (aux_sym_7730.map fun ω => (Z ω + f (V ω), V ω)) ((aux_decl_805 z).prod (aux_sym_7730.map V)) ≤
      aux_sym_5955 (aux_sym_7730.map fun ω => (Z ω, V ω)) ((aux_decl_805 z).prod (aux_sym_7730.map V)) +
        (2 * |N| / Real.exp z + aux_sym_7730.real {ω | N < |(f (V ω) : ℝ)|}) := by
  set g : ℤ × β → ℤ × β := fun c => (c.1 + f c.2, c.2)
  have h_step_35130 := le_of_measurable_measure_lem_6 (l.aux_sym_352 l') g ((aux_decl_805 z).prod (aux_sym_7730.map V))
  have h_step_29447 : aux_sym_5955 (((aux_decl_805 z).prod (aux_sym_7730.map V)).map g) ((aux_decl_805 z).prod (aux_sym_7730.map V)) ≤
      2 * |N| / Real.exp z + aux_sym_7730.real {ω | N < |(f (V ω) : ℝ)|} := by
    have aux_sym_903 : ∀ v ∉ {v | N < |(f v : ℝ)|}, aux_sym_5955 ((aux_decl_805 z).map fun x => x + f v) (aux_decl_805 z) ≤ 2 * |N| / Real.exp z := by
      intro v aux_sym_6589
      have hN : |(f v : ℝ)| ≤ |N| := le_trans (not_lt.1 aux_sym_6589) (le_abs_self N)
      calc _ ≤ _ := exp_le_lem_349 z (f v)
        _ ≤ _ := by gcongr
    refine (prod_le_of_measure_lem_5 (aux_decl_805 z) (aux_decl_805 z) (aux_sym_7730.map V) (fun v x => x + f v) {v | N < |(f v : ℝ)|}
      (ε := 2 * |N| / Real.exp z) (by positivity) aux_sym_903).trans (le_of_eq ?_)
    rw [map_measureReal_apply (measurable_lem_45 l') MeasurableSet.of_discrete]
    rfl
  exact (aux_le_lem_5041 _ _ _).trans (add_le_add h_step_35130 h_step_29447)

theorem prod_le_of_measurable_measure_lem_2 {α γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [Countable γ] {Z : aux_sym_1797 → α} {V : aux_sym_1797 → β} (l : Loc Z) (l' : Loc V)
    (p : Measure α) [IsProbabilityMeasure p] (p' : Measure γ) [IsProbabilityMeasure p'] (f : α → γ) :
    aux_sym_5955 (aux_sym_7730.map fun ω => (f (Z ω), V ω)) (p'.prod (aux_sym_7730.map V)) ≤
      aux_sym_5955 (aux_sym_7730.map fun ω => (Z ω, V ω)) (p.prod (aux_sym_7730.map V)) + aux_sym_5955 (p.map f) p' := by
  have h_step_35130 := le_of_measurable_measure_lem_6 (l.aux_sym_352 l') (Prod.map f id) (p.prod (aux_sym_7730.map V))
  have h_step_29447 : aux_sym_5955 ((p.prod (aux_sym_7730.map V)).map (Prod.map f id)) (p'.prod (aux_sym_7730.map V)) ≤ aux_sym_5955 (p.map f) p' := by
    rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
    simpa using prod_le_of_measure_lem (p.map f) p' (aux_sym_7730.map V) (aux_sym_7730.map V)
  exact (aux_le_lem_5041 _ _ _).trans (add_le_add h_step_35130 h_step_29447)

theorem exp_prod_le_lem {W X : aux_sym_1797 → ℤ} {V : aux_sym_1797 → β} (aux_sym_3329 : Loc W) (l : Loc X) (l' : Loc V) (x : ℝ) {Q : ℕ}
    (hQ : 1 ≤ Q) (hi : IndepFun W (fun ω => (X ω, V ω)) aux_sym_7730) :
    aux_sym_5955 (aux_sym_7730.map fun ω => ((W ω / (Q : ℤ), X ω % (Q : ℤ)), V ω)) ((measureLogProdDef x Q).prod (aux_sym_7730.map V)) ≤
      (aux_sym_5955 (aux_sym_7730.map W) (aux_decl_805 x) + 2 * Q / Real.exp x) +
        (aux_sym_5955 (aux_sym_7730.map fun ω => (X ω, V ω)) ((aux_decl_805 x).prod (aux_sym_7730.map V)) + 2 * Q / Real.exp x) := by
  have := aux_lem_26072 (u := Q) (by exact_mod_cast hQ)
  have lq : Loc fun ω => W ω / (Q : ℤ) := aux_sym_3329.comp (· / (Q : ℤ))
  have aux_sym_8942 : Loc fun ω => (X ω % (Q : ℤ), V ω) := (l.comp (· % (Q : ℤ))).aux_sym_352 l'
  have hind : IndepFun (fun ω => W ω / (Q : ℤ)) (fun ω => (X ω % (Q : ℤ), V ω)) aux_sym_7730 :=
    hi.comp (φ := (· / (Q : ℤ))) (ψ := Prod.map (· % (Q : ℤ)) id) Measurable.of_discrete Measurable.of_discrete
  have h_step_45794 := le_of_measurable_measure_lem_6 (lq.aux_sym_352 aux_sym_8942) MeasurableEquiv.prodAssoc.symm
    ((aux_decl_805 (x - Real.log Q)).prod ((measureDef_15 Q).prod (aux_sym_7730.map V)))
  rw [← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map, Measure.prodAssoc_prod] at h_step_45794
  apply h_step_45794.trans
  rw [show aux_sym_7730.map (aux_sym_1256.aux_sym_352 _ _) = _ from hind.map_prod_eq_prod_map_map (measurable_lem_45 lq).aemeasurable
    (measurable_lem_45 aux_sym_8942).aemeasurable]
  apply (prod_le_of_measure_lem _ _ _ _).trans
  apply add_le_add
  · exact (aux_le_lem_5041 _ _ _).trans (add_le_add (le_of_measurable_measure_lem_6 aux_sym_3329 (· / (Q : ℤ)) _) (exp_log_le_lem_68 x hQ))
  · exact (prod_le_of_measurable_measure_lem_2 l l' _ _ (· % (Q : ℤ))).trans (add_le_add le_rfl (exp_le_lem_286 x hQ))
end Index

theorem aux_lem_16904 {X Y : auxDef_6683} {x y} (hX : R.AuxNs131 X x) (hY : R.AuxNs131 Y y) (h : R.AuxNs1655 X fun _ : Unit => Y) :
    R.AuxNs212 ![X, Y] ![x, y] := by
  have hc := (AuxNs212.option hY hX h).comp ⟨![none, some ()], by decide⟩
  convert hc using 1 <;> funext a <;> fin_cases a <;> rfl

end aux_sym_4249.AuxNs1028.AuxNs594
