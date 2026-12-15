module

public import Proofs.ConvexMeasure.HeightsBoxConvexMeasureLePart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureIndexNs
open ConvexMeasureNs2052

theorem convex_measure_eq_lem_7324 {ι : Type} {l : Filter ι} {f a g : ι → ℝ} (ha : a =O[l] g) (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ᶠ i in l, f i ≤ a i) : f =O[l] g := by
  have matrix_eq_lem_2288 : f =O[l] a := by
    refine IsBigO.of_bound' ?_
    filter_upwards [h] with i hi
    rw [Real.norm_of_nonneg (h0 i)]
    exact le_trans hi (le_abs_self _)
  exact matrix_eq_lem_2288.trans ha

variable {R : ConvexMeasureNs2052} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem convex_measure_eventually_lem_90 (C : ℝ) : R.ConvexMeasureNs178 fun i => C / R.J i := by
  have := (isBigO_refl (fun i => 1 / R.J i) (R.U : Filter ℕ)).const_mul_left C
  simpa only [mul_one_div, ConvexMeasureNs178] using this

theorem exp_eventually_lem_2 : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i :=
  Filter.Tendsto.eventually_gt_atTop tendsto_abs_eventually_lem_2 0

theorem exp_eq_lem_38 {z : ℕ → ℝ} {u : ℕ → ℕ} (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i ≤ Real.exp (z i)) :
    R.ConvexMeasureNs178 fun i => 2 * u i / Real.exp (z i) := by
  apply convex_measure_eq_lem_7324 (convex_measure_eventually_lem_90 2) (fun i => by positivity)
  filter_upwards [hu, exp_eventually_lem_2] with i hi matrix_eq_zero_lem_168
  rw [div_le_div_iff₀ (Real.exp_pos _) matrix_eq_zero_lem_168]
  nlinarith

theorem convex_measure_eq_of_measurable_lem_4 {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] {Z : towerBound → α}
    (l : Loc Z) (f : α → β) : (CoreArithmeticInjNs2.map Z).map f = CoreArithmeticInjNs2.map fun ω => f (Z ω) := by
  rw [Measure.map_map Measurable.of_discrete (measurable_eq_lem_70 l)]
  rfl

theorem convex_measure_le_of_measurable_lem_20 {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] {Z : towerBound → α} (l : Loc Z) (f : α → β) (p : Measure α) [IsProbabilityMeasure p] :
    absMeasurableDef (CoreArithmeticInjNs2.map fun ω => f (Z ω)) (p.map f) ≤ absMeasurableDef (CoreArithmeticInjNs2.map Z) p := by
  have := discr_measurable_le_lem (CoreArithmeticInjNs2.map Z) p f
  rwa [convex_measure_eq_of_measurable_lem_4 l] at this

theorem convex_measure_eq_lem_4870 {Z : towerBound → ℤ} (l : Loc Z) (p : Measure ℤ) [IsProbabilityMeasure p] :
    absMeasurableDef (CoreArithmeticInjNs2.map fun ω (_ : Unit) => Z ω) (Measure.pi fun _ => p) = absMeasurableDef (CoreArithmeticInjNs2.map Z) p := by
  have e := measurePreserving_funUnique p Unit
  apply le_antisymm
  · have h := convex_measure_le_of_measurable_lem_20 l (MeasurableEquiv.funUnique Unit ℤ).symm p
    rw [e.symm.map_eq] at h
    exact h
  · have h := convex_measure_le_of_measurable_lem_20 (l.comp fun x (_ : Unit) => x) (MeasurableEquiv.funUnique Unit ℤ) (Measure.pi fun _ => p)
    rw [e.map_eq] at h
    exact h

theorem convex_measure_iff_lem_352 {Z : convexMeasureDef_416} {z} : R.ConvexMeasureNs40 Z z ↔
    (∀ i, Loc (Z i)) ∧ R.ConvexMeasureNs764 z ∧ R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map (Z i)) (expDef_50 (z i)) := by
  refine ⟨fun ⟨l, hz, h⟩ => ⟨l (), hz (), ?_⟩, fun ⟨l, hz, h⟩ => ⟨fun _ => l, fun _ => hz, ?_⟩⟩
  · simpa only [convex_measure_eq_lem_4870 (l () _)] using h
  · simpa only [convex_measure_eq_lem_4870 (l _)] using h

def ConvexMeasureIndexNs2 (R : ConvexMeasureNs2052) (Z : convexMeasureDef_416) (z : ℕ → ℝ) (V : τ → convexMeasureDef_416) : Prop :=
  R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, fun β => V β i ω)) ((expDef_50 (z i)).prod (CoreArithmeticInjNs2.map fun ω β => V β i ω))

theorem convex_measure_eq_lem_4398 {Z : convexMeasureDef_416} {z} {V : τ → convexMeasureDef_416} (h : R.ConvexMeasureNs40 Z z) (hi : R.ConvexMeasureNs492 Z V) : ConvexMeasureIndexNs2 R Z z V := by
  have hs := (convex_measure_iff_lem_352.1 h).2.2
  apply convex_measure_eq_lem_7324 (hi.add hs) (fun _ => convex_measure_le_lem_3812 _ _) (Eventually.of_forall fun i => ?_)
  set MatrixLinearNs2564 := CoreArithmeticInjNs2.map fun ω β => V β i ω
  have step := convex_measure_le_lem_2026 (CoreArithmeticInjNs2.map fun ω => (Z i ω, fun β => V β i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod MatrixLinearNs2564)
    ((expDef_50 (z i)).prod MatrixLinearNs2564)
  have mvpoly_poly_tot_deg_le_lem_206 : absMeasurableDef ((CoreArithmeticInjNs2.map (Z i)).prod MatrixLinearNs2564) ((expDef_50 (z i)).prod MatrixLinearNs2564) ≤ absMeasurableDef (CoreArithmeticInjNs2.map (Z i)) (expDef_50 (z i)) := by
    simpa using convex_measure_le_lem_218 (CoreArithmeticInjNs2.map (Z i)) (expDef_50 (z i)) MatrixLinearNs2564 MatrixLinearNs2564
  exact step.trans (add_le_add le_rfl mvpoly_poly_tot_deg_le_lem_206)

theorem ConvexMeasureIndexNs2.convex_measure_prop_lem_500 {Z : convexMeasureDef_416} {z} {V : τ → convexMeasureDef_416} (h : ConvexMeasureIndexNs2 R Z z V) (l : ∀ i, Loc (Z i))
    (l' : ∀ β i, Loc (V β i)) (hz : R.ConvexMeasureNs764 z) : R.ConvexMeasureNs40 Z z ∧ R.ConvexMeasureNs492 Z V := by
  have IsConvexMeasureExistsPred82 : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map (Z i)) (expDef_50 (z i)) := by
    apply convex_measure_eq_lem_7324 h (fun _ => convex_measure_le_lem_3812 _ _) (Eventually.of_forall fun i => ?_)
    have hf := convex_measure_le_of_measurable_lem_20 ((l i).mvpoly_poly_eq_lem_28 (MatrixLinearNs370.Loc.coreArithmeticDef_34 fun β => l' β i)) Prod.fst
      ((expDef_50 (z i)).prod (CoreArithmeticInjNs2.map fun ω β => V β i ω))
    rw [Measure.map_fst_prod, measure_univ, one_smul] at hf
    exact hf
  refine ⟨convex_measure_iff_lem_352.2 ⟨l, hz, IsConvexMeasureExistsPred82⟩, ?_⟩
  apply convex_measure_eq_lem_7324 (h.add IsConvexMeasureExistsPred82) (fun _ => convex_measure_le_lem_3812 _ _) (Eventually.of_forall fun i => ?_)
  set MatrixLinearNs2564 := CoreArithmeticInjNs2.map fun ω β => V β i ω
  have step := convex_measure_le_lem_2026 (CoreArithmeticInjNs2.map fun ω => (Z i ω, fun β => V β i ω)) ((expDef_50 (z i)).prod MatrixLinearNs2564)
    ((CoreArithmeticInjNs2.map (Z i)).prod MatrixLinearNs2564)
  have mvpoly_poly_tot_deg_le_lem_206 : absMeasurableDef ((expDef_50 (z i)).prod MatrixLinearNs2564) ((CoreArithmeticInjNs2.map (Z i)).prod MatrixLinearNs2564) ≤ absMeasurableDef (CoreArithmeticInjNs2.map (Z i)) (expDef_50 (z i)) := by
    rw [convex_measure_eq_zero_lem_282 (CoreArithmeticInjNs2.map (Z i))]
    simpa using convex_measure_le_lem_218 (expDef_50 (z i)) (CoreArithmeticInjNs2.map (Z i)) MatrixLinearNs2564 MatrixLinearNs2564
  exact step.trans (add_le_add le_rfl mvpoly_poly_tot_deg_le_lem_206)

section Index
variable {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β] [Countable β]

theorem exp_abs_le_lem_16 {Z : towerBound → ℤ} {V : towerBound → β} (l : Loc Z) (l' : Loc V) (z : ℝ) (f : β → ℤ) (N : ℝ) :
    absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z ω + f (V ω), V ω)) ((expDef_50 z).prod (CoreArithmeticInjNs2.map V)) ≤
      absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z ω, V ω)) ((expDef_50 z).prod (CoreArithmeticInjNs2.map V)) +
        (2 * |N| / Real.exp z + CoreArithmeticInjNs2.real {ω | N < |(f (V ω) : ℝ)|}) := by
  set g : ℤ × β → ℤ × β := fun c => (c.1 + f c.2, c.2)
  have h_eq_hyp_6100 := convex_measure_le_of_measurable_lem_20 (l.mvpoly_poly_eq_lem_28 l') g ((expDef_50 z).prod (CoreArithmeticInjNs2.map V))
  have h_mem_hyp_2252 : absMeasurableDef (((expDef_50 z).prod (CoreArithmeticInjNs2.map V)).map g) ((expDef_50 z).prod (CoreArithmeticInjNs2.map V)) ≤
      2 * |N| / Real.exp z + CoreArithmeticInjNs2.real {ω | N < |(f (V ω) : ℝ)|} := by
    have prod_prop_lem : ∀ v ∉ {v | N < |(f v : ℝ)|}, absMeasurableDef ((expDef_50 z).map fun x => x + f v) (expDef_50 z) ≤ 2 * |N| / Real.exp z := by
      intro v core_arithmetic_eq_lem_15176
      have hN : |(f v : ℝ)| ≤ |N| := le_trans (not_lt.1 core_arithmetic_eq_lem_15176) (le_abs_self N)
      calc _ ≤ _ := exp_abs_le_lem_48 z (f v)
        _ ≤ _ := by gcongr
    refine (convex_measure_le_lem_4314 (expDef_50 z) (expDef_50 z) (CoreArithmeticInjNs2.map V) (fun v x => x + f v) {v | N < |(f v : ℝ)|}
      (ε := 2 * |N| / Real.exp z) (by positivity) prod_prop_lem).trans (le_of_eq ?_)
    rw [map_measureReal_apply (measurable_eq_lem_70 l') MeasurableSet.of_discrete]
    rfl
  exact (convex_measure_le_lem_2026 _ _ _).trans (add_le_add h_eq_hyp_6100 h_mem_hyp_2252)

theorem convex_measure_le_of_measurable_lem_60 {α γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [Countable α]
    [MeasurableSpace γ] [DiscreteMeasurableSpace γ] [Countable γ] {Z : towerBound → α} {V : towerBound → β} (l : Loc Z) (l' : Loc V)
    (p : Measure α) [IsProbabilityMeasure p] (p' : Measure γ) [IsProbabilityMeasure p'] (f : α → γ) :
    absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (f (Z ω), V ω)) (p'.prod (CoreArithmeticInjNs2.map V)) ≤
      absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z ω, V ω)) (p.prod (CoreArithmeticInjNs2.map V)) + absMeasurableDef (p.map f) p' := by
  have h_eq_hyp_6100 := convex_measure_le_of_measurable_lem_20 (l.mvpoly_poly_eq_lem_28 l') (Prod.map f id) (p.prod (CoreArithmeticInjNs2.map V))
  have h_mem_hyp_2252 : absMeasurableDef ((p.prod (CoreArithmeticInjNs2.map V)).map (Prod.map f id)) (p'.prod (CoreArithmeticInjNs2.map V)) ≤ absMeasurableDef (p.map f) p' := by
    rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
    simpa using convex_measure_le_lem_218 (p.map f) p' (CoreArithmeticInjNs2.map V) (CoreArithmeticInjNs2.map V)
  exact (convex_measure_le_lem_2026 _ _ _).trans (add_le_add h_eq_hyp_6100 h_mem_hyp_2252)

theorem exp_le_lem_70 {W X : towerBound → ℤ} {V : towerBound → β} (ideal_mem_lem_64 : Loc W) (l : Loc X) (l' : Loc V) (x : ℝ) {Q : ℕ}
    (hQ : 1 ≤ Q) (hi : IndepFun W (fun ω => (X ω, V ω)) CoreArithmeticInjNs2) :
    absMeasurableDef (CoreArithmeticInjNs2.map fun ω => ((W ω / (Q : ℤ), X ω % (Q : ℤ)), V ω)) ((IsLogLePred2 x Q).prod (CoreArithmeticInjNs2.map V)) ≤
      (absMeasurableDef (CoreArithmeticInjNs2.map W) (expDef_50 x) + 2 * Q / Real.exp x) +
        (absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (X ω, V ω)) ((expDef_50 x).prod (CoreArithmeticInjNs2.map V)) + 2 * Q / Real.exp x) := by
  have := exp_le_lem_536 (u := Q) (by exact_mod_cast hQ)
  have lq : Loc fun ω => W ω / (Q : ℤ) := ideal_mem_lem_64.comp (· / (Q : ℤ))
  have primeDef_224 : Loc fun ω => (X ω % (Q : ℤ), V ω) := (l.comp (· % (Q : ℤ))).mvpoly_poly_eq_lem_28 l'
  have hind : IndepFun (fun ω => W ω / (Q : ℤ)) (fun ω => (X ω % (Q : ℤ), V ω)) CoreArithmeticInjNs2 :=
    hi.comp (φ := (· / (Q : ℤ))) (ψ := Prod.map (· % (Q : ℤ)) id) Measurable.of_discrete Measurable.of_discrete
  have h_eq_hyp_7968 := convex_measure_le_of_measurable_lem_20 (lq.mvpoly_poly_eq_lem_28 primeDef_224) MeasurableEquiv.prodAssoc.symm
    ((expDef_50 (x - Real.log Q)).prod ((IsConvexMeasureLePred120 Q).prod (CoreArithmeticInjNs2.map V)))
  rw [← Measure.prodAssoc_prod, MeasurableEquiv.map_symm_map, Measure.prodAssoc_prod] at h_eq_hyp_7968
  apply h_eq_hyp_7968.trans
  rw [show CoreArithmeticInjNs2.map (MatrixLinearNs370.mvpoly_poly_eq_lem_28 _ _) = _ from hind.map_prod_eq_prod_map_map (measurable_eq_lem_70 lq).aemeasurable
    (measurable_eq_lem_70 primeDef_224).aemeasurable]
  apply (convex_measure_le_lem_218 _ _ _ _).trans
  apply add_le_add
  · exact (convex_measure_le_lem_2026 _ _ _).trans (add_le_add (convex_measure_le_of_measurable_lem_20 ideal_mem_lem_64 (· / (Q : ℤ)) _) (log_exp_le_lem_102 x hQ))
  · exact (convex_measure_le_of_measurable_lem_60 l l' _ _ (· % (Q : ℤ))).trans (add_le_add le_rfl (exp_le_lem_552 x hQ))
end Index

theorem convex_measure_prop_lem_888 {X Y : convexMeasureDef_416} {x y} (hX : R.ConvexMeasureNs40 X x) (hY : R.ConvexMeasureNs40 Y y) (h : R.ConvexMeasureNs492 X fun _ : Unit => Y) :
    R.ConvexMeasureNs52 ![X, Y] ![x, y] := by
  have hc := (ConvexMeasureNs52.option hY hX h).comp ⟨![none, some ()], by decide⟩
  convert hc using 1 <;> funext a <;> fin_cases a <;> rfl

end PlacedTensorLiouville.Heights.ConvexMeasureIndexNs
