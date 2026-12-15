module

public import Proofs.ConvexMeasure.HeightsSchemesCurvesNs400
import Proofs.ConvexMeasure.ConvexMeasurePiNsPiConvexMeasureEq

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

namespace PlacedTensorLiouville.Heights

theorem measurable_eq_lem_70 {α : Type} [MeasurableSpace α] {f : towerBound → α} (h : Loc f) : Measurable f := by
  obtain ⟨I, hI⟩ := h
  have : Nonempty α := ⟨f fun _ => 0⟩
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact Measurable.of_discrete.comp (Measurable.of_eval fun n => measurable_pi_apply n.1)

private theorem measurable_eq_lem_36 (n : CombinatoricsGraphNs16) : Loc fun ω : towerBound => ω n :=
  ⟨{n}, fun _ _ h => h n (by simp)⟩

theorem measurable_eq_lem_66 (g : SchemesCurvesNs400) : Measurable (g.1 : towerBound → towerBound) :=
  Measurable.of_eval fun n => measurable_eq_lem_70 ((measurable_eq_lem_36 n).convex_measure_eq_lem_1760 g⁻¹)

theorem convex_measure_mem_lem_222 (g : SchemesCurvesNs400) : CoreArithmeticInjNs2.map g.1 = CoreArithmeticInjNs2 := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hl : Loc fun ω : towerBound => ω ∈ (s : Set CombinatoricsGraphNs16).pi t :=
    ⟨s, fun ω ω' h => propext (forall₂_congr fun n hn => by rw [h n hn])⟩
  have hm : MeasurableSet ((s : Set CombinatoricsGraphNs16).pi t) := MeasurableSet.pi s.countable_toSet fun n _ => ht n
  have h : CoreArithmeticInjNs2.real (g.1 ⁻¹' (s : Set CombinatoricsGraphNs16).pi t) = CoreArithmeticInjNs2.real ((s : Set CombinatoricsGraphNs16).pi t) := MatrixLinearNs370.convex_measure_eq_lem_3330 g⁻¹ hl
  rw [Measure.map_apply (measurable_eq_lem_66 g) hm,
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 h]
  exact Measure.infinitePi_pi _ fun n _ => ht n

instance (z : ℝ) : IsProbabilityMeasure (expDef_50 z) := ConvexMeasurePiNs.card_mem_lem_10 z

section IsPolynomialRingsEqPred1002
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
theorem convex_measure_le_lem_3812 (p q : Measure α) : 0 ≤ absMeasurableDef p q := Real.iSup_nonneg fun _ => abs_nonneg _
theorem convex_measure_eq_zero_lem_282 (p q : Measure α) : absMeasurableDef p q = absMeasurableDef q p := by simp only [absMeasurableDef, abs_sub_comm]
@[simp] theorem abs_eq_zero_lem_432 (p : Measure α) : absMeasurableDef p p = 0 := by simp [absMeasurableDef]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]
theorem abs_le_lem_1066 (A : Set α) : |p.real A - q.real A| ≤ absMeasurableDef p q := by
  refine le_ciSup (f := fun A : Set α => |p.real A - q.real A|) ⟨1, ?_⟩ A
  rintro _ ⟨A, rfl⟩
  have h₁ : p.real A ≤ 1 := measureReal_le_one
  have h₂ : q.real A ≤ 1 := measureReal_le_one
  have h₃ : 0 ≤ p.real A := measureReal_nonneg
  have h₄ : 0 ≤ q.real A := measureReal_nonneg
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem convex_measure_le_lem_2026 : absMeasurableDef p r ≤ absMeasurableDef p q + absMeasurableDef q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (abs_le_lem_1066 p q A) (abs_le_lem_1066 q r A))
theorem discr_measurable_le_lem (f : α → β) : absMeasurableDef (p.map f) (q.map f) ≤ absMeasurableDef p q := by
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  exact abs_le_lem_1066 p q _

private theorem convex_measure_le_lem_426 (A : Set α) : p A ≤ q A + ENNReal.ofReal (absMeasurableDef p q) := by
  have h := (abs_sub_le_iff.1 (abs_le_lem_1066 p q A)).1
  rw [sub_le_iff_le_add'] at h
  have h₂ := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_add measureReal_nonneg (convex_measure_le_lem_3812 p q), ofReal_measureReal, ofReal_measureReal] at h₂

private theorem convex_measure_le_of_measurable_lem_36 (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A : Set (α × β)} (hA : MeasurableSet A) : (p.prod p').real A ≤ (q.prod q').real A + (absMeasurableDef p q + absMeasurableDef p' q') := by
  have h₁ : (p.prod p') A ≤ (q.prod p') A + ENNReal.ofReal (absMeasurableDef p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => convex_measure_le_lem_426 p q _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₂ : (q.prod p') A ≤ (q.prod q') A + ENNReal.ofReal (absMeasurableDef p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => convex_measure_le_lem_426 p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₃ := ENNReal.toReal_mono (by finiteness) (h₁.trans (add_le_add h₂ le_rfl))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (convex_measure_le_lem_3812 _ _), ENNReal.toReal_ofReal (convex_measure_le_lem_3812 _ _)] at h₃
  simp only [measureReal_def]
  linarith

theorem convex_measure_le_lem_218 [Countable β] (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q'] :
    absMeasurableDef (p.prod p') (q.prod q') ≤ absMeasurableDef p q + absMeasurableDef p' q' := by
  refine ciSup_le fun A => ?_
  have hA : MeasurableSet A := by
    have e : A = ⋃ y, ((fun x => (x, y)) ⁻¹' A) ×ˢ {y} := by
      ext ⟨x, y⟩
      simp
    rw [e]
    exact MeasurableSet.iUnion fun y => MeasurableSet.of_discrete.prod MeasurableSet.of_discrete
  have h₁ := convex_measure_le_of_measurable_lem_36 p q p' q' hA
  have h₂ := convex_measure_le_of_measurable_lem_36 q p q' p' hA
  rw [convex_measure_eq_zero_lem_282 q p, convex_measure_eq_zero_lem_282 q' p'] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem sum_le_lem_1118 [Countable α] {σ : Type} [Fintype σ] (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] : absMeasurableDef (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, absMeasurableDef (μ a) (ν a) := by
  revert μ ν
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)], absMeasurableDef (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, absMeasurableDef (μ a) (ν a)) ?_ ?_ ?_ σ
  · intro σ τ _ e ih μ ν _ _
    let : Fintype σ := Fintype.ofEquiv τ e.symm
    have h := discr_measurable_le_lem (Measure.pi fun a => μ (e a)) (Measure.pi fun a => ν (e a))
      fun x b => x (e.symm.toEmbedding b)
    rw [ConvexMeasurePiNs.convex_measure_eq_lem_1242, ConvexMeasurePiNs.convex_measure_eq_lem_1242] at h
    simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at h
    exact h.trans ((ih _ _).trans_eq (e.sum_comp fun b => absMeasurableDef (μ b) (ν b)))
  · intro μ ν _ _
    simp [Subsingleton.elim μ ν]
  · intro σ _ ih μ ν _ _
    have e : ∀ ρ : Option σ → Measure α, ρ = fun o => o.elim (ρ none) fun a => ρ (some a) :=
      fun ρ => funext fun o => by cases o <;> rfl
    have h := discr_measurable_le_lem ((μ none).prod (Measure.pi fun a => μ (some a)))
      ((ν none).prod (Measure.pi fun a => ν (some a))) fun c (o : Option σ) => o.elim c.1 c.2
    rw [ConvexMeasurePiNs.convex_measure_eq_lem_712, ConvexMeasurePiNs.convex_measure_eq_lem_712, ← e, ← e] at h
    rw [Fintype.sum_option]
    exact h.trans ((convex_measure_le_lem_218 _ _ _ _).trans (add_le_add le_rfl (ih _ _)))

theorem abs_ne_lem_38 {f g : towerBound → α} (hf : Loc f) (hg : Loc g) :
    absMeasurableDef (CoreArithmeticInjNs2.map f) (CoreArithmeticInjNs2.map g) ≤ CoreArithmeticInjNs2.real {ω | f ω ≠ g ω} := by
  have key : ∀ (f g : towerBound → α) (A : Set α), CoreArithmeticInjNs2.real (f ⁻¹' A) ≤ CoreArithmeticInjNs2.real (g ⁻¹' A) + CoreArithmeticInjNs2.real {ω | f ω ≠ g ω} := by
    intro f g A
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases h : f ω = g ω
    · exact Or.inl (show g ω ∈ A from h ▸ hω)
    · exact Or.inr h
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply (measurable_eq_lem_70 hf) MeasurableSet.of_discrete,
    map_measureReal_apply (measurable_eq_lem_70 hg) MeasurableSet.of_discrete]
  have h₁ := key f g A
  have h₂ := key g f A
  simp only [ne_comm (a := g _)] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
end IsPolynomialRingsEqPred1002

theorem measurable_abs_sum_ne_lem {σ : Type} {Z : σ → towerBound → ℤ} (h : ∀ α, Loc (Z α)) : Measurable fun ω α => Z α ω :=
  Measurable.of_eval fun α => measurable_eq_lem_70 (h α)

theorem abs_sum_ne_lem {σ : Type} [Fintype σ] (Z Z' : σ → towerBound → ℤ) :
    CoreArithmeticInjNs2.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, CoreArithmeticInjNs2.real {ω | Z α ω ≠ Z' α ω} := by
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_iUnion_fintype_le _)
  exact Set.mem_iUnion.2 (Function.ne_iff.1 hω)

theorem convex_measure_prop_of_measurable_lem_78 {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [Countable α] [Countable β] {f : towerBound → α} {g : towerBound → β} (h : Indep f g) :
    ProbabilityTheory.IndepFun f g CoreArithmeticInjNs2 := by
  have hf := measurable_eq_lem_70 h.1
  have hg := measurable_eq_lem_70 h.2.1
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  refine Measure.ext_of_singleton fun c => ?_
  rw [← measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _), ← Set.singleton_prod_singleton,
    measureReal_prod_prod, map_measureReal_apply (hf.prodMk hg) MeasurableSet.of_discrete,
    map_measureReal_apply hf MeasurableSet.of_discrete, map_measureReal_apply hg MeasurableSet.of_discrete]
  exact h.2.2 c.1 c.2

open Classical in
private theorem convex_measure_eq_lem_7198 {τ : Type} [Fintype τ] {w : τ → ℝ} {E : towerBound → ∀ β, ConvexMeasurePiNs.box (w β)} (hE : MatrixLinearNs1134 E) :
    CoreArithmeticInjNs2.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => expDef_50 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := measurable_eq_lem_70 (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [ConvexMeasurePiNs.card_mem_lem_52]
  by_cases hx : ∀ β, x β ∈ ConvexMeasurePiNs.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : CoreArithmeticInjNs2.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

private theorem convex_measure_eq_lem_610 {σ τ : Type} [Fintype σ] [Fintype τ] {Z : towerBound → σ → ℤ} (h : Loc Z) (w : τ → ℝ) :
    ∃ W : τ → towerBound → ℤ, (∀ β, Loc (W β)) ∧ (CoreArithmeticInjNs2.map (fun ω β => W β ω) = Measure.pi fun β => expDef_50 (w β)) ∧
      ProbabilityTheory.IndepFun (fun ω β => W β ω) Z CoreArithmeticInjNs2 := by
  classical
  have : Nonempty (∀ β, ConvexMeasurePiNs.box (w β)) := ⟨fun β => ⟨0, ConvexMeasurePiNs.exp_abs_iff_lem _⟩⟩
  obtain ⟨E, hE, hi⟩ := MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (∀ β, ConvexMeasurePiNs.box (w β)) h
  refine ⟨fun β ω => E ω β, fun β => hE.1.comp fun x => (x β : ℤ), convex_measure_eq_lem_7198 hE, convex_measure_prop_of_measurable_lem_78 ?_⟩
  exact hi.mono (fun ω ω' e => by simp only [e]) fun _ _ e => e

theorem abs_ne_of_measurable_lem {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {f f' : towerBound → α} (h : Loc f)
    (h' : Loc f') : ∃ g : SchemesCurvesNs400, CoreArithmeticInjNs2.real {ω | convex_measure_eq_lem_1760 g f ω ≠ f' ω} ≤ absMeasurableDef (CoreArithmeticInjNs2.map f) (CoreArithmeticInjNs2.map f') := by
  obtain ⟨I, hI⟩ := h.mvpoly_poly_eq_lem_28 h'
  have d : DependsOn f (I : Set CombinatoricsGraphNs16) := fun _ _ e => congrArg Prod.fst (hI e)
  have d' : DependsOn f' (I : Set CombinatoricsGraphNs16) := fun _ _ e => congrArg Prod.snd (hI e)
  obtain ⟨g, -, hg⟩ := MatrixLinearNs370.combinatorics_graph_ne_lem_72 d d' (ε := absMeasurableDef (CoreArithmeticInjNs2.map f) (CoreArithmeticInjNs2.map f')) fun A => by
    have := abs_le_lem_1066 (CoreArithmeticInjNs2.map f) (CoreArithmeticInjNs2.map f') A
    rw [map_measureReal_apply (measurable_eq_lem_70 h) MeasurableSet.of_discrete,
      map_measureReal_apply (measurable_eq_lem_70 h') MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans this
  exact ⟨g, hg⟩

namespace ConvexMeasureNs2052
variable {R : ConvexMeasureNs2052} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem tendsto_abs_eventually_lem_2 : Tendsto R.J (R.U : Filter ℕ) atTop := R.matrix_eq_zero_lem_168.mono_left R.hU
theorem tendsto_prop_of_abs_lem {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.convexMeasureDef_2 f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
theorem artin_galois_eventually_lem_6 {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (R.U : Filter ℕ) (𝓝 x)) : R.convexMeasureDef_2 f = x := h.limUnder_eq

private theorem tendsto_le_lem_24 {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.matrix_linear_le_lem_4 z)) ∧ 0 ≤ R.matrix_linear_le_lem_4 z ∧ R.matrix_linear_le_lem_4 z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i a b matrix_eq_zero_lem_168
    exact ⟨div_nonneg a matrix_eq_zero_lem_168.le, (div_le_iff₀ matrix_eq_zero_lem_168).2 b⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.matrix_linear_le_lem_4 z)) :=
    tendsto_prop_of_abs_lem (C := c) (hb.mono fun i hi => (abs_of_nonneg hi.1).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb.mono fun _ hi => hi.1), le_of_tendsto ht (hb.mono fun _ hi => hi.2)⟩

theorem ConvexMeasureNs764.tensor_liouville_le_lem_6 {z} (h : R.ConvexMeasureNs764 z) : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i :=
  h.1.mono fun _ hi => (sq_nonneg _).trans hi
theorem ConvexMeasureNs764.tendsto_prop_of_matrix_lem {z} (h : R.ConvexMeasureNs764 z) : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.matrix_linear_le_lem_4 z)) :=
  (tendsto_le_lem_24 h.tensor_liouville_le_lem_6 h.2.choose_spec.2).1
theorem ConvexMeasureNs764.tendsto_eventually_lem_36 {z} (h : R.ConvexMeasureNs764 z) : 0 ≤ R.matrix_linear_le_lem_4 z ∧ R.matrix_linear_le_lem_4 z < 2 :=
  ⟨(tendsto_le_lem_24 h.tensor_liouville_le_lem_6 h.2.choose_spec.2).2.1,
    (tendsto_le_lem_24 h.tensor_liouville_le_lem_6 h.2.choose_spec.2).2.2.trans_lt h.2.choose_spec.1⟩
theorem convex_measure_eq_of_tendsto_lem_8 {z : ℕ → ℝ} {t : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), R.logDef_22 i ≤ z i) (ht : t < 2)
    (h : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) : R.ConvexMeasureNs764 z ∧ R.matrix_linear_le_lem_4 z = t := by
  refine ⟨⟨h0, (t + 2) / 2, by linarith, ?_⟩, artin_galois_eventually_lem_6 h⟩
  filter_upwards [h.eventually (gt_mem_nhds (show t < (t + 2) / 2 by linarith)), tendsto_abs_eventually_lem_2.eventually_gt_atTop 0]
    with i hi matrix_eq_zero_lem_168
  exact ((div_lt_iff₀ matrix_eq_zero_lem_168).1 hi).le

private theorem ConvexMeasureNs88.exp_abs_eventually_lem {u : convexMeasureDef_58} (h : R.ConvexMeasureNs88 u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [hC, tendsto_abs_eventually_lem_2.eventually_ge_atTop 0] with i hi matrix_eq_zero_lem_168
  exact hi.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) matrix_eq_zero_lem_168))

theorem ConvexMeasureNs88.tendsto_log_le_lem_10 {u : ℕ → ℕ} (h : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 u)) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.matrix_linear_le_lem_4 fun i => Real.log (u i))) ∧ 0 ≤ R.matrix_linear_le_lem_4 fun i => Real.log (u i) := by
  obtain ⟨C, val_fld_5594, hC⟩ := h.exp_abs_eventually_lem
  have hb : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) ≤ C * R.J i := by
    filter_upwards [hC, tendsto_abs_eventually_lem_2.eventually_ge_atTop 0] with i hi matrix_eq_zero_lem_168
    rcases (u i).eq_zero_or_pos with h0 | h0
    · simpa [h0] using mul_nonneg val_fld_5594 matrix_eq_zero_lem_168
    · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
      simpa using hi
  have := tendsto_le_lem_24 (Eventually.of_forall fun i => Real.log_natCast_nonneg (u i)) hb
  exact ⟨this.1, this.2.1⟩
theorem ConvexMeasureNs88.add {u v : convexMeasureDef_58} (h : R.ConvexMeasureNs88 u) (h' : R.ConvexMeasureNs88 v) : R.ConvexMeasureNs88 (u + v) := by
  obtain ⟨C, val_fld_5594, hC⟩ := h.exp_abs_eventually_lem
  obtain ⟨D, hD0, hD⟩ := h'.exp_abs_eventually_lem
  refine ⟨C + D + 1, ?_⟩
  filter_upwards [hC, hD, tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i hu core_arithmetic_eq_lem_15176 matrix_eq_zero_lem_168
  have h₁ : Real.exp (C * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₂ : Real.exp (D * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₃ : 2 ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
  have h₄ := abs_add_le (u i : ℝ) (v i)
  rw [Pi.add_apply, Int.cast_add, add_mul, one_mul, Real.exp_add]
  nlinarith [Real.exp_pos ((C + D) * R.J i)]
theorem ConvexMeasureNs88.mul {u v : convexMeasureDef_58} (h : R.ConvexMeasureNs88 u) (h' : R.ConvexMeasureNs88 v) : R.ConvexMeasureNs88 (u * v) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := h'
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with i hu core_arithmetic_eq_lem_15176
  rw [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add]
  gcongr
theorem ConvexMeasureNs88.mvpoly_poly_eq_lem_14 {u : convexMeasureDef_58} (h : R.ConvexMeasureNs88 u) : R.ConvexMeasureNs88 (-u) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun i hi => by simpa using hi⟩
theorem abs_eq_lem_138 (c : ℤ) : R.ConvexMeasureNs88 fun _ => c := by
  refine ⟨1, ?_⟩
  filter_upwards [tendsto_abs_eventually_lem_2.eventually_ge_atTop |(c : ℝ)|] with i hi
  rw [one_mul]
  linarith [Real.add_one_le_exp (R.J i)]

theorem convex_measure_eq_lem_7270 : R.ConvexMeasureNs178 fun _ => 0 := isBigO_zero _ _
theorem ConvexMeasureNs178.add {δ δ' : ℕ → ℝ} (h : R.ConvexMeasureNs178 δ) (h' : R.ConvexMeasureNs178 δ') : R.ConvexMeasureNs178 fun i => δ i + δ' i := IsBigO.add h h'
theorem ConvexMeasureNs178.sum_mem_lem_8 {δ : ℕ → ℝ} (h : R.ConvexMeasureNs178 δ) (c : ℝ) : R.ConvexMeasureNs178 fun i => c * δ i := IsBigO.const_mul_left h c
theorem ConvexMeasureNs178.core_arithmetic_prop_lem_8 {δ : σ → ℕ → ℝ} (h : ∀ α, R.ConvexMeasureNs178 (δ α)) : R.ConvexMeasureNs178 fun i => ∑ α, δ α i :=
  IsBigO.fun_sum fun α _ => h α
theorem ConvexMeasureNs178.mono' {δ δ' : ℕ → ℝ} (h : R.ConvexMeasureNs178 δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.ConvexMeasureNs178 δ := by
  refine (IsBigO.of_norm_eventuallyLE ?_).trans h
  filter_upwards [h0, hle] with i a b
  exact (Real.norm_of_nonneg a).trans_le b
theorem ConvexMeasureNs178.mono {δ δ' : ℕ → ℝ} (h : R.ConvexMeasureNs178 δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i, δ i ≤ δ' i) : R.ConvexMeasureNs178 δ :=
  h.mono' (Eventually.of_forall h0) (Eventually.of_forall hle)
theorem ConvexMeasureNs178.congr' {δ δ' : ℕ → ℝ} (h : R.ConvexMeasureNs178 δ) (e : ∀ᶠ i in (R.U : Filter ℕ), δ i = δ' i) : R.ConvexMeasureNs178 δ' :=
  IsBigO.congr' h e EventuallyEq.rfl

theorem ConvexMeasureNs834.core_arithmetic_eq_lem_114 (Z : convexMeasureDef_416) : R.ConvexMeasureNs834 Z Z := by simpa [ConvexMeasureNs834] using convex_measure_eq_lem_7270
theorem ConvexMeasureNs834.symm {Z Z'} (h : R.ConvexMeasureNs834 Z Z') : R.ConvexMeasureNs834 Z' Z := by simpa only [ConvexMeasureNs834, ne_comm] using h
theorem ConvexMeasureNs834.comp {Z Z' : σ → convexMeasureDef_416} (h : ∀ α, R.ConvexMeasureNs834 (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.ConvexMeasureNs834 (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω :=
  (ConvexMeasureNs178.core_arithmetic_prop_lem_8 h).mono (fun _ => measureReal_nonneg) fun i =>
    le_trans (measureReal_mono fun _ hω hc => hω (congrArg (f i) hc)) (abs_sum_ne_lem (Z · i) (Z' · i))

theorem ConvexMeasureNs752.symm {Z Z' : σ → convexMeasureDef_416} (h : R.ConvexMeasureNs752 Z Z') : R.ConvexMeasureNs752 Z' Z :=
  ConvexMeasureNs178.congr' h (Eventually.of_forall fun _ => convex_measure_eq_zero_lem_282 _ _)
theorem convex_measure_prop_lem_1696 {Z Z' : σ → convexMeasureDef_416} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (h : ∀ α, R.ConvexMeasureNs834 (Z α) (Z' α)) : R.ConvexMeasureNs752 Z Z' :=
  (ConvexMeasureNs178.core_arithmetic_prop_lem_8 h).mono (fun _ => convex_measure_le_lem_3812 _ _) fun i =>
    (abs_ne_lem_38 (MatrixLinearNs370.Loc.coreArithmeticDef_34 (l · i)) (MatrixLinearNs370.Loc.coreArithmeticDef_34 (l' · i))).trans (abs_sum_ne_lem (Z · i) (Z' · i))
theorem convex_measure_eq_lem_142 {Z : σ → convexMeasureDef_416} (l : ∀ α i, Loc (Z α i)) (g : ProjectiveVarieties) : R.ConvexMeasureNs752 (fun α => g • Z α) Z := by
  refine convex_measure_eq_lem_7270.congr' (Eventually.of_forall fun i => ?_)
  have h := Measure.map_map (μ := CoreArithmeticInjNs2) (measurable_abs_sum_ne_lem (l · i)) (measurable_eq_lem_66 (g i)⁻¹)
  rw [convex_measure_mem_lem_222] at h
  rw [h]
  exact (abs_eq_zero_lem_432 _).symm

theorem ConvexMeasureNs52.convex_measure_prop_lem_990 {Z Z' : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.ConvexMeasureNs752 Z Z') : R.ConvexMeasureNs52 Z' z :=
  ⟨l', h.2.1, (ConvexMeasureNs178.add hl.symm h.2.2).mono (fun _ => convex_measure_le_lem_3812 _ _) fun _ => convex_measure_le_lem_2026 _ _ _⟩
theorem ConvexMeasureNs52.convex_measure_eq_lem_3530 {Z Z' : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (h' : R.ConvexMeasureNs52 Z' z) : R.ConvexMeasureNs752 Z Z' :=
  (ConvexMeasureNs178.add h.2.2 h'.2.2).mono (fun _ => convex_measure_le_lem_3812 _ _) fun _ =>
    (convex_measure_le_lem_2026 _ _ _).trans_eq (congrArg _ (convex_measure_eq_zero_lem_282 _ _))
theorem ConvexMeasureNs52.smul {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (g : ProjectiveVarieties) : R.ConvexMeasureNs52 (fun α => g • Z α) z :=
  h.convex_measure_prop_lem_990 (fun α i => (h.1 α i).convex_measure_eq_lem_1760 (g i)) (convex_measure_eq_lem_142 h.1 g).symm

theorem ConvexMeasureNs52.convex_measure_eq_of_measurable_lem_90 {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => F i fun α => Z α i ω) ((Measure.pi fun α => expDef_50 (z α i)).map (F i)) := by
  refine ConvexMeasureNs178.mono h.2.2 (fun _ => convex_measure_le_lem_3812 _ _) fun i => ?_
  have := discr_measurable_le_lem (CoreArithmeticInjNs2.map fun ω α => Z α i ω) (Measure.pi fun α => expDef_50 (z α i)) (F i)
  rwa [Measure.map_map Measurable.of_discrete (measurable_abs_sum_ne_lem (h.1 · i))] at this

theorem ConvexMeasureNs52.comp {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (e : τ ↪ σ) : R.ConvexMeasureNs52 (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), by
    simpa only [ConvexMeasurePiNs.convex_measure_eq_lem_1242, Function.comp_apply] using h.convex_measure_eq_of_measurable_lem_90 fun _ x β => x (e β)⟩
theorem ConvexMeasureNs52.core_arithmetic_prop_lem_3572 {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (α : σ) : R.ConvexMeasureNs40 (Z α) (z α) :=
  h.comp ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩

theorem ConvexMeasureNs40.convex_measure_eq_lem_3676 {Z z} (h : R.ConvexMeasureNs40 Z z) : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map (Z i)) (expDef_50 (z i)) := by
  simpa only [ConvexMeasurePiNs.convex_measure_eq_lem_1592] using ConvexMeasureNs52.convex_measure_eq_of_measurable_lem_90 h fun _ x => x ()

theorem convex_measure_prop_lem_1602 {Z : convexMeasureDef_416} {z} (l : ∀ i, Loc (Z i)) (hz : R.ConvexMeasureNs764 z)
    (h : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map (Z i)) (expDef_50 (z i))) : R.ConvexMeasureNs40 Z z := by
  refine ⟨fun _ => l, fun _ => hz, h.mono (fun _ => convex_measure_le_lem_3812 _ _) fun i => ?_⟩
  have := discr_measurable_le_lem (CoreArithmeticInjNs2.map (Z i)) (expDef_50 (z i)) fun x (_ : Unit) => x
  rwa [Measure.map_map Measurable.of_discrete (measurable_eq_lem_70 (l i)), ConvexMeasurePiNs.convex_measure_eq_lem_7506] at this

theorem ConvexMeasureNs40.IsPolynomialRingsLePred {Z z} (h : R.ConvexMeasureNs40 Z z) : R.Below Z fun i => Real.exp (z i) := by
  refine h.convex_measure_eq_lem_3676.mono (fun _ => measureReal_nonneg) fun i => ?_
  have := abs_le_lem_1066 (CoreArithmeticInjNs2.map (Z i)) (expDef_50 (z i)) {x | Real.exp (z i) < |(x : ℝ)|}
  rw [map_measureReal_apply (measurable_eq_lem_70 (h.1 () i)) MeasurableSet.of_discrete, measureReal_def (expDef_50 _),
    ConvexMeasurePiNs.exp_abs_eq_zero_lem_6, ENNReal.toReal_zero, sub_zero] at this
  exact (le_abs_self _).trans this

theorem ConvexMeasureNs52.convex_measure_prop_lem_722 {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (α : σ) (e : τ → σ) (he : ∀ β, e β ≠ α) :
    R.ConvexMeasureNs492 (Z α) (Z ∘ e) := by
  have h₀ := h.convex_measure_eq_of_measurable_lem_90 fun _ x => (x α, fun β => x (e β))
  have h₁ := h.convex_measure_eq_of_measurable_lem_90 fun _ x => x α
  have h₂ := h.convex_measure_eq_of_measurable_lem_90 fun _ x β => x (e β)
  refine (h₀.add (h₁.add h₂)).mono (fun _ => convex_measure_le_lem_3812 _ _) fun i => (convex_measure_le_lem_2026 _ _ _).trans (add_le_add le_rfl ?_)
  rw [ConvexMeasurePiNs.convex_measure_eq_lem_6690 _ α e he, convex_measure_eq_zero_lem_282]
  exact convex_measure_le_lem_218 _ _ _ _
theorem ConvexMeasureNs492.comp {Z : convexMeasureDef_416} {V : σ → convexMeasureDef_416} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i)) (h : R.ConvexMeasureNs492 Z V)
    (f : τ → ℕ → (σ → ℤ) → ℤ) : R.ConvexMeasureNs492 Z fun β i ω => f β i fun α => V α i ω := by
  refine ConvexMeasureNs178.mono h (fun _ => convex_measure_le_lem_3812 _ _) fun i => ?_
  have := discr_measurable_le_lem (CoreArithmeticInjNs2.map fun ω => (Z i ω, fun α => V α i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map fun ω α => V α i ω))
    (Prod.map id fun x β => f β i x)
  rwa [Measure.map_map Measurable.of_discrete ((measurable_eq_lem_70 (l i)).prodMk (measurable_abs_sum_ne_lem (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_abs_sum_ne_lem (l' · i))] at this
theorem convex_measure_prop_lem_768 {Z : convexMeasureDef_416} {V : σ → convexMeasureDef_416} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : ∀ i, ProbabilityTheory.IndepFun (Z i) (fun ω α => V α i ω) CoreArithmeticInjNs2) : R.ConvexMeasureNs492 Z V := by
  refine convex_measure_eq_lem_7270.congr' (Eventually.of_forall fun i => ?_)
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (measurable_eq_lem_70 (l i)).aemeasurable
    (measurable_abs_sum_ne_lem (l' · i)).aemeasurable).1 (h i), abs_eq_zero_lem_432]
theorem ConvexMeasureNs52.option {V : σ → convexMeasureDef_416} {v} (h : R.ConvexMeasureNs52 V v) {Z z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs40 Z z) (hi : R.ConvexMeasureNs492 Z V) :
    R.ConvexMeasureNs52 (fun o : Option σ => o.elim Z V) fun o => o.elim z v := by
  refine ⟨?_, ?_, (ConvexMeasureNs178.add hi (IsConvexMeasureExistsPred82.convex_measure_eq_lem_3676.add h.2.2)).mono (fun _ => convex_measure_le_lem_3812 _ _) fun i => ?_⟩
  · rintro (_ | α)
    exacts [IsConvexMeasureExistsPred82.1 (), h.1 α]
  · rintro (_ | α)
    exacts [IsConvexMeasureExistsPred82.2.1 (), h.2.1 α]
  have h₁ := discr_measurable_le_lem (CoreArithmeticInjNs2.map fun ω => (Z i ω, fun α => V α i ω))
    ((expDef_50 (z i)).prod (Measure.pi fun α => expDef_50 (v α i))) fun c (o : Option σ) => o.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete ((measurable_eq_lem_70 (IsConvexMeasureExistsPred82.1 () i)).prodMk (measurable_abs_sum_ne_lem (h.1 · i))),
    ConvexMeasurePiNs.convex_measure_eq_lem_712] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((convex_measure_le_lem_2026 _ _ _).trans (add_le_add le_rfl (convex_measure_le_lem_218 _ _ _ _))))
  congr 2
  · funext ω o
    cases o <;> rfl
  · funext o
    cases o <;> rfl

theorem convex_measure_prop_lem_606 {Z Z' : σ → convexMeasureDef_416} (h : ∀ α i, Loc (Z α i)) (h' : ∀ α i, Loc (Z' α i))
    (hl : R.ConvexMeasureNs752 Z Z') : ∃ g : ProjectiveVarieties, ∀ α, R.ConvexMeasureNs834 (g • Z α) (Z' α) := by
  choose g hg using fun i => abs_ne_of_measurable_lem (MatrixLinearNs370.Loc.coreArithmeticDef_34 (h · i)) (MatrixLinearNs370.Loc.coreArithmeticDef_34 (h' · i))
  refine ⟨g, fun α => ConvexMeasureNs178.mono hl (fun _ => measureReal_nonneg) fun i => le_trans ?_ (hg i)⟩
  exact measureReal_mono fun ω hω hc => hω (congrFun hc α)

private theorem convex_measure_eq_lem_6642 {Z : σ → convexMeasureDef_416} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.ConvexMeasureNs764 (w β)) :
    ∃ W : τ → convexMeasureDef_416, R.ConvexMeasureNs52 W w ∧ (∀ i, CoreArithmeticInjNs2.map (fun ω β => W β i ω) = Measure.pi fun β => expDef_50 (w β i)) ∧
      ∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) CoreArithmeticInjNs2 := by
  choose W hl h_step_hyp_28838 hi using fun i => convex_measure_eq_lem_610 (MatrixLinearNs370.Loc.coreArithmeticDef_34 (h · i)) (w · i)
  refine ⟨fun β i => W i β, ⟨fun β i => hl i β, hw, ?_⟩, h_step_hyp_28838, hi⟩
  simpa only [h_step_hyp_28838, abs_eq_zero_lem_432] using convex_measure_eq_lem_7270

theorem core_arithmetic_eq_lem_5888 {Z : σ → convexMeasureDef_416} (h : ∀ α i, Loc (Z α i)) {w : ℕ → ℝ} (hw : R.ConvexMeasureNs764 w) :
    ∃ W : convexMeasureDef_416, R.ConvexMeasureNs40 W w ∧ ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω α => Z α i ω) CoreArithmeticInjNs2 := by
  obtain ⟨W, hW, -, hi⟩ := convex_measure_eq_lem_6642 h (w := fun _ : Unit => w) fun _ => hw
  exact ⟨W (), hW.core_arithmetic_prop_lem_3572 (), fun i => (hi i).comp (measurable_pi_apply ()) measurable_id⟩
theorem convex_measure_eq_lem_696 {Z : σ → convexMeasureDef_416} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.ConvexMeasureNs764 (w β)) :
    ∃ W : τ → convexMeasureDef_416, R.ConvexMeasureNs52 W w ∧
      (∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) CoreArithmeticInjNs2) ∧
      ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ) (y : ρ → ℕ → ℝ),
        R.ConvexMeasureNs52 (fun γ i ω => f γ i fun α => Z α i ω) y →
        R.ConvexMeasureNs52 (Sum.elim (fun γ i ω => f γ i fun α => Z α i ω) W) (Sum.elim y w) := by
  obtain ⟨W, hW, h_step_hyp_28838, hi⟩ := convex_measure_eq_lem_6642 h hw
  refine ⟨W, hW, hi, fun {ρ} _ f y hY => ⟨?_, ?_, hY.2.2.mono (fun _ => convex_measure_le_lem_3812 _ _) fun i => ?_⟩⟩
  · rintro (γ | β)
    exacts [hY.1 γ, hW.1 β]
  · rintro (γ | β)
    exacts [hY.2.1 γ, hw β]
  have sumDef_106 := measurable_abs_sum_ne_lem (hY.1 · i)
  have coreArithmeticDef_1512 := measurable_abs_sum_ne_lem (hW.1 · i)
  have hind : ProbabilityTheory.IndepFun (fun ω γ => f γ i fun α => Z α i ω) (fun ω β => W β i ω) CoreArithmeticInjNs2 :=
    (hi i).symm.comp (φ := fun x γ => f γ i x) Measurable.of_discrete measurable_id
  have h₁ := discr_measurable_le_lem (CoreArithmeticInjNs2.map fun ω => (fun γ => f γ i fun α => Z α i ω, fun β => W β i ω))
    ((Measure.pi fun γ => expDef_50 (y γ i)).prod (Measure.pi fun β => expDef_50 (w β i))) fun c => Sum.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete (sumDef_106.prodMk coreArithmeticDef_1512), ConvexMeasurePiNs.convex_measure_eq_lem_4532,
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map sumDef_106.aemeasurable coreArithmeticDef_1512.aemeasurable).1 hind, h_step_hyp_28838] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((convex_measure_le_lem_218 _ _ _ _).trans_eq (by rw [abs_eq_zero_lem_432, add_zero])))
  congr 2
  · funext ω s
    cases s <;> rfl
  · funext s
    cases s <;> rfl

private def convexMeasureDef_342 (I : Finset CombinatoricsGraphNs16) : Subgroup SchemesCurvesNs400 where
  carrier := {k | ∀ ω, ∀ m ∈ I, k.1 ω m = ω m}
  one_mem' _ _ _ := rfl
  mul_mem' {_ k'} hk hk' ω m hm := (hk (k'.1 ω) m hm).trans (hk' ω m hm)
  inv_mem' {k} hk ω m hm := (hk (k.1.symm ω) m hm).symm.trans (congrFun (k.1.apply_symm_apply ω) m)

theorem ConvexMeasureNs1580.convex_measure_eq_lem_4 {ι : Type} {H : ι → Set ProjectiveVarieties} (h : ConvexMeasureNs1580 H) (a : ι) :
    ∃ K : Subgroup ProjectiveVarieties, (K : Set ProjectiveVarieties) = H a := by
  obtain ⟨g, I, -, hH⟩ := h
  refine ⟨(Subgroup.pi Set.univ fun i => convexMeasureDef_342 (I a i)).comap (MulAut.conj g⁻¹).toMonoidHom, ?_⟩
  rw [hH]
  ext k
  simp only [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ, forall_const, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]
  rfl
end ConvexMeasureNs2052

end PlacedTensorLiouville.Heights
