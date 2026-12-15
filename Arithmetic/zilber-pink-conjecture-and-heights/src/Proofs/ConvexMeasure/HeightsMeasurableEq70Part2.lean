module

public import Proofs.ConvexMeasure.HeightsSchemesCurvesNs400Part2
import Proofs.ConvexMeasure.ConvexMeasurePiNsPiConvexMeasureEqPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

namespace PlacedTensorLiouville.Heights

theorem measurable_eq_lem_70 {α : Type} [MeasurableSpace α] {f : towerBound → α} (h : Loc f) : Measurable f := by
  obtain ⟨I, hI⟩ := h
  simpa only [Function.comp_def, PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_7540 hI] using
    (measurable_of_countable fun x => f (extend_2 I x)).comp
        (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.measurable_card_eq_lem I)
private theorem measurable_eq_lem_36 (n : CombinatoricsGraphNs16) : Loc fun ω : towerBound => ω n :=
  ⟨{n}, fun _ _ h => h n (by simp)⟩
theorem measurable_eq_lem_66 (g : SchemesCurvesNs400) : Measurable (g.1 : towerBound → towerBound) :=
  measurable_pi_iff.2 fun m => measurable_eq_lem_70 ((measurable_eq_lem_36 m).convex_measure_eq_lem_1760 g⁻¹)
theorem convex_measure_mem_lem_222 (g : SchemesCurvesNs400) : CoreArithmeticInjNs2.map g.1 = CoreArithmeticInjNs2 := by
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (fun C hC => ?_) (by simp [Measure.map_apply (measurable_eq_lem_66 g)])
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hC
  have := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_3330 g⁻¹ (A := fun ω : towerBound => ω ∈ cylinder s S)
    ⟨s, fun x y h => by simp only [mem_cylinder]; congr 1; exact funext fun i => h i i.2⟩
  rw [Measure.map_apply (measurable_eq_lem_66 g) (hS.cylinder s)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this
instance (z : ℝ) : IsProbabilityMeasure (expDef_50 z) := ConvexMeasurePiNs.card_mem_lem_10 z

section IsPolynomialRingsEqPred1002
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β]
theorem convex_measure_le_lem_3812 (p q : Measure α) : 0 ≤ absMeasurableDef p q :=
  Real.iSup_nonneg fun _ => abs_nonneg _
theorem convex_measure_eq_zero_lem_282 (p q : Measure α) : absMeasurableDef p q = absMeasurableDef q p :=
  congrArg iSup (funext fun _ => abs_sub_comm _ _)
@[simp] theorem abs_eq_zero_lem_432 (p : Measure α) : absMeasurableDef p p = 0 := by
  simp [absMeasurableDef]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure
    r]
theorem abs_le_lem_1066 (A : Set α) : |p.real A - q.real A| ≤ absMeasurableDef p q :=
  le_ciSup (f := fun B => |p.real B - q.real B|) ⟨1, by
    rintro _ ⟨B, rfl⟩
    exact abs_sub_le_iff.2 ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
      (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩⟩ A
theorem convex_measure_le_lem_2026 : absMeasurableDef p r ≤ absMeasurableDef p q + absMeasurableDef q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (abs_le_lem_1066 p q A)
      (abs_le_lem_1066 q r A))
theorem discr_measurable_le_lem (f : α → β) : absMeasurableDef (p.map f) (q.map f) ≤ absMeasurableDef p q :=
  ciSup_le fun B => by
    rw [map_measureReal_apply .of_discrete .of_discrete,
        map_measureReal_apply .of_discrete .of_discrete]
    exact abs_le_lem_1066 p q _
private theorem convex_measure_le_lem_426 (A : Set α) : p A ≤ q A + ENNReal.ofReal (absMeasurableDef p q) := by
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := q), ← ENNReal.ofReal_add measureReal_nonneg
      (convex_measure_le_lem_3812 p q)]
  exact ENNReal.ofReal_le_ofReal (by linarith [(le_abs_self _).trans (abs_le_lem_1066 p q A)])
private theorem convex_measure_le_of_measurable_lem_36 (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A : Set (α × β)} (hA : MeasurableSet A) : (p.prod p').real A ≤ (q.prod q').real A +
        (absMeasurableDef p q + absMeasurableDef p' q') := by
  have n := convex_measure_le_lem_3812 p q
  have n' := convex_measure_le_lem_3812 p' q'
  have s1 : p.prod p' A ≤ q.prod p' A + ENNReal.ofReal (absMeasurableDef p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => convex_measure_le_lem_426 p q _).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have s2 : q.prod p' A ≤ q.prod q' A + ENNReal.ofReal (absMeasurableDef p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => convex_measure_le_lem_426 p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ofReal_measureReal,
    add_comm (ENNReal.ofReal (absMeasurableDef p q)), ← add_assoc]
  exact s1.trans (by gcongr)
theorem convex_measure_le_lem_218 [Countable β] (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure
    q'] :
    absMeasurableDef (p.prod p') (q.prod q') ≤ absMeasurableDef p q + absMeasurableDef p' q' := by
  refine ciSup_le fun A => ?_
  have hA : MeasurableSet A := by
    rw [show A = ⋃ b : β, {a | (a, b) ∈ A} ×ˢ {b} by ext ⟨a, b⟩; simp]
    exact .iUnion fun b => MeasurableSet.of_discrete.prod .of_discrete
  have h1 := convex_measure_le_of_measurable_lem_36 p q p' q' hA
  have h2 := convex_measure_le_of_measurable_lem_36 q p q' p' hA
  rw [convex_measure_eq_zero_lem_282 q, convex_measure_eq_zero_lem_282 q'] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem sum_le_lem_1118 [Countable α] {σ : Type} [Fintype σ] (μ ν : σ → Measure α) [∀ a,
    IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] : absMeasurableDef (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, absMeasurableDef (μ a) (ν a) := by
  classical
  revert μ ν
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (μ ν : σ → Measure α)
    [∀ a, IsProbabilityMeasure (μ a)] [∀ a, IsProbabilityMeasure (ν a)],
    absMeasurableDef (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, absMeasurableDef (μ a) (ν a)) ?_ ?_ ?_ σ
  · intro σ' τ' _ e ih μ ν _ _
    letI := Fintype.ofEquiv τ' e.symm
    rw [← (measurePreserving_piCongrLeft (μ := μ) e).map_eq,
      ← (measurePreserving_piCongrLeft (μ := ν) e).map_eq,
      ← e.sum_comp fun a => absMeasurableDef (μ a) (ν a)]
    exact (discr_measurable_le_lem _ _ _).trans (ih (fun a => μ (e a)) fun a => ν (e a))
  · intro μ ν _ _
    simp [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  · intro σ' _ ih μ ν _ _
    have e : ∀ κ : Option σ' → Measure α, κ = fun o => o.elim (κ none) fun a => κ (some a) :=
      fun κ => funext fun o => by cases o <;> rfl
    conv_lhs => rw [e μ, e ν, ← ConvexMeasurePiNs.convex_measure_eq_lem_712, ← ConvexMeasurePiNs.convex_measure_eq_lem_712]
    rw [Fintype.sum_option]
    exact (discr_measurable_le_lem _ _ _).trans ((convex_measure_le_lem_218 _ _ _ _).trans (add_le_add_right (ih _ _) _))
theorem abs_ne_lem_38 {f g : towerBound → α} (hf : Loc f) (hg : Loc g) :
    absMeasurableDef (CoreArithmeticInjNs2.map f) (CoreArithmeticInjNs2.map g) ≤ CoreArithmeticInjNs2.real {ω | f ω ≠ g ω} := by
  refine ciSup_le fun A => abs_sub_le_iff.2 ⟨?_, ?_⟩ <;>
    rw [map_measureReal_apply (measurable_eq_lem_70 hf) .of_discrete,
      map_measureReal_apply (measurable_eq_lem_70 hg) .of_discrete, sub_le_iff_le_add'] <;>
    exact (measureReal_mono fun ω h => by by_cases e : f ω = g ω <;> simp_all).trans
      (measureReal_union_le _ _)
end IsPolynomialRingsEqPred1002

theorem measurable_abs_sum_ne_lem {σ : Type} {Z : σ → towerBound → ℤ} (h : ∀ α, Loc
    (Z α)) : Measurable fun ω α => Z α ω :=
  measurable_pi_iff.2 fun α => measurable_eq_lem_70 (h α)
theorem abs_sum_ne_lem {σ : Type} [Fintype σ] (Z Z' : σ → towerBound → ℤ) :
    CoreArithmeticInjNs2.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, CoreArithmeticInjNs2.real {ω | Z α ω ≠ Z' α ω} :=
  (measureReal_mono fun ω hω => by simpa [funext_iff] using hω).trans
      (measureReal_iUnion_fintype_le _)
theorem convex_measure_prop_of_measurable_lem_78 {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [Countable α] [Countable β] {f : towerBound → α} {g : towerBound → β}
        (h : Indep f g) :
    ProbabilityTheory.IndepFun f g CoreArithmeticInjNs2 := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6808 h (· ∈ s) (· ∈ t)
  rwa [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
open Classical in
private theorem convex_measure_eq_lem_7198 {τ : Type} [Fintype τ] {w : τ → ℝ} {E : towerBound → ∀ β, ConvexMeasurePiNs.box
    (w β)} (hE : MatrixLinearNs1134 E) :
    CoreArithmeticInjNs2.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => expDef_50 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) :=
    measurable_pi_iff.2 fun β => measurable_eq_lem_70 (hE.1.comp fun e => (e β : ℤ))
  refine Measure.ext_iff_singleton.2 fun x => ?_
  rw [Measure.map_apply hm (measurableSet_singleton x), ← Set.univ_pi_singleton, Measure.pi_pi]
  by_cases hx : ∀ β, x β ∈ ConvexMeasurePiNs.box (w β)
  · have e := hE.2 fun β => ⟨x β, hx β⟩
    have : (fun ω β => (E ω β : ℤ)) ⁻¹' Set.univ.pi (fun β => {x β}) = {ω | E ω = fun β => ⟨x β,
        hx β⟩} := by
      ext ω; simp [funext_iff, Subtype.ext_iff]
    rw [this, ← ofReal_measureReal]
    simp only [PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem] at e
    rw [e]
    simp [ConvexMeasurePiNs.card_mem_lem_52, hx, Fintype.card_pi]
    rw [← Finset.prod_inv_distrib, ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨0,
        ConvexMeasurePiNs.exp_abs_iff_lem _⟩)),
      ENNReal.ofReal_natCast]
  · push_neg at hx
    obtain ⟨β, hβ⟩ := hx
    rw [Finset.prod_eq_zero (Finset.mem_univ β) (by rw [ConvexMeasurePiNs.card_mem_lem_52, if_neg hβ])]
    exact measure_mono_null (fun ω h => hβ (Set.mem_singleton_iff.1 (h β trivial) ▸
        (E ω β).2)) measure_empty
private theorem convex_measure_eq_lem_610 {σ τ : Type} [Fintype σ] [Fintype τ] {Z : towerBound → σ → ℤ} (h : Loc Z)
    (w : τ → ℝ) :
    ∃ W : τ → towerBound → ℤ, (∀ β, Loc (W β)) ∧ (CoreArithmeticInjNs2.map (fun ω β => W β ω) = Measure.pi fun β => expDef_50
        (w β)) ∧
      ProbabilityTheory.IndepFun (fun ω β => W β ω) Z CoreArithmeticInjNs2 := by
  classical
  haveI : Nonempty (∀ β, ConvexMeasurePiNs.box (w β)) := ⟨fun β => ⟨0, ConvexMeasurePiNs.exp_abs_iff_lem _⟩⟩
  obtain ⟨E, hE, hi⟩ := PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (∀ β, ConvexMeasurePiNs.box (w β)) h
  exact ⟨fun β ω => E ω β, fun β => hE.1.comp fun e => (e β : ℤ), convex_measure_eq_lem_7198 hE,
    convex_measure_prop_of_measurable_lem_78 (hi.mono (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_exists_lem_434 E fun e β => (e β : ℤ))
      (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z))⟩
theorem abs_ne_of_measurable_lem {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {f f' : towerBound → α}
    (h : Loc f)
    (h' : Loc f') : ∃ g : SchemesCurvesNs400, CoreArithmeticInjNs2.real {ω | convex_measure_eq_lem_1760 g f ω ≠ f' ω} ≤ absMeasurableDef (CoreArithmeticInjNs2.map f) (CoreArithmeticInjNs2.map f') := by
  obtain ⟨I, hI, hI'⟩ := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_prop_lem_604 h h'
  obtain ⟨g, -, hg⟩ := PlacedTensorLiouville.MatrixLinearNs370.combinatorics_graph_ne_lem_72 hI hI' fun A => by
    have := abs_le_lem_1066 (CoreArithmeticInjNs2.map f) (CoreArithmeticInjNs2.map f') A
    rw [map_measureReal_apply (measurable_eq_lem_70 h) .of_discrete,
      map_measureReal_apply (measurable_eq_lem_70 h') .of_discrete] at this
    exact (le_abs_self _).trans this
  exact ⟨g, hg⟩
namespace ConvexMeasureNs2052
variable {R : ConvexMeasureNs2052} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem tendsto_abs_eventually_lem_2 : Tendsto R.J (R.U : Filter ℕ) atTop :=
  R.matrix_eq_zero_lem_168.mono_left R.hU
theorem tendsto_prop_of_abs_lem {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.convexMeasureDef_2 f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (Filter.le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
theorem artin_galois_eventually_lem_6 {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (R.U : Filter ℕ) (𝓝 x)) : R.convexMeasureDef_2 f = x :=
  h.limUnder_eq
private theorem tendsto_le_lem_24 {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.matrix_linear_le_lem_4 z)) ∧ 0 ≤ R.matrix_linear_le_lem_4 z ∧ R.matrix_linear_le_lem_4 z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, R.tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i a b matrix_eq_zero_lem_168
    exact ⟨div_nonneg a matrix_eq_zero_lem_168.le, (div_le_iff₀ matrix_eq_zero_lem_168).2 b⟩
  have hT := R.tendsto_prop_of_abs_lem (C := c) (hb.mono fun i hi => abs_le.2 ⟨by linarith [hi.1, hi.2], hi.2⟩)
  exact ⟨hT, ge_of_tendsto hT (hb.mono fun i => And.left), le_of_tendsto hT
      (hb.mono fun i => And.right)⟩
theorem ConvexMeasureNs764.tensor_liouville_le_lem_6 {z} (h : R.ConvexMeasureNs764 z) : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i :=
  h.1.mono fun i hi => (sq_nonneg _).trans hi
theorem ConvexMeasureNs764.tendsto_prop_of_matrix_lem {z} (h : R.ConvexMeasureNs764 z) : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝
    (R.matrix_linear_le_lem_4 z)) :=
  (R.tendsto_le_lem_24 h.tensor_liouville_le_lem_6 h.2.choose_spec.2).1
theorem ConvexMeasureNs764.tendsto_eventually_lem_36 {z} (h : R.ConvexMeasureNs764 z) : 0 ≤ R.matrix_linear_le_lem_4 z ∧ R.matrix_linear_le_lem_4 z < 2 :=
  have := R.tendsto_le_lem_24 h.tensor_liouville_le_lem_6 h.2.choose_spec.2
  ⟨this.2.1, this.2.2.trans_lt h.2.choose_spec.1⟩
theorem convex_measure_eq_of_tendsto_lem_8 {z : ℕ → ℝ} {t : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), R.logDef_22 i ≤ z i)
    (ht : t < 2)
    (h : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) : R.ConvexMeasureNs764 z ∧ R.matrix_linear_le_lem_4 z = t := by
  refine ⟨⟨h0, (t + 2) / 2, by linarith, ?_⟩, R.artin_galois_eventually_lem_6 h⟩
  filter_upwards [h.eventually (gt_mem_nhds (show t < (t + 2) / 2 by linarith)),
    R.tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i a matrix_eq_zero_lem_168
  exact ((div_lt_iff₀ matrix_eq_zero_lem_168).1 a).le
private theorem ConvexMeasureNs88.exp_abs_eventually_lem {u : convexMeasureDef_58} (h : R.ConvexMeasureNs88 u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [hC, R.tendsto_abs_eventually_lem_2.eventually_ge_atTop 0] with i a matrix_eq_zero_lem_168
  exact a.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) matrix_eq_zero_lem_168))
theorem ConvexMeasureNs88.tendsto_log_le_lem_10 {u : ℕ → ℕ} (h : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 u)) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.matrix_linear_le_lem_4 fun i => Real.log (u i))) ∧ 0 ≤ R.matrix_linear_le_lem_4 fun i => Real.log (u i) := by
  obtain ⟨C, hC, hb⟩ := ConvexMeasureNs88.exp_abs_eventually_lem h
  have := R.tendsto_le_lem_24 (z := fun i => Real.log (u i)) (c := C)
    (.of_forall fun i => Real.log_natCast_nonneg _) ?_
  · exact ⟨this.1, this.2.1⟩
  filter_upwards [hb, R.tendsto_abs_eventually_lem_2.eventually_ge_atTop 0] with i hi matrix_eq_zero_lem_168
  rcases Nat.eq_zero_or_pos (u i) with h0 | h0
  · simp [h0, mul_nonneg hC matrix_eq_zero_lem_168]
  · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
    simpa [IsAbelianHeightsLePred24] using hi
theorem ConvexMeasureNs88.add {u v : convexMeasureDef_58} (h : R.ConvexMeasureNs88 u) (h' : R.ConvexMeasureNs88 v) : R.ConvexMeasureNs88 (u + v) := by
  obtain ⟨C, hC, hu⟩ := ConvexMeasureNs88.exp_abs_eventually_lem h
  obtain ⟨C', hC', core_arithmetic_eq_lem_15176⟩ := ConvexMeasureNs88.exp_abs_eventually_lem h'
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hu, core_arithmetic_eq_lem_15176, R.tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i a b matrix_eq_zero_lem_168
  rw [add_mul _ 1, one_mul, Real.exp_add]
  simp only [Pi.add_apply, Int.cast_add]
  linarith [abs_add_le (u i : ℝ) (v i), Real.exp_le_exp.2 (show C * R.J i ≤
      (C + C') * R.J i by nlinarith),
    Real.exp_le_exp.2 (show C' * R.J i ≤ (C + C') * R.J i by nlinarith),
    mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp (R.J i) by linarith [Real.add_one_le_exp (R.J i)])
      (Real.exp_pos ((C + C') * R.J i)).le]
theorem ConvexMeasureNs88.mul {u v : convexMeasureDef_58} (h : R.ConvexMeasureNs88 u) (h' : R.ConvexMeasureNs88 v) : R.ConvexMeasureNs88 (u * v) := by
  obtain ⟨C, hu⟩ := h
  obtain ⟨C', core_arithmetic_eq_lem_15176⟩ := h'
  refine ⟨C + C', ?_⟩
  filter_upwards [hu, core_arithmetic_eq_lem_15176] with i a b
  simp only [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add]
  exact mul_le_mul a b (abs_nonneg _) (Real.exp_pos _).le
theorem ConvexMeasureNs88.mvpoly_poly_eq_lem_14 {u : convexMeasureDef_58} (h : R.ConvexMeasureNs88 u) : R.ConvexMeasureNs88 (-u) := by
  simpa [ConvexMeasureNs2052.ConvexMeasureNs88] using h
theorem abs_eq_lem_138 (c : ℤ) : R.ConvexMeasureNs88 fun _ => c := by
  refine ⟨|(c : ℝ)|, ?_⟩
  filter_upwards [R.tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i matrix_eq_zero_lem_168
  nlinarith [Real.add_one_le_exp (|(c : ℝ)| * R.J i), abs_nonneg (c : ℝ)]

theorem convex_measure_eq_lem_7270 : R.ConvexMeasureNs178 fun _ => 0 :=
  isBigO_zero _ _
theorem ConvexMeasureNs178.add {δ δ' : ℕ → ℝ} (h : R.ConvexMeasureNs178 δ) (h' : R.ConvexMeasureNs178 δ') : R.ConvexMeasureNs178 fun i => δ i + δ' i :=
  IsBigO.add h h'
theorem ConvexMeasureNs178.sum_mem_lem_8 {δ : ℕ → ℝ} (h : R.ConvexMeasureNs178 δ) (c : ℝ) : R.ConvexMeasureNs178 fun i => c * δ i :=
  h.const_mul_left c
theorem ConvexMeasureNs178.core_arithmetic_prop_lem_8 {δ : σ → ℕ → ℝ} (h : ∀ α, R.ConvexMeasureNs178 (δ α)) : R.ConvexMeasureNs178 fun i => ∑ α, δ α i :=
  (IsBigO.sum fun α _ => h α).congr_left fun i => Finset.sum_apply i _ _
theorem ConvexMeasureNs178.mono' {δ δ' : ℕ → ℝ} (h : R.ConvexMeasureNs178 δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.ConvexMeasureNs178 δ :=
  (IsBigO.of_bound 1 (by
    filter_upwards [h0, hle] with i a b
    rw [Real.norm_of_nonneg a, Real.norm_of_nonneg (a.trans b)]
    linarith)).trans h
theorem ConvexMeasureNs178.mono {δ δ' : ℕ → ℝ} (h : R.ConvexMeasureNs178 δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i,
    δ i ≤ δ' i) : R.ConvexMeasureNs178 δ :=
  h.mono' (.of_forall h0) (.of_forall hle)
theorem ConvexMeasureNs178.congr' {δ δ' : ℕ → ℝ} (h : R.ConvexMeasureNs178 δ) (e : ∀ᶠ i in (R.U : Filter ℕ),
    δ i = δ' i) : R.ConvexMeasureNs178 δ' :=
  IsBigO.congr' h e .rfl

theorem ConvexMeasureNs834.core_arithmetic_eq_lem_114 (Z : convexMeasureDef_416) : R.ConvexMeasureNs834 Z Z := by
  unfold ConvexMeasureNs2052.ConvexMeasureNs834
  simpa using R.convex_measure_eq_lem_7270
theorem ConvexMeasureNs834.symm {Z Z'} (h : R.ConvexMeasureNs834 Z Z') : R.ConvexMeasureNs834 Z' Z :=
  ConvexMeasureNs178.congr' h (.of_forall fun i => congrArg CoreArithmeticInjNs2.real (Set.ext fun _ => ne_comm))
theorem ConvexMeasureNs834.comp {Z Z' : σ → convexMeasureDef_416} (h : ∀ α, R.ConvexMeasureNs834 (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.ConvexMeasureNs834 (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω :=
  (ConvexMeasureNs178.core_arithmetic_prop_lem_8 (δ := fun α i => CoreArithmeticInjNs2.real {ω | Z α i ω ≠ Z' α i ω}) h).mono (fun i => measureReal_nonneg)
    fun i =>
    (abs_sum_ne_lem (fun α => Z α i) fun α => Z' α i).trans' (measureReal_mono fun ω hω e => hω
        (congrArg (f i) e))

theorem ConvexMeasureNs752.symm {Z Z' : σ → convexMeasureDef_416} (h : R.ConvexMeasureNs752 Z Z') : R.ConvexMeasureNs752 Z' Z :=
  ConvexMeasureNs178.congr' h (.of_forall fun i => convex_measure_eq_zero_lem_282 _ _)
theorem convex_measure_prop_lem_1696 {Z Z' : σ → convexMeasureDef_416} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (h : ∀ α, R.ConvexMeasureNs834 (Z α) (Z' α)) : R.ConvexMeasureNs752 Z Z' :=
  (ConvexMeasureNs178.core_arithmetic_prop_lem_8 h).mono (fun i => convex_measure_le_lem_3812 _ _) fun i =>
    (abs_ne_lem_38 (PlacedTensorLiouville.MatrixLinearNs370.Loc.coreArithmeticDef_34 (l · i)) (PlacedTensorLiouville.MatrixLinearNs370.Loc.coreArithmeticDef_34 (l' · i))).trans
        (abs_sum_ne_lem _ _)
theorem convex_measure_eq_lem_142 {Z : σ → convexMeasureDef_416} (l : ∀ α i, Loc (Z α i)) (g : ProjectiveVarieties) : R.ConvexMeasureNs752
    (fun α => g • Z α) Z := by
  refine convex_measure_eq_lem_7270.congr' (.of_forall fun i => ?_)
  have e : (CoreArithmeticInjNs2.map fun ω α => (g • Z α) i ω) = CoreArithmeticInjNs2.map fun ω α => Z α i ω := by
    conv_rhs => rw [← convex_measure_mem_lem_222 (g i)⁻¹]
    rw [Measure.map_map (measurable_abs_sum_ne_lem (l · i)) (measurable_eq_lem_66 _)]
    rfl
  simp only [e, abs_eq_zero_lem_432]

theorem ConvexMeasureNs52.convex_measure_prop_lem_990 {Z Z' : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.ConvexMeasureNs752 Z Z') : R.ConvexMeasureNs52 Z' z :=
  ⟨l', h.2.1, (ConvexMeasureNs178.add hl.symm h.2.2).mono (fun i => convex_measure_le_lem_3812 _ _) fun i => convex_measure_le_lem_2026 _ _ _⟩
theorem ConvexMeasureNs52.convex_measure_eq_lem_3530 {Z Z' : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z)
    (h' : R.ConvexMeasureNs52 Z' z) : R.ConvexMeasureNs752 Z Z' :=
  (ConvexMeasureNs178.add h.2.2 h'.2.2).mono (fun i => convex_measure_le_lem_3812 _ _) fun i =>
    (convex_measure_le_lem_2026 _ (Measure.pi fun α => expDef_50 (z α i)) _).trans (by rw [convex_measure_eq_zero_lem_282 (Measure.pi _)])
theorem ConvexMeasureNs52.smul {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (g : ProjectiveVarieties) : R.ConvexMeasureNs52
    (fun α => g • Z α) z :=
  h.convex_measure_prop_lem_990 (fun α i => (h.1 α i).convex_measure_eq_lem_1760 (g i)) (convex_measure_eq_lem_142 h.1 g).symm
theorem ConvexMeasureNs52.convex_measure_eq_of_measurable_lem_90 {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => F i fun α => Z α i ω) ((Measure.pi fun α => expDef_50
        (z α i)).map (F i)) :=
  h.2.2.mono (fun i => convex_measure_le_lem_3812 _ _) fun i => by
    have e : CoreArithmeticInjNs2.map (fun ω => F i fun α => Z α i ω) = (CoreArithmeticInjNs2.map fun ω α => Z α i ω).map (F i) :=
      (Measure.map_map .of_discrete (measurable_abs_sum_ne_lem (h.1 · i))).symm
    rw [e]
    exact discr_measurable_le_lem _ _ _
theorem ConvexMeasureNs52.comp {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (e : τ ↪ σ) : R.ConvexMeasureNs52 (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), h.2.2.mono (fun i => convex_measure_le_lem_3812 _ _) fun i => by
    have := discr_measurable_le_lem (CoreArithmeticInjNs2.map fun ω α => Z α i ω) (Measure.pi fun α => expDef_50 (z α i)) fun x b => x
        (e b)
    rwa [ConvexMeasurePiNs.convex_measure_eq_lem_1242, Measure.map_map .of_discrete (measurable_abs_sum_ne_lem
        (h.1 · i))] at this⟩
theorem ConvexMeasureNs52.core_arithmetic_prop_lem_3572 {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (α : σ) : R.ConvexMeasureNs40 (Z α) (z α) :=
  h.comp ⟨fun _ => α, fun _ _ _ => rfl⟩
theorem ConvexMeasureNs40.convex_measure_eq_lem_3676 {Z z} (h : R.ConvexMeasureNs40 Z z) : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map (Z i)) (expDef_50
    (z i)) :=
  h.2.2.mono (fun i => convex_measure_le_lem_3812 _ _) fun i => by
    have := discr_measurable_le_lem (CoreArithmeticInjNs2.map fun ω (_ : Unit) => Z i ω) (Measure.pi fun _ : Unit => expDef_50
        (z i)) fun x => x ()
    rwa [ConvexMeasurePiNs.convex_measure_eq_lem_1592, Measure.map_map .of_discrete (measurable_abs_sum_ne_lem
        (Z := fun _ : Unit => Z i) fun _ => h.1 () i)] at this
theorem convex_measure_prop_lem_1602 {Z : convexMeasureDef_416} {z} (l : ∀ i, Loc (Z i)) (hz : R.ConvexMeasureNs764 z)
    (h : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map (Z i)) (expDef_50 (z i))) : R.ConvexMeasureNs40 Z z :=
  ⟨fun _ => l, fun _ => hz, h.mono (fun i => convex_measure_le_lem_3812 _ _) fun i => by
    have := discr_measurable_le_lem (CoreArithmeticInjNs2.map (Z i)) (expDef_50 (z i)) fun x (_ : Unit) => x
    rwa [Measure.map_map .of_discrete (measurable_eq_lem_70 (l i)), ConvexMeasurePiNs.convex_measure_eq_lem_7506] at this⟩
theorem ConvexMeasureNs40.IsPolynomialRingsLePred {Z z} (h : R.ConvexMeasureNs40 Z z) : R.Below Z fun i => Real.exp (z i) :=
  h.convex_measure_eq_lem_3676.mono (fun i => measureReal_nonneg) fun i => by
    have := (le_abs_self _).trans (abs_le_lem_1066 (CoreArithmeticInjNs2.map (Z i)) (expDef_50 (z i)) {x | Real.exp
        (z i) < |(x : ℝ)|})
    rwa [map_measureReal_apply (measurable_eq_lem_70 (h.1 () i)) .of_discrete, measureReal_def (expDef_50 _),
      ConvexMeasurePiNs.exp_abs_eq_zero_lem_6, ENNReal.toReal_zero, sub_zero] at this

theorem ConvexMeasureNs52.convex_measure_prop_lem_722 {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (α : σ) (e : τ → σ) (he : ∀ β, e β ≠ α) :
    R.ConvexMeasureNs492 (Z α) (Z ∘ e) :=
  (((h.convex_measure_eq_of_measurable_lem_90 fun _ x => (x α, fun b => x (e b))).add (h.convex_measure_eq_of_measurable_lem_90 fun _ x => x α)).add
    (h.convex_measure_eq_of_measurable_lem_90 fun _ x b => x (e b))).mono (fun i => convex_measure_le_lem_3812 _ _) fun i => by
    simp only [ConvexMeasurePiNs.convex_measure_eq_lem_6690 _ α e he]
    exact (convex_measure_le_lem_2026 _ (((Measure.pi fun α => expDef_50 (z α i)).map fun x => x α).prod
      ((Measure.pi fun α => expDef_50 (z α i)).map fun x b => x (e b))) _).trans ((add_le_add_right
      ((convex_measure_le_lem_218 _ _ _ _).trans_eq (congrArg₂ (· + ·) (convex_measure_eq_zero_lem_282 _ _) (convex_measure_eq_zero_lem_282 _ _))) _).trans_eq
      (add_assoc _ _ _).symm)
theorem ConvexMeasureNs492.comp {Z : convexMeasureDef_416} {V : σ → convexMeasureDef_416} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : R.ConvexMeasureNs492 Z V)
    (f : τ → ℕ → (σ → ℤ) → ℤ) : R.ConvexMeasureNs492 Z fun β i ω => f β i fun α => V α i ω :=
  h.mono (fun i => convex_measure_le_lem_3812 _ _) fun i => by
    have matrix_linear_iff_lem_784 := measurable_abs_sum_ne_lem (l' · i)
    have := discr_measurable_le_lem (CoreArithmeticInjNs2.map fun ω => (Z i ω, fun α => V α i ω))
      ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map fun ω α => V α i ω)) (Prod.map id fun v β => f β i v)
    rwa [Measure.map_map .of_discrete ((measurable_eq_lem_70 (l i)).prodMk matrix_linear_iff_lem_784),
      ← Measure.map_prod_map _ _ measurable_id .of_discrete, Measure.map_id,
      Measure.map_map .of_discrete matrix_linear_iff_lem_784] at this
theorem convex_measure_prop_lem_768 {Z : convexMeasureDef_416} {V : σ → convexMeasureDef_416} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : ∀ i, ProbabilityTheory.IndepFun (Z i) (fun ω α => V α i ω) CoreArithmeticInjNs2) : R.ConvexMeasureNs492 Z V :=
  convex_measure_eq_lem_7270.congr' (.of_forall fun i => by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (measurable_eq_lem_70 (l i)).aemeasurable
      (measurable_abs_sum_ne_lem (l' · i)).aemeasurable).1 (h i), abs_eq_zero_lem_432])
theorem ConvexMeasureNs52.option {V : σ → convexMeasureDef_416} {v} (h : R.ConvexMeasureNs52 V v) {Z z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs40 Z z)
    (hi : R.ConvexMeasureNs492 Z V) :
    R.ConvexMeasureNs52 (fun o : Option σ => o.elim Z V) fun o => o.elim z v :=
  ⟨fun o => o.rec (IsConvexMeasureExistsPred82.1 ()) h.1, fun o => o.rec (IsConvexMeasureExistsPred82.2.1 ()) h.2.1,
    ((ConvexMeasureNs178.add hi IsConvexMeasureExistsPred82.convex_measure_eq_lem_3676).add h.2.2).mono (fun i => convex_measure_le_lem_3812 _ _) fun i => by
    have mp := (measurable_eq_lem_70 (IsConvexMeasureExistsPred82.1 () i)).prodMk (measurable_abs_sum_ne_lem (h.1 · i))
    have := discr_measurable_le_lem (CoreArithmeticInjNs2.map fun ω => (Z i ω, fun α => V α i ω))
      ((expDef_50 (z i)).prod (Measure.pi fun α => expDef_50 (v α i))) fun c
          (o : Option σ) => o.elim c.1 c.2
    rw [ConvexMeasurePiNs.convex_measure_eq_lem_712, Measure.map_map .of_discrete mp] at this
    refine le_trans (le_of_eq ?_) (this.trans ((convex_measure_le_lem_2026 _ ((CoreArithmeticInjNs2.map (Z i)).prod
      (CoreArithmeticInjNs2.map fun ω α => V α i ω)) _).trans ?_))
    · congr 2
      · funext ω o; cases o <;> rfl
      · funext o; cases o <;> rfl
    · exact (add_le_add_right (convex_measure_le_lem_218 _ _ _ _) _).trans_eq (add_assoc _ _ _).symm⟩

theorem convex_measure_prop_lem_606 {Z Z' : σ → convexMeasureDef_416} (h : ∀ α i, Loc (Z α i)) (h' : ∀ α i, Loc (Z' α i))
    (hl : R.ConvexMeasureNs752 Z Z') : ∃ g : ProjectiveVarieties, ∀ α, R.ConvexMeasureNs834 (g • Z α) (Z' α) := by
  choose g hg using fun i => abs_ne_of_measurable_lem (PlacedTensorLiouville.MatrixLinearNs370.Loc.coreArithmeticDef_34 (h · i)) (PlacedTensorLiouville.MatrixLinearNs370.Loc.coreArithmeticDef_34
      (h' · i))
  exact ⟨g, fun α => ConvexMeasureNs178.mono hl (fun i => measureReal_nonneg) fun i =>
    (hg i).trans' (measureReal_mono fun ω hω e => hω (congrFun e α))⟩
private theorem convex_measure_eq_lem_6642 {Z : σ → convexMeasureDef_416} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β,
    R.ConvexMeasureNs764 (w β)) :
    ∃ W : τ → convexMeasureDef_416, R.ConvexMeasureNs52 W w ∧ (∀ i, CoreArithmeticInjNs2.map (fun ω β => W β i ω) = Measure.pi fun β => expDef_50
        (w β i)) ∧
      ∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) CoreArithmeticInjNs2 := by
  choose W hl hm hi using fun i => convex_measure_eq_lem_610 (PlacedTensorLiouville.MatrixLinearNs370.Loc.coreArithmeticDef_34 (h · i)) fun β => w β i
  exact ⟨fun β i => W i β, ⟨fun β i => hl i β, hw, convex_measure_eq_lem_7270.congr' (.of_forall fun i => by
    simp only [hm i, abs_eq_zero_lem_432])⟩, hm, hi⟩
theorem core_arithmetic_eq_lem_5888 {Z : σ → convexMeasureDef_416} (h : ∀ α i, Loc (Z α i)) {w : ℕ → ℝ} (hw : R.ConvexMeasureNs764 w) :
    ∃ W : convexMeasureDef_416, R.ConvexMeasureNs40 W w ∧ ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω α => Z α i ω) CoreArithmeticInjNs2 := by
  obtain ⟨W, hW, -, hi⟩ := convex_measure_eq_lem_6642 (τ := Unit) h fun _ => hw
  exact ⟨W (), hW, fun i => (hi i).comp (measurable_pi_apply ()) measurable_id⟩
theorem convex_measure_eq_lem_696 {Z : σ → convexMeasureDef_416} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.ConvexMeasureNs764
    (w β)) :
    ∃ W : τ → convexMeasureDef_416, R.ConvexMeasureNs52 W w ∧
      (∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) CoreArithmeticInjNs2) ∧
      ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ) (y : ρ → ℕ → ℝ),
        R.ConvexMeasureNs52 (fun γ i ω => f γ i fun α => Z α i ω) y →
        R.ConvexMeasureNs52 (Sum.elim (fun γ i ω => f γ i fun α => Z α i ω) W) (Sum.elim y w) := by
  obtain ⟨W, hW, hm, hi⟩ := convex_measure_eq_lem_6642 h hw
  refine ⟨W, hW, hi, fun {ρ} _ f y hY => ⟨fun a => a.rec hY.1 hW.1, fun a => a.rec hY.2.1 hW.2.1,
    hY.2.2.mono (fun i => convex_measure_le_lem_3812 _ _) fun i => ?_⟩⟩
  have mF : Measurable fun (v : σ → ℤ) γ => f γ i v := .of_discrete
  have sumDef_106 : Measurable fun ω γ => f γ i fun α => Z α i ω := mF.comp (measurable_abs_sum_ne_lem (h · i))
  have coreArithmeticDef_1512 := measurable_abs_sum_ne_lem (hW.1 · i)
  have := discr_measurable_le_lem (CoreArithmeticInjNs2.map fun ω => (fun γ => f γ i fun α => Z α i ω, fun β => W β i ω))
    ((Measure.pi fun γ => expDef_50 (y γ i)).prod (Measure.pi fun β => expDef_50
        (w β i))) fun c x => Sum.elim c.1 c.2 x
  rw [ConvexMeasurePiNs.convex_measure_eq_lem_4532, Measure.map_map .of_discrete (sumDef_106.prodMk coreArithmeticDef_1512),
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map sumDef_106.aemeasurable coreArithmeticDef_1512.aemeasurable).1
      ((hi i).symm.comp mF measurable_id), hm i] at this
  refine le_trans (le_of_eq ?_) (this.trans ((convex_measure_le_lem_218 _ _ _ _).trans_eq (by simp)))
  congr 2
  · funext ω x; cases x <;> rfl
  · funext x; cases x <;> rfl
private def convexMeasureDef_342 (I : Finset CombinatoricsGraphNs16) : Subgroup SchemesCurvesNs400 where
  carrier := {k | ∀ ω, ∀ m ∈ I, k.1 ω m = ω m}
  one_mem' _ _ _ := rfl
  mul_mem' {_ k'} hk hk' ω m hm := (hk (k'.1 ω) m hm).trans (hk' ω m hm)
  inv_mem' {k} hk ω m hm := (hk (k.1.symm ω) m hm).symm.trans (congrFun (k.1.apply_symm_apply ω) m)

theorem ConvexMeasureNs1580.convex_measure_eq_lem_4 {ι : Type} {H : ι → Set ProjectiveVarieties} (h : ConvexMeasureNs1580 H) (a : ι) :
    ∃ K : Subgroup ProjectiveVarieties, (K : Set ProjectiveVarieties) = H a := by
  obtain ⟨g, I, -, hH⟩ := h
  exact ⟨Subgroup.pi Set.univ fun i => (convexMeasureDef_342 (I a i)).comap (MulAut.conj (g i)⁻¹).toMonoidHom,
      by
    rw [hH a]; ext k; simp [Subgroup.mem_pi, convexMeasureDef_342]; exact Iff.rfl⟩
end ConvexMeasureNs2052

end PlacedTensorLiouville.Heights
