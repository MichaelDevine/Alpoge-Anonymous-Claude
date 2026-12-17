module

public import Proofs.Measure.MeasurableMeasureZmod13
import Proofs.Measure.MeasurableMeasureFilterEq15

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

namespace aux_sym_4249.AuxNs1028

theorem measurable_lem_45 {α : Type} [MeasurableSpace α] {f : aux_sym_1797 → α} (h : Loc f) : Measurable f := by
  obtain ⟨I, hI⟩ := h
  simpa only [Function.comp_def, aux_sym_4249.aux_sym_1256.aux_sym_1069.eq_of_finset_lem_437 hI] using
    (measurable_of_countable fun x => f (aux_sym_383 I x)).comp
        (aux_sym_4249.aux_sym_1256.aux_sym_1069.measurable_of_finset_lem I)
private theorem aux_lem_4241 (n : aux_sym_247) : Loc fun ω : aux_sym_1797 => ω n :=
  ⟨{n}, fun _ _ h => h n (by simp)⟩
theorem measurable_lem_42 (g : aux_sym_4202) : Measurable (g.1 : aux_sym_1797 → aux_sym_1797) :=
  measurable_pi_iff.2 fun m => measurable_lem_45 ((aux_lem_4241 m).aux_decl_574 g⁻¹)
theorem aux_eq_lem_6480 (g : aux_sym_4202) : aux_sym_7730.map g.1 = aux_sym_7730 := by
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (fun C hC => ?_) (by simp [Measure.map_apply (measurable_lem_42 g)])
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders C).1 hC
  have := aux_sym_4249.aux_sym_1256.aux_eq_lem_7317 g⁻¹ (A := fun ω : aux_sym_1797 => ω ∈ cylinder s S)
    ⟨s, fun x y h => by simp only [mem_cylinder]; congr 1; exact funext fun i => h i i.2⟩
  rw [Measure.map_apply (measurable_lem_42 g) (hS.cylinder s)]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 this
instance (z : ℝ) : IsProbabilityMeasure (aux_decl_805 z) := AuxNs4295.aux_lem_4322 z

section aux_sym_6776
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β]
theorem le_of_measure_lem_10 (p q : Measure α) : 0 ≤ aux_sym_5955 p q :=
  Real.iSup_nonneg fun _ => abs_nonneg _
theorem eq_of_measure_lem_4 (p q : Measure α) : aux_sym_5955 p q = aux_sym_5955 q p :=
  congrArg iSup (funext fun _ => abs_sub_comm _ _)
@[simp] theorem eq_zero_of_measure_lem_2 (p : Measure α) : aux_sym_5955 p p = 0 := by
  simp [aux_sym_5955]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure
    r]
theorem aux_le_lem_4699 (A : Set α) : |p.real A - q.real A| ≤ aux_sym_5955 p q :=
  le_ciSup (f := fun B => |p.real B - q.real B|) ⟨1, by
    rintro _ ⟨B, rfl⟩
    exact abs_sub_le_iff.2 ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
      (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩⟩ A
theorem aux_le_lem_5041 : aux_sym_5955 p r ≤ aux_sym_5955 p q + aux_sym_5955 q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (aux_le_lem_4699 p q A)
      (aux_le_lem_4699 q r A))
theorem aux_le_lem_1140 (f : α → β) : aux_sym_5955 (p.map f) (q.map f) ≤ aux_sym_5955 p q :=
  ciSup_le fun B => by
    rw [map_measureReal_apply .of_discrete .of_discrete,
        map_measureReal_apply .of_discrete .of_discrete]
    exact aux_le_lem_4699 p q _
private theorem ennreal_le_lem_4 (A : Set α) : p A ≤ q A + ENNReal.ofReal (aux_sym_5955 p q) := by
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := q), ← ENNReal.ofReal_add measureReal_nonneg
      (le_of_measure_lem_10 p q)]
  exact ENNReal.ofReal_le_ofReal (by linarith [(le_abs_self _).trans (aux_le_lem_4699 p q A)])
private theorem prod_le_of_measurable_measure_lem (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A : Set (α × β)} (hA : MeasurableSet A) : (p.prod p').real A ≤ (q.prod q').real A +
        (aux_sym_5955 p q + aux_sym_5955 p' q') := by
  have n := le_of_measure_lem_10 p q
  have n' := le_of_measure_lem_10 p' q'
  have s1 : p.prod p' A ≤ q.prod p' A + ENNReal.ofReal (aux_sym_5955 p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => ennreal_le_lem_4 p q _).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have s2 : q.prod p' A ≤ q.prod q' A + ENNReal.ofReal (aux_sym_5955 p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => ennreal_le_lem_4 p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ofReal_measureReal,
    add_comm (ENNReal.ofReal (aux_sym_5955 p q)), ← add_assoc]
  exact s1.trans (by gcongr)
theorem prod_le_of_measure_lem [Countable β] (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure
    q'] :
    aux_sym_5955 (p.prod p') (q.prod q') ≤ aux_sym_5955 p q + aux_sym_5955 p' q' := by
  refine ciSup_le fun A => ?_
  have hA : MeasurableSet A := by
    rw [show A = ⋃ b : β, {a | (a, b) ∈ A} ×ˢ {b} by ext ⟨a, b⟩; simp]
    exact .iUnion fun b => MeasurableSet.of_discrete.prod .of_discrete
  have h1 := prod_le_of_measurable_measure_lem p q p' q' hA
  have h2 := prod_le_of_measurable_measure_lem q p q' p' hA
  rw [eq_of_measure_lem_4 q, eq_of_measure_lem_4 q'] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem measure_sum_le_lem_4 [Countable α] {σ : Type} [Fintype σ] (μ ν : σ → Measure α) [∀ a,
    IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] : aux_sym_5955 (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, aux_sym_5955 (μ a) (ν a) := by
  classical
  revert μ ν
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (μ ν : σ → Measure α)
    [∀ a, IsProbabilityMeasure (μ a)] [∀ a, IsProbabilityMeasure (ν a)],
    aux_sym_5955 (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, aux_sym_5955 (μ a) (ν a)) ?_ ?_ ?_ σ
  · intro σ' τ' _ e ih μ ν _ _
    letI := Fintype.ofEquiv τ' e.symm
    rw [← (measurePreserving_piCongrLeft (μ := μ) e).map_eq,
      ← (measurePreserving_piCongrLeft (μ := ν) e).map_eq,
      ← e.sum_comp fun a => aux_sym_5955 (μ a) (ν a)]
    exact (aux_le_lem_1140 _ _ _).trans (ih (fun a => μ (e a)) fun a => ν (e a))
  · intro μ ν _ _
    simp [Measure.pi_of_empty μ, Measure.pi_of_empty ν]
  · intro σ' _ ih μ ν _ _
    have e : ∀ κ : Option σ' → Measure α, κ = fun o => o.elim (κ none) fun a => κ (some a) :=
      fun κ => funext fun o => by cases o <;> rfl
    conv_lhs => rw [e μ, e ν, ← AuxNs4295.measure_option_lem, ← AuxNs4295.measure_option_lem]
    rw [Fintype.sum_option]
    exact (aux_le_lem_1140 _ _ _).trans ((prod_le_of_measure_lem _ _ _ _).trans (add_le_add_right (ih _ _) _))
theorem aux_le_lem_6903 {f g : aux_sym_1797 → α} (hf : Loc f) (hg : Loc g) :
    aux_sym_5955 (aux_sym_7730.map f) (aux_sym_7730.map g) ≤ aux_sym_7730.real {ω | f ω ≠ g ω} := by
  refine ciSup_le fun A => abs_sub_le_iff.2 ⟨?_, ?_⟩ <;>
    rw [map_measureReal_apply (measurable_lem_45 hf) .of_discrete,
      map_measureReal_apply (measurable_lem_45 hg) .of_discrete, sub_le_iff_le_add'] <;>
    exact (measureReal_mono fun ω h => by by_cases e : f ω = g ω <;> simp_all).trans
      (measureReal_union_le _ _)
end aux_sym_6776

theorem measurable_lem_114 {σ : Type} {Z : σ → aux_sym_1797 → ℤ} (h : ∀ α, Loc
    (Z α)) : Measurable fun ω α => Z α ω :=
  measurable_pi_iff.2 fun α => measurable_lem_45 (h α)
theorem sum_le_lem_54 {σ : Type} [Fintype σ] (Z Z' : σ → aux_sym_1797 → ℤ) :
    aux_sym_7730.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, aux_sym_7730.real {ω | Z α ω ≠ Z' α ω} :=
  (measureReal_mono fun ω hω => by simpa [funext_iff] using hω).trans
      (measureReal_iUnion_fintype_le _)
theorem of_measurable_lem_26 {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [Countable α] [Countable β] {f : aux_sym_1797 → α} {g : aux_sym_1797 → β}
        (h : Indep f g) :
    ProbabilityTheory.IndepFun f g aux_sym_7730 := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_eq_lem_14729 h (· ∈ s) (· ∈ t)
  rwa [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
open Classical in
private theorem measure_eq_lem_15 {τ : Type} [Fintype τ] {w : τ → ℝ} {E : aux_sym_1797 → ∀ β, AuxNs4295.box
    (w β)} (hE : AuxNs2909 E) :
    aux_sym_7730.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => aux_decl_805 (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) :=
    measurable_pi_iff.2 fun β => measurable_lem_45 (hE.1.comp fun e => (e β : ℤ))
  refine Measure.ext_iff_singleton.2 fun x => ?_
  rw [Measure.map_apply hm (measurableSet_singleton x), ← Set.univ_pi_singleton, Measure.pi_pi]
  by_cases hx : ∀ β, x β ∈ AuxNs4295.box (w β)
  · have e := hE.2 fun β => ⟨x β, hx β⟩
    have : (fun ω β => (E ω β : ℤ)) ⁻¹' Set.univ.pi (fun β => {x β}) = {ω | E ω = fun β => ⟨x β,
        hx β⟩} := by
      ext ω; simp [funext_iff, Subtype.ext_iff]
    rw [this, ← ofReal_measureReal]
    simp only [aux_sym_4249.aux_sym_1256.aux_sym_297] at e
    rw [e]
    simp [AuxNs4295.ennreal_nnreal_eq_lem_14, hx, Fintype.card_pi]
    rw [← Finset.prod_inv_distrib, ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨0,
        AuxNs4295.aux_mem_lem_2365 _⟩)),
      ENNReal.ofReal_natCast]
  · push_neg at hx
    obtain ⟨β, hβ⟩ := hx
    rw [Finset.prod_eq_zero (Finset.mem_univ β) (by rw [AuxNs4295.ennreal_nnreal_eq_lem_14, if_neg hβ])]
    exact measure_mono_null (fun ω h => hβ (Set.mem_singleton_iff.1 (h β trivial) ▸
        (E ω β).2)) measure_empty
private theorem aux_lem_2491 {σ τ : Type} [Fintype σ] [Fintype τ] {Z : aux_sym_1797 → σ → ℤ} (h : Loc Z)
    (w : τ → ℝ) :
    ∃ W : τ → aux_sym_1797 → ℤ, (∀ β, Loc (W β)) ∧ (aux_sym_7730.map (fun ω β => W β ω) = Measure.pi fun β => aux_decl_805
        (w β)) ∧
      ProbabilityTheory.IndepFun (fun ω β => W β ω) Z aux_sym_7730 := by
  classical
  haveI : Nonempty (∀ β, AuxNs4295.box (w β)) := ⟨fun β => ⟨0, AuxNs4295.aux_mem_lem_2365 _⟩⟩
  obtain ⟨E, hE, hi⟩ := aux_sym_4249.aux_sym_1256.aux_lem_9289 (∀ β, AuxNs4295.box (w β)) h
  exact ⟨fun β ω => E ω β, fun β => hE.1.comp fun e => (e β : ℤ), measure_eq_lem_15 hE,
    of_measurable_lem_26 (hi.mono (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_24822 E fun e β => (e β : ℤ))
      (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 Z))⟩
theorem le_of_measurable_lem_5 {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {f f' : aux_sym_1797 → α}
    (h : Loc f)
    (h' : Loc f') : ∃ g : aux_sym_4202, aux_sym_7730.real {ω | aux_decl_574 g f ω ≠ f' ω} ≤ aux_sym_5955 (aux_sym_7730.map f) (aux_sym_7730.map f') := by
  obtain ⟨I, hI, hI'⟩ := aux_sym_4249.aux_sym_1256.aux_sym_1069.finset_exists_lem_9 h h'
  obtain ⟨g, -, hg⟩ := aux_sym_4249.aux_sym_1256.le_of_finset_lem_128 hI hI' fun A => by
    have := aux_le_lem_4699 (aux_sym_7730.map f) (aux_sym_7730.map f') A
    rw [map_measureReal_apply (measurable_lem_45 h) .of_discrete,
      map_measureReal_apply (measurable_lem_45 h') .of_discrete] at this
    exact (le_abs_self _).trans this
  exact ⟨g, hg⟩
namespace AuxNs6363
variable {R : AuxNs6363} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem tendsto_filter_lem_9 : Tendsto R.J (R.U : Filter ℕ) atTop :=
  R.aux_sym_5952.mono_left R.hU
theorem tendsto_nhds_of_eventually_lem {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.aux_decl_25 f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (Filter.le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
theorem aux_eq_lem_283 {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (R.U : Filter ℕ) (𝓝 x)) : R.aux_decl_25 f = x :=
  h.limUnder_eq
private theorem tendsto_nhds_lem_137 {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.aux_decl_53 z)) ∧ 0 ≤ R.aux_decl_53 z ∧ R.aux_decl_53 z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, R.tendsto_filter_lem_9.eventually_gt_atTop 0] with i a b aux_sym_5952
    exact ⟨div_nonneg a aux_sym_5952.le, (div_le_iff₀ aux_sym_5952).2 b⟩
  have hT := R.tendsto_nhds_of_eventually_lem (C := c) (hb.mono fun i hi => abs_le.2 ⟨by linarith [hi.1, hi.2], hi.2⟩)
  exact ⟨hT, ge_of_tendsto hT (hb.mono fun i => And.left), le_of_tendsto hT
      (hb.mono fun i => And.right)⟩
theorem AuxNs2477.aux_sym_189 {z} (h : R.AuxNs2477 z) : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i :=
  h.1.mono fun i hi => (sq_nonneg _).trans hi
theorem AuxNs2477.tendsto_nhds_lem_8 {z} (h : R.AuxNs2477 z) : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝
    (R.aux_decl_53 z)) :=
  (R.tendsto_nhds_lem_137 h.aux_sym_189 h.2.choose_spec.2).1
theorem AuxNs2477.aux_le_lem_8118 {z} (h : R.AuxNs2477 z) : 0 ≤ R.aux_decl_53 z ∧ R.aux_decl_53 z < 2 :=
  have := R.tendsto_nhds_lem_137 h.aux_sym_189 h.2.choose_spec.2
  ⟨this.2.1, this.2.2.trans_lt h.2.choose_spec.1⟩
theorem eq_of_tendsto_eventually_lem_5 {z : ℕ → ℝ} {t : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), R.logDef_34 i ≤ z i)
    (ht : t < 2)
    (h : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) : R.AuxNs2477 z ∧ R.aux_decl_53 z = t := by
  refine ⟨⟨h0, (t + 2) / 2, by linarith, ?_⟩, R.aux_eq_lem_283 h⟩
  filter_upwards [h.eventually (gt_mem_nhds (show t < (t + 2) / 2 by linarith)),
    R.tendsto_filter_lem_9.eventually_gt_atTop 0] with i a aux_sym_5952
  exact ((div_lt_iff₀ aux_sym_5952).1 a).le
private theorem AuxNs408.eventually_filter_le_lem {u : auxDef_283} (h : R.AuxNs408 u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [hC, R.tendsto_filter_lem_9.eventually_ge_atTop 0] with i a aux_sym_5952
  exact a.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) aux_sym_5952))
theorem AuxNs408.tendsto_filter_lem_8 {u : ℕ → ℕ} (h : R.AuxNs408 (aux_sym_2745 u)) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.aux_decl_53 fun i => Real.log (u i))) ∧ 0 ≤ R.aux_decl_53 fun i => Real.log (u i) := by
  obtain ⟨C, hC, hb⟩ := AuxNs408.eventually_filter_le_lem h
  have := R.tendsto_nhds_lem_137 (z := fun i => Real.log (u i)) (c := C)
    (.of_forall fun i => Real.log_natCast_nonneg _) ?_
  · exact ⟨this.1, this.2.1⟩
  filter_upwards [hb, R.tendsto_filter_lem_9.eventually_ge_atTop 0] with i hi aux_sym_5952
  rcases Nat.eq_zero_or_pos (u i) with h0 | h0
  · simp [h0, mul_nonneg hC aux_sym_5952]
  · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
    simpa [aux_sym_2745] using hi
theorem AuxNs408.add {u v : auxDef_283} (h : R.AuxNs408 u) (h' : R.AuxNs408 v) : R.AuxNs408 (u + v) := by
  obtain ⟨C, hC, hu⟩ := AuxNs408.eventually_filter_le_lem h
  obtain ⟨C', hC', aux_sym_6589⟩ := AuxNs408.eventually_filter_le_lem h'
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hu, aux_sym_6589, R.tendsto_filter_lem_9.eventually_ge_atTop 1] with i a b aux_sym_5952
  rw [add_mul _ 1, one_mul, Real.exp_add]
  simp only [Pi.add_apply, Int.cast_add]
  linarith [abs_add_le (u i : ℝ) (v i), Real.exp_le_exp.2 (show C * R.J i ≤
      (C + C') * R.J i by nlinarith),
    Real.exp_le_exp.2 (show C' * R.J i ≤ (C + C') * R.J i by nlinarith),
    mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp (R.J i) by linarith [Real.add_one_le_exp (R.J i)])
      (Real.exp_pos ((C + C') * R.J i)).le]
theorem AuxNs408.mul {u v : auxDef_283} (h : R.AuxNs408 u) (h' : R.AuxNs408 v) : R.AuxNs408 (u * v) := by
  obtain ⟨C, hu⟩ := h
  obtain ⟨C', aux_sym_6589⟩ := h'
  refine ⟨C + C', ?_⟩
  filter_upwards [hu, aux_sym_6589] with i a b
  simp only [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add]
  exact mul_le_mul a b (abs_nonneg _) (Real.exp_pos _).le
theorem AuxNs408.aux_sym_191 {u : auxDef_283} (h : R.AuxNs408 u) : R.AuxNs408 (-u) := by
  simpa [AuxNs6363.AuxNs408] using h
theorem aux_lem_2524 (c : ℤ) : R.AuxNs408 fun _ => c := by
  refine ⟨|(c : ℝ)|, ?_⟩
  filter_upwards [R.tendsto_filter_lem_9.eventually_ge_atTop 1] with i aux_sym_5952
  nlinarith [Real.add_one_le_exp (|(c : ℝ)| * R.J i), abs_nonneg (c : ℝ)]

theorem aux_lem_31535 : R.AuxNs803 fun _ => 0 :=
  isBigO_zero _ _
theorem AuxNs803.add {δ δ' : ℕ → ℝ} (h : R.AuxNs803 δ) (h' : R.AuxNs803 δ') : R.AuxNs803 fun i => δ i + δ' i :=
  IsBigO.add h h'
theorem AuxNs803.aux_lem_188 {δ : ℕ → ℝ} (h : R.AuxNs803 δ) (c : ℝ) : R.AuxNs803 fun i => c * δ i :=
  h.const_mul_left c
theorem AuxNs803.aux_sym_39 {δ : σ → ℕ → ℝ} (h : ∀ α, R.AuxNs803 (δ α)) : R.AuxNs803 fun i => ∑ α, δ α i :=
  (IsBigO.sum fun α _ => h α).congr_left fun i => Finset.sum_apply i _ _
theorem AuxNs803.mono' {δ δ' : ℕ → ℝ} (h : R.AuxNs803 δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.AuxNs803 δ :=
  (IsBigO.of_bound 1 (by
    filter_upwards [h0, hle] with i a b
    rw [Real.norm_of_nonneg a, Real.norm_of_nonneg (a.trans b)]
    linarith)).trans h
theorem AuxNs803.mono {δ δ' : ℕ → ℝ} (h : R.AuxNs803 δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i,
    δ i ≤ δ' i) : R.AuxNs803 δ :=
  h.mono' (.of_forall h0) (.of_forall hle)
theorem AuxNs803.congr' {δ δ' : ℕ → ℝ} (h : R.AuxNs803 δ) (e : ∀ᶠ i in (R.U : Filter ℕ),
    δ i = δ' i) : R.AuxNs803 δ' :=
  IsBigO.congr' h e .rfl

theorem AuxNs2649.aux_sym_169 (Z : auxDef_6683) : R.AuxNs2649 Z Z := by
  unfold AuxNs6363.AuxNs2649
  simpa using R.aux_lem_31535
theorem AuxNs2649.symm {Z Z'} (h : R.AuxNs2649 Z Z') : R.AuxNs2649 Z' Z :=
  AuxNs803.congr' h (.of_forall fun i => congrArg aux_sym_7730.real (Set.ext fun _ => ne_comm))
theorem AuxNs2649.comp {Z Z' : σ → auxDef_6683} (h : ∀ α, R.AuxNs2649 (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.AuxNs2649 (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω :=
  (AuxNs803.aux_sym_39 (δ := fun α i => aux_sym_7730.real {ω | Z α i ω ≠ Z' α i ω}) h).mono (fun i => measureReal_nonneg)
    fun i =>
    (sum_le_lem_54 (fun α => Z α i) fun α => Z' α i).trans' (measureReal_mono fun ω hω e => hω
        (congrArg (f i) e))

theorem AuxNs2429.symm {Z Z' : σ → auxDef_6683} (h : R.AuxNs2429 Z Z') : R.AuxNs2429 Z' Z :=
  AuxNs803.congr' h (.of_forall fun i => eq_of_measure_lem_4 _ _)
theorem aux_lem_31016 {Z Z' : σ → auxDef_6683} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (h : ∀ α, R.AuxNs2649 (Z α) (Z' α)) : R.AuxNs2429 Z Z' :=
  (AuxNs803.aux_sym_39 h).mono (fun i => le_of_measure_lem_10 _ _) fun i =>
    (aux_le_lem_6903 (aux_sym_4249.aux_sym_1256.Loc.aux_decl_151 (l · i)) (aux_sym_4249.aux_sym_1256.Loc.aux_decl_151 (l' · i))).trans
        (sum_le_lem_54 _ _)
theorem aux_lem_637 {Z : σ → auxDef_6683} (l : ∀ α i, Loc (Z α i)) (g : aux_sym_7646) : R.AuxNs2429
    (fun α => g • Z α) Z := by
  refine aux_lem_31535.congr' (.of_forall fun i => ?_)
  have e : (aux_sym_7730.map fun ω α => (g • Z α) i ω) = aux_sym_7730.map fun ω α => Z α i ω := by
    conv_rhs => rw [← aux_eq_lem_6480 (g i)⁻¹]
    rw [Measure.map_map (measurable_lem_114 (l · i)) (measurable_lem_42 _)]
    rfl
  simp only [e, eq_zero_of_measure_lem_2]

theorem AuxNs212.aux_lem_19118 {Z Z' : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.AuxNs2429 Z Z') : R.AuxNs212 Z' z :=
  ⟨l', h.2.1, (AuxNs803.add hl.symm h.2.2).mono (fun i => le_of_measure_lem_10 _ _) fun i => aux_le_lem_5041 _ _ _⟩
theorem AuxNs212.aux_lem_15678 {Z Z' : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z)
    (h' : R.AuxNs212 Z' z) : R.AuxNs2429 Z Z' :=
  (AuxNs803.add h.2.2 h'.2.2).mono (fun i => le_of_measure_lem_10 _ _) fun i =>
    (aux_le_lem_5041 _ (Measure.pi fun α => aux_decl_805 (z α i)) _).trans (by rw [eq_of_measure_lem_4 (Measure.pi _)])
theorem AuxNs212.smul {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (g : aux_sym_7646) : R.AuxNs212
    (fun α => g • Z α) z :=
  h.aux_lem_19118 (fun α i => (h.1 α i).aux_decl_574 (g i)) (aux_lem_637 h.1 g).symm
theorem AuxNs212.measure_of_measurable_lem_3 {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => F i fun α => Z α i ω) ((Measure.pi fun α => aux_decl_805
        (z α i)).map (F i)) :=
  h.2.2.mono (fun i => le_of_measure_lem_10 _ _) fun i => by
    have e : aux_sym_7730.map (fun ω => F i fun α => Z α i ω) = (aux_sym_7730.map fun ω α => Z α i ω).map (F i) :=
      (Measure.map_map .of_discrete (measurable_lem_114 (h.1 · i))).symm
    rw [e]
    exact aux_le_lem_1140 _ _ _
theorem AuxNs212.comp {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (e : τ ↪ σ) : R.AuxNs212 (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), h.2.2.mono (fun i => le_of_measure_lem_10 _ _) fun i => by
    have := aux_le_lem_1140 (aux_sym_7730.map fun ω α => Z α i ω) (Measure.pi fun α => aux_decl_805 (z α i)) fun x b => x
        (e b)
    rwa [AuxNs4295.measure_eq_lem_5, Measure.map_map .of_discrete (measurable_lem_114
        (h.1 · i))] at this⟩
theorem AuxNs212.aux_sym_10048 {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (α : σ) : R.AuxNs131 (Z α) (z α) :=
  h.comp ⟨fun _ => α, fun _ _ _ => rfl⟩
theorem AuxNs131.aux_lem_16369 {Z z} (h : R.AuxNs131 Z z) : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map (Z i)) (aux_decl_805
    (z i)) :=
  h.2.2.mono (fun i => le_of_measure_lem_10 _ _) fun i => by
    have := aux_le_lem_1140 (aux_sym_7730.map fun ω (_ : Unit) => Z i ω) (Measure.pi fun _ : Unit => aux_decl_805
        (z i)) fun x => x ()
    rwa [AuxNs4295.measure_eq_lem_6, Measure.map_map .of_discrete (measurable_lem_114
        (Z := fun _ : Unit => Z i) fun _ => h.1 () i)] at this
theorem aux_lem_29109 {Z : auxDef_6683} {z} (l : ∀ i, Loc (Z i)) (hz : R.AuxNs2477 z)
    (h : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map (Z i)) (aux_decl_805 (z i))) : R.AuxNs131 Z z :=
  ⟨fun _ => l, fun _ => hz, h.mono (fun i => le_of_measure_lem_10 _ _) fun i => by
    have := aux_le_lem_1140 (aux_sym_7730.map (Z i)) (aux_decl_805 (z i)) fun x (_ : Unit) => x
    rwa [Measure.map_map .of_discrete (measurable_lem_45 (l i)), AuxNs4295.measure_eq_lem_16] at this⟩
theorem AuxNs131.aux_sym_277 {Z z} (h : R.AuxNs131 Z z) : R.AuxNs1162 Z fun i => Real.exp (z i) :=
  h.aux_lem_16369.mono (fun i => measureReal_nonneg) fun i => by
    have := (le_abs_self _).trans (aux_le_lem_4699 (aux_sym_7730.map (Z i)) (aux_decl_805 (z i)) {x | Real.exp
        (z i) < |(x : ℝ)|})
    rwa [map_measureReal_apply (measurable_lem_45 (h.1 () i)) .of_discrete, measureReal_def (aux_decl_805 _),
      AuxNs4295.exp_eq_zero_lem_12, ENNReal.toReal_zero, sub_zero] at this

theorem AuxNs212.aux_lem_13556 {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (α : σ) (e : τ → σ) (he : ∀ β, e β ≠ α) :
    R.AuxNs1655 (Z α) (Z ∘ e) :=
  (((h.measure_of_measurable_lem_3 fun _ x => (x α, fun b => x (e b))).add (h.measure_of_measurable_lem_3 fun _ x => x α)).add
    (h.measure_of_measurable_lem_3 fun _ x b => x (e b))).mono (fun i => le_of_measure_lem_10 _ _) fun i => by
    simp only [AuxNs4295.measure_prod_lem _ α e he]
    exact (aux_le_lem_5041 _ (((Measure.pi fun α => aux_decl_805 (z α i)).map fun x => x α).prod
      ((Measure.pi fun α => aux_decl_805 (z α i)).map fun x b => x (e b))) _).trans ((add_le_add_right
      ((prod_le_of_measure_lem _ _ _ _).trans_eq (congrArg₂ (· + ·) (eq_of_measure_lem_4 _ _) (eq_of_measure_lem_4 _ _))) _).trans_eq
      (add_assoc _ _ _).symm)
theorem AuxNs1655.comp {Z : auxDef_6683} {V : σ → auxDef_6683} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : R.AuxNs1655 Z V)
    (f : τ → ℕ → (σ → ℤ) → ℤ) : R.AuxNs1655 Z fun β i ω => f β i fun α => V α i ω :=
  h.mono (fun i => le_of_measure_lem_10 _ _) fun i => by
    have aux_sym_6617 := measurable_lem_114 (l' · i)
    have := aux_le_lem_1140 (aux_sym_7730.map fun ω => (Z i ω, fun α => V α i ω))
      ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map fun ω α => V α i ω)) (Prod.map id fun v β => f β i v)
    rwa [Measure.map_map .of_discrete ((measurable_lem_45 (l i)).prodMk aux_sym_6617),
      ← Measure.map_prod_map _ _ measurable_id .of_discrete, Measure.map_id,
      Measure.map_map .of_discrete aux_sym_6617] at this
theorem aux_lem_14241 {Z : auxDef_6683} {V : σ → auxDef_6683} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : ∀ i, ProbabilityTheory.IndepFun (Z i) (fun ω α => V α i ω) aux_sym_7730) : R.AuxNs1655 Z V :=
  aux_lem_31535.congr' (.of_forall fun i => by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (measurable_lem_45 (l i)).aemeasurable
      (measurable_lem_114 (l' · i)).aemeasurable).1 (h i), eq_zero_of_measure_lem_2])
theorem AuxNs212.option {V : σ → auxDef_6683} {v} (h : R.AuxNs212 V v) {Z z} (aux_sym_5944 : R.AuxNs131 Z z)
    (hi : R.AuxNs1655 Z V) :
    R.AuxNs212 (fun o : Option σ => o.elim Z V) fun o => o.elim z v :=
  ⟨fun o => o.rec (aux_sym_5944.1 ()) h.1, fun o => o.rec (aux_sym_5944.2.1 ()) h.2.1,
    ((AuxNs803.add hi aux_sym_5944.aux_lem_16369).add h.2.2).mono (fun i => le_of_measure_lem_10 _ _) fun i => by
    have mp := (measurable_lem_45 (aux_sym_5944.1 () i)).prodMk (measurable_lem_114 (h.1 · i))
    have := aux_le_lem_1140 (aux_sym_7730.map fun ω => (Z i ω, fun α => V α i ω))
      ((aux_decl_805 (z i)).prod (Measure.pi fun α => aux_decl_805 (v α i))) fun c
          (o : Option σ) => o.elim c.1 c.2
    rw [AuxNs4295.measure_option_lem, Measure.map_map .of_discrete mp] at this
    refine le_trans (le_of_eq ?_) (this.trans ((aux_le_lem_5041 _ ((aux_sym_7730.map (Z i)).prod
      (aux_sym_7730.map fun ω α => V α i ω)) _).trans ?_))
    · congr 2
      · funext ω o; cases o <;> rfl
      · funext o; cases o <;> rfl
    · exact (add_le_add_right (prod_le_of_measure_lem _ _ _ _) _).trans_eq (add_assoc _ _ _).symm⟩

theorem aux_exists_lem_200 {Z Z' : σ → auxDef_6683} (h : ∀ α i, Loc (Z α i)) (h' : ∀ α i, Loc (Z' α i))
    (hl : R.AuxNs2429 Z Z') : ∃ g : aux_sym_7646, ∀ α, R.AuxNs2649 (g • Z α) (Z' α) := by
  choose g hg using fun i => le_of_measurable_lem_5 (aux_sym_4249.aux_sym_1256.Loc.aux_decl_151 (h · i)) (aux_sym_4249.aux_sym_1256.Loc.aux_decl_151
      (h' · i))
  exact ⟨g, fun α => AuxNs803.mono hl (fun i => measureReal_nonneg) fun i =>
    (hg i).trans' (measureReal_mono fun ω hω e => hω (congrFun e α))⟩
private theorem measure_eq_lem_14 {Z : σ → auxDef_6683} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β,
    R.AuxNs2477 (w β)) :
    ∃ W : τ → auxDef_6683, R.AuxNs212 W w ∧ (∀ i, aux_sym_7730.map (fun ω β => W β i ω) = Measure.pi fun β => aux_decl_805
        (w β i)) ∧
      ∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) aux_sym_7730 := by
  choose W hl hm hi using fun i => aux_lem_2491 (aux_sym_4249.aux_sym_1256.Loc.aux_decl_151 (h · i)) fun β => w β i
  exact ⟨fun β i => W i β, ⟨fun β i => hl i β, hw, aux_lem_31535.congr' (.of_forall fun i => by
    simp only [hm i, eq_zero_of_measure_lem_2])⟩, hm, hi⟩
theorem aux_sym_2695 {Z : σ → auxDef_6683} (h : ∀ α i, Loc (Z α i)) {w : ℕ → ℝ} (hw : R.AuxNs2477 w) :
    ∃ W : auxDef_6683, R.AuxNs131 W w ∧ ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω α => Z α i ω) aux_sym_7730 := by
  obtain ⟨W, hW, -, hi⟩ := measure_eq_lem_14 (τ := Unit) h fun _ => hw
  exact ⟨W (), hW, fun i => (hi i).comp (measurable_pi_apply ()) measurable_id⟩
theorem aux_exists_lem_49 {Z : σ → auxDef_6683} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.AuxNs2477
    (w β)) :
    ∃ W : τ → auxDef_6683, R.AuxNs212 W w ∧
      (∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) aux_sym_7730) ∧
      ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ) (y : ρ → ℕ → ℝ),
        R.AuxNs212 (fun γ i ω => f γ i fun α => Z α i ω) y →
        R.AuxNs212 (Sum.elim (fun γ i ω => f γ i fun α => Z α i ω) W) (Sum.elim y w) := by
  obtain ⟨W, hW, hm, hi⟩ := measure_eq_lem_14 h hw
  refine ⟨W, hW, hi, fun {ρ} _ f y hY => ⟨fun a => a.rec hY.1 hW.1, fun a => a.rec hY.2.1 hW.2.1,
    hY.2.2.mono (fun i => le_of_measure_lem_10 _ _) fun i => ?_⟩⟩
  have mF : Measurable fun (v : σ → ℤ) γ => f γ i v := .of_discrete
  have aux_sym_1612 : Measurable fun ω γ => f γ i fun α => Z α i ω := mF.comp (measurable_lem_114 (h · i))
  have aux_sym_5687 := measurable_lem_114 (hW.1 · i)
  have := aux_le_lem_1140 (aux_sym_7730.map fun ω => (fun γ => f γ i fun α => Z α i ω, fun β => W β i ω))
    ((Measure.pi fun γ => aux_decl_805 (y γ i)).prod (Measure.pi fun β => aux_decl_805
        (w β i))) fun c x => Sum.elim c.1 c.2 x
  rw [AuxNs4295.measure_prod_eq_lem_3, Measure.map_map .of_discrete (aux_sym_1612.prodMk aux_sym_5687),
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map aux_sym_1612.aemeasurable aux_sym_5687.aemeasurable).1
      ((hi i).symm.comp mF measurable_id), hm i] at this
  refine le_trans (le_of_eq ?_) (this.trans ((prod_le_of_measure_lem _ _ _ _).trans_eq (by simp)))
  congr 2
  · funext ω x; cases x <;> rfl
  · funext x; cases x <;> rfl
private def subgroupFinsetDef_4 (I : Finset aux_sym_247) : Subgroup aux_sym_4202 where
  carrier := {k | ∀ ω, ∀ m ∈ I, k.1 ω m = ω m}
  one_mem' _ _ _ := rfl
  mul_mem' {_ k'} hk hk' ω m hm := (hk (k'.1 ω) m hm).trans (hk' ω m hm)
  inv_mem' {k} hk ω m hm := (hk (k.1.symm ω) m hm).symm.trans (congrFun (k.1.apply_symm_apply ω) m)

theorem AuxNs4920.aux_lem_20 {ι : Type} {H : ι → Set aux_sym_7646} (h : AuxNs4920 H) (a : ι) :
    ∃ K : Subgroup aux_sym_7646, (K : Set aux_sym_7646) = H a := by
  obtain ⟨g, I, -, hH⟩ := h
  exact ⟨Subgroup.pi Set.univ fun i => (subgroupFinsetDef_4 (I a i)).comap (MulAut.conj (g i)⁻¹).toMonoidHom,
      by
    rw [hH a]; ext k; simp [Subgroup.mem_pi, subgroupFinsetDef_4]; exact Iff.rfl⟩
end AuxNs6363

end aux_sym_4249.AuxNs1028
