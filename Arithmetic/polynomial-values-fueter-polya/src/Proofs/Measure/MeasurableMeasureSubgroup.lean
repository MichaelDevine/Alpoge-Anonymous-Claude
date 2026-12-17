module

public import Proofs.Measure.MeasurableMeasureZmod
import Proofs.Measure.MeasurableMeasureFilterEq6

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

namespace aux_sym_4249.AuxNs1028

theorem measurable_lem_45 {α : Type} [MeasurableSpace α] {f : aux_sym_1797 → α} (h : Loc f) : Measurable f := by
  obtain ⟨I, hI⟩ := h
  have : Nonempty α := ⟨f fun _ => 0⟩
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact Measurable.of_discrete.comp (Measurable.of_eval fun n => measurable_pi_apply n.1)

private theorem aux_lem_4241 (n : aux_sym_247) : Loc fun ω : aux_sym_1797 => ω n :=
  ⟨{n}, fun _ _ h => h n (by simp)⟩

theorem measurable_lem_42 (g : aux_sym_4202) : Measurable (g.1 : aux_sym_1797 → aux_sym_1797) :=
  Measurable.of_eval fun n => measurable_lem_45 ((aux_lem_4241 n).aux_decl_574 g⁻¹)

theorem aux_eq_lem_6480 (g : aux_sym_4202) : aux_sym_7730.map g.1 = aux_sym_7730 := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hl : Loc fun ω : aux_sym_1797 => ω ∈ (s : Set aux_sym_247).pi t :=
    ⟨s, fun ω ω' h => propext (forall₂_congr fun n hn => by rw [h n hn])⟩
  have hm : MeasurableSet ((s : Set aux_sym_247).pi t) := MeasurableSet.pi s.countable_toSet fun n _ => ht n
  have h : aux_sym_7730.real (g.1 ⁻¹' (s : Set aux_sym_247).pi t) = aux_sym_7730.real ((s : Set aux_sym_247).pi t) := aux_sym_1256.aux_eq_lem_7317 g⁻¹ hl
  rw [Measure.map_apply (measurable_lem_42 g) hm,
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 h]
  exact Measure.infinitePi_pi _ fun n _ => ht n

instance (z : ℝ) : IsProbabilityMeasure (aux_decl_805 z) := AuxNs4295.aux_lem_4322 z

section aux_sym_6776
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
theorem le_of_measure_lem_10 (p q : Measure α) : 0 ≤ aux_sym_5955 p q := Real.iSup_nonneg fun _ => abs_nonneg _
theorem eq_of_measure_lem_4 (p q : Measure α) : aux_sym_5955 p q = aux_sym_5955 q p := by simp only [aux_sym_5955, abs_sub_comm]
@[simp] theorem eq_zero_of_measure_lem_2 (p : Measure α) : aux_sym_5955 p p = 0 := by simp [aux_sym_5955]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]
theorem aux_le_lem_4699 (A : Set α) : |p.real A - q.real A| ≤ aux_sym_5955 p q := by
  refine le_ciSup (f := fun A : Set α => |p.real A - q.real A|) ⟨1, ?_⟩ A
  rintro _ ⟨A, rfl⟩
  have h₁ : p.real A ≤ 1 := measureReal_le_one
  have h₂ : q.real A ≤ 1 := measureReal_le_one
  have h₃ : 0 ≤ p.real A := measureReal_nonneg
  have h₄ : 0 ≤ q.real A := measureReal_nonneg
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem aux_le_lem_5041 : aux_sym_5955 p r ≤ aux_sym_5955 p q + aux_sym_5955 q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (aux_le_lem_4699 p q A) (aux_le_lem_4699 q r A))
theorem aux_le_lem_1140 (f : α → β) : aux_sym_5955 (p.map f) (q.map f) ≤ aux_sym_5955 p q := by
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  exact aux_le_lem_4699 p q _

private theorem ennreal_le_lem_4 (A : Set α) : p A ≤ q A + ENNReal.ofReal (aux_sym_5955 p q) := by
  have h := (abs_sub_le_iff.1 (aux_le_lem_4699 p q A)).1
  rw [sub_le_iff_le_add'] at h
  have h₂ := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_add measureReal_nonneg (le_of_measure_lem_10 p q), ofReal_measureReal, ofReal_measureReal] at h₂

private theorem prod_le_of_measurable_measure_lem (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A : Set (α × β)} (hA : MeasurableSet A) : (p.prod p').real A ≤ (q.prod q').real A + (aux_sym_5955 p q + aux_sym_5955 p' q') := by
  have h₁ : (p.prod p') A ≤ (q.prod p') A + ENNReal.ofReal (aux_sym_5955 p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => ennreal_le_lem_4 p q _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₂ : (q.prod p') A ≤ (q.prod q') A + ENNReal.ofReal (aux_sym_5955 p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => ennreal_le_lem_4 p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₃ := ENNReal.toReal_mono (by finiteness) (h₁.trans (add_le_add h₂ le_rfl))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (le_of_measure_lem_10 _ _), ENNReal.toReal_ofReal (le_of_measure_lem_10 _ _)] at h₃
  simp only [measureReal_def]
  linarith

theorem prod_le_of_measure_lem [Countable β] (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q'] :
    aux_sym_5955 (p.prod p') (q.prod q') ≤ aux_sym_5955 p q + aux_sym_5955 p' q' := by
  refine ciSup_le fun A => ?_
  have hA : MeasurableSet A := by
    have e : A = ⋃ y, ((fun x => (x, y)) ⁻¹' A) ×ˢ {y} := by
      ext ⟨x, y⟩
      simp
    rw [e]
    exact MeasurableSet.iUnion fun y => MeasurableSet.of_discrete.prod MeasurableSet.of_discrete
  have h₁ := prod_le_of_measurable_measure_lem p q p' q' hA
  have h₂ := prod_le_of_measurable_measure_lem q p q' p' hA
  rw [eq_of_measure_lem_4 q p, eq_of_measure_lem_4 q' p'] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem measure_sum_le_lem_4 [Countable α] {σ : Type} [Fintype σ] (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] : aux_sym_5955 (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, aux_sym_5955 (μ a) (ν a) := by
  revert μ ν
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)], aux_sym_5955 (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, aux_sym_5955 (μ a) (ν a)) ?_ ?_ ?_ σ
  · intro σ τ _ e ih μ ν _ _
    let : Fintype σ := Fintype.ofEquiv τ e.symm
    have h := aux_le_lem_1140 (Measure.pi fun a => μ (e a)) (Measure.pi fun a => ν (e a))
      fun x b => x (e.symm.toEmbedding b)
    rw [AuxNs4295.measure_eq_lem_5, AuxNs4295.measure_eq_lem_5] at h
    simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at h
    exact h.trans ((ih _ _).trans_eq (e.sum_comp fun b => aux_sym_5955 (μ b) (ν b)))
  · intro μ ν _ _
    simp [Subsingleton.elim μ ν]
  · intro σ _ ih μ ν _ _
    have e : ∀ ρ : Option σ → Measure α, ρ = fun o => o.elim (ρ none) fun a => ρ (some a) :=
      fun ρ => funext fun o => by cases o <;> rfl
    have h := aux_le_lem_1140 ((μ none).prod (Measure.pi fun a => μ (some a)))
      ((ν none).prod (Measure.pi fun a => ν (some a))) fun c (o : Option σ) => o.elim c.1 c.2
    rw [AuxNs4295.measure_option_lem, AuxNs4295.measure_option_lem, ← e, ← e] at h
    rw [Fintype.sum_option]
    exact h.trans ((prod_le_of_measure_lem _ _ _ _).trans (add_le_add le_rfl (ih _ _)))

theorem aux_le_lem_6903 {f g : aux_sym_1797 → α} (hf : Loc f) (hg : Loc g) :
    aux_sym_5955 (aux_sym_7730.map f) (aux_sym_7730.map g) ≤ aux_sym_7730.real {ω | f ω ≠ g ω} := by
  have key : ∀ (f g : aux_sym_1797 → α) (A : Set α), aux_sym_7730.real (f ⁻¹' A) ≤ aux_sym_7730.real (g ⁻¹' A) + aux_sym_7730.real {ω | f ω ≠ g ω} := by
    intro f g A
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases h : f ω = g ω
    · exact Or.inl (show g ω ∈ A from h ▸ hω)
    · exact Or.inr h
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply (measurable_lem_45 hf) MeasurableSet.of_discrete,
    map_measureReal_apply (measurable_lem_45 hg) MeasurableSet.of_discrete]
  have h₁ := key f g A
  have h₂ := key g f A
  simp only [ne_comm (a := g _)] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
end aux_sym_6776

theorem measurable_lem_114 {σ : Type} {Z : σ → aux_sym_1797 → ℤ} (h : ∀ α, Loc (Z α)) : Measurable fun ω α => Z α ω :=
  Measurable.of_eval fun α => measurable_lem_45 (h α)

theorem sum_le_lem_54 {σ : Type} [Fintype σ] (Z Z' : σ → aux_sym_1797 → ℤ) :
    aux_sym_7730.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, aux_sym_7730.real {ω | Z α ω ≠ Z' α ω} := by
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_iUnion_fintype_le _)
  exact Set.mem_iUnion.2 (Function.ne_iff.1 hω)

theorem of_measurable_lem_26 {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [Countable α] [Countable β] {f : aux_sym_1797 → α} {g : aux_sym_1797 → β} (h : Indep f g) :
    ProbabilityTheory.IndepFun f g aux_sym_7730 := by
  have hf := measurable_lem_45 h.1
  have hg := measurable_lem_45 h.2.1
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  refine Measure.ext_of_singleton fun c => ?_
  rw [← measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _), ← Set.singleton_prod_singleton,
    measureReal_prod_prod, map_measureReal_apply (hf.prodMk hg) MeasurableSet.of_discrete,
    map_measureReal_apply hf MeasurableSet.of_discrete, map_measureReal_apply hg MeasurableSet.of_discrete]
  exact h.2.2 c.1 c.2

open Classical in
private theorem measure_eq_lem_15 {τ : Type} [Fintype τ] {w : τ → ℝ} {E : aux_sym_1797 → ∀ β, AuxNs4295.box (w β)} (hE : AuxNs2909 E) :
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

private theorem aux_lem_2491 {σ τ : Type} [Fintype σ] [Fintype τ] {Z : aux_sym_1797 → σ → ℤ} (h : Loc Z) (w : τ → ℝ) :
    ∃ W : τ → aux_sym_1797 → ℤ, (∀ β, Loc (W β)) ∧ (aux_sym_7730.map (fun ω β => W β ω) = Measure.pi fun β => aux_decl_805 (w β)) ∧
      ProbabilityTheory.IndepFun (fun ω β => W β ω) Z aux_sym_7730 := by
  classical
  have : Nonempty (∀ β, AuxNs4295.box (w β)) := ⟨fun β => ⟨0, AuxNs4295.aux_mem_lem_2365 _⟩⟩
  obtain ⟨E, hE, hi⟩ := aux_sym_1256.aux_lem_9289 (∀ β, AuxNs4295.box (w β)) h
  refine ⟨fun β ω => E ω β, fun β => hE.1.comp fun x => (x β : ℤ), measure_eq_lem_15 hE, of_measurable_lem_26 ?_⟩
  exact hi.mono (fun ω ω' e => by simp only [e]) fun _ _ e => e

theorem le_of_measurable_lem_5 {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {f f' : aux_sym_1797 → α} (h : Loc f)
    (h' : Loc f') : ∃ g : aux_sym_4202, aux_sym_7730.real {ω | aux_decl_574 g f ω ≠ f' ω} ≤ aux_sym_5955 (aux_sym_7730.map f) (aux_sym_7730.map f') := by
  obtain ⟨I, hI⟩ := h.aux_sym_352 h'
  have d : DependsOn f (I : Set aux_sym_247) := fun _ _ e => congrArg Prod.fst (hI e)
  have d' : DependsOn f' (I : Set aux_sym_247) := fun _ _ e => congrArg Prod.snd (hI e)
  obtain ⟨g, -, hg⟩ := aux_sym_1256.le_of_finset_lem_128 d d' (ε := aux_sym_5955 (aux_sym_7730.map f) (aux_sym_7730.map f')) fun A => by
    have := aux_le_lem_4699 (aux_sym_7730.map f) (aux_sym_7730.map f') A
    rw [map_measureReal_apply (measurable_lem_45 h) MeasurableSet.of_discrete,
      map_measureReal_apply (measurable_lem_45 h') MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans this
  exact ⟨g, hg⟩

namespace AuxNs6363
variable {R : AuxNs6363} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem tendsto_filter_lem_9 : Tendsto R.J (R.U : Filter ℕ) atTop := R.aux_sym_5952.mono_left R.hU
theorem tendsto_nhds_of_eventually_lem {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.aux_decl_25 f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
theorem aux_eq_lem_283 {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (R.U : Filter ℕ) (𝓝 x)) : R.aux_decl_25 f = x := h.limUnder_eq

private theorem tendsto_nhds_lem_137 {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.aux_decl_53 z)) ∧ 0 ≤ R.aux_decl_53 z ∧ R.aux_decl_53 z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, tendsto_filter_lem_9.eventually_gt_atTop 0] with i a b aux_sym_5952
    exact ⟨div_nonneg a aux_sym_5952.le, (div_le_iff₀ aux_sym_5952).2 b⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.aux_decl_53 z)) :=
    tendsto_nhds_of_eventually_lem (C := c) (hb.mono fun i hi => (abs_of_nonneg hi.1).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb.mono fun _ hi => hi.1), le_of_tendsto ht (hb.mono fun _ hi => hi.2)⟩

theorem AuxNs2477.aux_sym_189 {z} (h : R.AuxNs2477 z) : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i :=
  h.1.mono fun _ hi => (sq_nonneg _).trans hi
theorem AuxNs2477.tendsto_nhds_lem_8 {z} (h : R.AuxNs2477 z) : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.aux_decl_53 z)) :=
  (tendsto_nhds_lem_137 h.aux_sym_189 h.2.choose_spec.2).1
theorem AuxNs2477.aux_le_lem_8118 {z} (h : R.AuxNs2477 z) : 0 ≤ R.aux_decl_53 z ∧ R.aux_decl_53 z < 2 :=
  ⟨(tendsto_nhds_lem_137 h.aux_sym_189 h.2.choose_spec.2).2.1,
    (tendsto_nhds_lem_137 h.aux_sym_189 h.2.choose_spec.2).2.2.trans_lt h.2.choose_spec.1⟩
theorem eq_of_tendsto_eventually_lem_5 {z : ℕ → ℝ} {t : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), R.logDef_34 i ≤ z i) (ht : t < 2)
    (h : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) : R.AuxNs2477 z ∧ R.aux_decl_53 z = t := by
  refine ⟨⟨h0, (t + 2) / 2, by linarith, ?_⟩, aux_eq_lem_283 h⟩
  filter_upwards [h.eventually (gt_mem_nhds (show t < (t + 2) / 2 by linarith)), tendsto_filter_lem_9.eventually_gt_atTop 0]
    with i hi aux_sym_5952
  exact ((div_lt_iff₀ aux_sym_5952).1 hi).le

private theorem AuxNs408.eventually_filter_le_lem {u : auxDef_283} (h : R.AuxNs408 u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [hC, tendsto_filter_lem_9.eventually_ge_atTop 0] with i hi aux_sym_5952
  exact hi.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) aux_sym_5952))

theorem AuxNs408.tendsto_filter_lem_8 {u : ℕ → ℕ} (h : R.AuxNs408 (aux_sym_2745 u)) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.aux_decl_53 fun i => Real.log (u i))) ∧ 0 ≤ R.aux_decl_53 fun i => Real.log (u i) := by
  obtain ⟨C, aux_sym_9176, hC⟩ := h.eventually_filter_le_lem
  have hb : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) ≤ C * R.J i := by
    filter_upwards [hC, tendsto_filter_lem_9.eventually_ge_atTop 0] with i hi aux_sym_5952
    rcases (u i).eq_zero_or_pos with h0 | h0
    · simpa [h0] using mul_nonneg aux_sym_9176 aux_sym_5952
    · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
      simpa using hi
  have := tendsto_nhds_lem_137 (Eventually.of_forall fun i => Real.log_natCast_nonneg (u i)) hb
  exact ⟨this.1, this.2.1⟩
theorem AuxNs408.add {u v : auxDef_283} (h : R.AuxNs408 u) (h' : R.AuxNs408 v) : R.AuxNs408 (u + v) := by
  obtain ⟨C, aux_sym_9176, hC⟩ := h.eventually_filter_le_lem
  obtain ⟨D, hD0, hD⟩ := h'.eventually_filter_le_lem
  refine ⟨C + D + 1, ?_⟩
  filter_upwards [hC, hD, tendsto_filter_lem_9.eventually_ge_atTop 1] with i hu aux_sym_6589 aux_sym_5952
  have h₁ : Real.exp (C * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₂ : Real.exp (D * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₃ : 2 ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
  have h₄ := abs_add_le (u i : ℝ) (v i)
  rw [Pi.add_apply, Int.cast_add, add_mul, one_mul, Real.exp_add]
  nlinarith [Real.exp_pos ((C + D) * R.J i)]
theorem AuxNs408.mul {u v : auxDef_283} (h : R.AuxNs408 u) (h' : R.AuxNs408 v) : R.AuxNs408 (u * v) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := h'
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with i hu aux_sym_6589
  rw [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add]
  gcongr
theorem AuxNs408.aux_sym_191 {u : auxDef_283} (h : R.AuxNs408 u) : R.AuxNs408 (-u) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun i hi => by simpa using hi⟩
theorem aux_lem_2524 (c : ℤ) : R.AuxNs408 fun _ => c := by
  refine ⟨1, ?_⟩
  filter_upwards [tendsto_filter_lem_9.eventually_ge_atTop |(c : ℝ)|] with i hi
  rw [one_mul]
  linarith [Real.add_one_le_exp (R.J i)]

theorem aux_lem_31535 : R.AuxNs803 fun _ => 0 := isBigO_zero _ _
theorem AuxNs803.add {δ δ' : ℕ → ℝ} (h : R.AuxNs803 δ) (h' : R.AuxNs803 δ') : R.AuxNs803 fun i => δ i + δ' i := IsBigO.add h h'
theorem AuxNs803.aux_lem_188 {δ : ℕ → ℝ} (h : R.AuxNs803 δ) (c : ℝ) : R.AuxNs803 fun i => c * δ i := IsBigO.const_mul_left h c
theorem AuxNs803.aux_sym_39 {δ : σ → ℕ → ℝ} (h : ∀ α, R.AuxNs803 (δ α)) : R.AuxNs803 fun i => ∑ α, δ α i :=
  IsBigO.fun_sum fun α _ => h α
theorem AuxNs803.mono' {δ δ' : ℕ → ℝ} (h : R.AuxNs803 δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.AuxNs803 δ := by
  refine (IsBigO.of_norm_eventuallyLE ?_).trans h
  filter_upwards [h0, hle] with i a b
  exact (Real.norm_of_nonneg a).trans_le b
theorem AuxNs803.mono {δ δ' : ℕ → ℝ} (h : R.AuxNs803 δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i, δ i ≤ δ' i) : R.AuxNs803 δ :=
  h.mono' (Eventually.of_forall h0) (Eventually.of_forall hle)
theorem AuxNs803.congr' {δ δ' : ℕ → ℝ} (h : R.AuxNs803 δ) (e : ∀ᶠ i in (R.U : Filter ℕ), δ i = δ' i) : R.AuxNs803 δ' :=
  IsBigO.congr' h e EventuallyEq.rfl

theorem AuxNs2649.aux_sym_169 (Z : auxDef_6683) : R.AuxNs2649 Z Z := by simpa [AuxNs2649] using aux_lem_31535
theorem AuxNs2649.symm {Z Z'} (h : R.AuxNs2649 Z Z') : R.AuxNs2649 Z' Z := by simpa only [AuxNs2649, ne_comm] using h
theorem AuxNs2649.comp {Z Z' : σ → auxDef_6683} (h : ∀ α, R.AuxNs2649 (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.AuxNs2649 (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω :=
  (AuxNs803.aux_sym_39 h).mono (fun _ => measureReal_nonneg) fun i =>
    le_trans (measureReal_mono fun _ hω hc => hω (congrArg (f i) hc)) (sum_le_lem_54 (Z · i) (Z' · i))

theorem AuxNs2429.symm {Z Z' : σ → auxDef_6683} (h : R.AuxNs2429 Z Z') : R.AuxNs2429 Z' Z :=
  AuxNs803.congr' h (Eventually.of_forall fun _ => eq_of_measure_lem_4 _ _)
theorem aux_lem_31016 {Z Z' : σ → auxDef_6683} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (h : ∀ α, R.AuxNs2649 (Z α) (Z' α)) : R.AuxNs2429 Z Z' :=
  (AuxNs803.aux_sym_39 h).mono (fun _ => le_of_measure_lem_10 _ _) fun i =>
    (aux_le_lem_6903 (aux_sym_1256.Loc.aux_decl_151 (l · i)) (aux_sym_1256.Loc.aux_decl_151 (l' · i))).trans (sum_le_lem_54 (Z · i) (Z' · i))
theorem aux_lem_637 {Z : σ → auxDef_6683} (l : ∀ α i, Loc (Z α i)) (g : aux_sym_7646) : R.AuxNs2429 (fun α => g • Z α) Z := by
  refine aux_lem_31535.congr' (Eventually.of_forall fun i => ?_)
  have h := Measure.map_map (μ := aux_sym_7730) (measurable_lem_114 (l · i)) (measurable_lem_42 (g i)⁻¹)
  rw [aux_eq_lem_6480] at h
  rw [h]
  exact (eq_zero_of_measure_lem_2 _).symm

theorem AuxNs212.aux_lem_19118 {Z Z' : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.AuxNs2429 Z Z') : R.AuxNs212 Z' z :=
  ⟨l', h.2.1, (AuxNs803.add hl.symm h.2.2).mono (fun _ => le_of_measure_lem_10 _ _) fun _ => aux_le_lem_5041 _ _ _⟩
theorem AuxNs212.aux_lem_15678 {Z Z' : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (h' : R.AuxNs212 Z' z) : R.AuxNs2429 Z Z' :=
  (AuxNs803.add h.2.2 h'.2.2).mono (fun _ => le_of_measure_lem_10 _ _) fun _ =>
    (aux_le_lem_5041 _ _ _).trans_eq (congrArg _ (eq_of_measure_lem_4 _ _))
theorem AuxNs212.smul {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (g : aux_sym_7646) : R.AuxNs212 (fun α => g • Z α) z :=
  h.aux_lem_19118 (fun α i => (h.1 α i).aux_decl_574 (g i)) (aux_lem_637 h.1 g).symm

theorem AuxNs212.measure_of_measurable_lem_3 {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => F i fun α => Z α i ω) ((Measure.pi fun α => aux_decl_805 (z α i)).map (F i)) := by
  refine AuxNs803.mono h.2.2 (fun _ => le_of_measure_lem_10 _ _) fun i => ?_
  have := aux_le_lem_1140 (aux_sym_7730.map fun ω α => Z α i ω) (Measure.pi fun α => aux_decl_805 (z α i)) (F i)
  rwa [Measure.map_map Measurable.of_discrete (measurable_lem_114 (h.1 · i))] at this

theorem AuxNs212.comp {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (e : τ ↪ σ) : R.AuxNs212 (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), by
    simpa only [AuxNs4295.measure_eq_lem_5, Function.comp_apply] using h.measure_of_measurable_lem_3 fun _ x β => x (e β)⟩
theorem AuxNs212.aux_sym_10048 {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (α : σ) : R.AuxNs131 (Z α) (z α) :=
  h.comp ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩

theorem AuxNs131.aux_lem_16369 {Z z} (h : R.AuxNs131 Z z) : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map (Z i)) (aux_decl_805 (z i)) := by
  simpa only [AuxNs4295.measure_eq_lem_6] using AuxNs212.measure_of_measurable_lem_3 h fun _ x => x ()

theorem aux_lem_29109 {Z : auxDef_6683} {z} (l : ∀ i, Loc (Z i)) (hz : R.AuxNs2477 z)
    (h : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map (Z i)) (aux_decl_805 (z i))) : R.AuxNs131 Z z := by
  refine ⟨fun _ => l, fun _ => hz, h.mono (fun _ => le_of_measure_lem_10 _ _) fun i => ?_⟩
  have := aux_le_lem_1140 (aux_sym_7730.map (Z i)) (aux_decl_805 (z i)) fun x (_ : Unit) => x
  rwa [Measure.map_map Measurable.of_discrete (measurable_lem_45 (l i)), AuxNs4295.measure_eq_lem_16] at this

theorem AuxNs131.aux_sym_277 {Z z} (h : R.AuxNs131 Z z) : R.AuxNs1162 Z fun i => Real.exp (z i) := by
  refine h.aux_lem_16369.mono (fun _ => measureReal_nonneg) fun i => ?_
  have := aux_le_lem_4699 (aux_sym_7730.map (Z i)) (aux_decl_805 (z i)) {x | Real.exp (z i) < |(x : ℝ)|}
  rw [map_measureReal_apply (measurable_lem_45 (h.1 () i)) MeasurableSet.of_discrete, measureReal_def (aux_decl_805 _),
    AuxNs4295.exp_eq_zero_lem_12, ENNReal.toReal_zero, sub_zero] at this
  exact (le_abs_self _).trans this

theorem AuxNs212.aux_lem_13556 {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (α : σ) (e : τ → σ) (he : ∀ β, e β ≠ α) :
    R.AuxNs1655 (Z α) (Z ∘ e) := by
  have h₀ := h.measure_of_measurable_lem_3 fun _ x => (x α, fun β => x (e β))
  have h₁ := h.measure_of_measurable_lem_3 fun _ x => x α
  have h₂ := h.measure_of_measurable_lem_3 fun _ x β => x (e β)
  refine (h₀.add (h₁.add h₂)).mono (fun _ => le_of_measure_lem_10 _ _) fun i => (aux_le_lem_5041 _ _ _).trans (add_le_add le_rfl ?_)
  rw [AuxNs4295.measure_prod_lem _ α e he, eq_of_measure_lem_4]
  exact prod_le_of_measure_lem _ _ _ _
theorem AuxNs1655.comp {Z : auxDef_6683} {V : σ → auxDef_6683} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i)) (h : R.AuxNs1655 Z V)
    (f : τ → ℕ → (σ → ℤ) → ℤ) : R.AuxNs1655 Z fun β i ω => f β i fun α => V α i ω := by
  refine AuxNs803.mono h (fun _ => le_of_measure_lem_10 _ _) fun i => ?_
  have := aux_le_lem_1140 (aux_sym_7730.map fun ω => (Z i ω, fun α => V α i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map fun ω α => V α i ω))
    (Prod.map id fun x β => f β i x)
  rwa [Measure.map_map Measurable.of_discrete ((measurable_lem_45 (l i)).prodMk (measurable_lem_114 (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_lem_114 (l' · i))] at this
theorem aux_lem_14241 {Z : auxDef_6683} {V : σ → auxDef_6683} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : ∀ i, ProbabilityTheory.IndepFun (Z i) (fun ω α => V α i ω) aux_sym_7730) : R.AuxNs1655 Z V := by
  refine aux_lem_31535.congr' (Eventually.of_forall fun i => ?_)
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (measurable_lem_45 (l i)).aemeasurable
    (measurable_lem_114 (l' · i)).aemeasurable).1 (h i), eq_zero_of_measure_lem_2]
theorem AuxNs212.option {V : σ → auxDef_6683} {v} (h : R.AuxNs212 V v) {Z z} (aux_sym_5944 : R.AuxNs131 Z z) (hi : R.AuxNs1655 Z V) :
    R.AuxNs212 (fun o : Option σ => o.elim Z V) fun o => o.elim z v := by
  refine ⟨?_, ?_, (AuxNs803.add hi (aux_sym_5944.aux_lem_16369.add h.2.2)).mono (fun _ => le_of_measure_lem_10 _ _) fun i => ?_⟩
  · rintro (_ | α)
    exacts [aux_sym_5944.1 (), h.1 α]
  · rintro (_ | α)
    exacts [aux_sym_5944.2.1 (), h.2.1 α]
  have h₁ := aux_le_lem_1140 (aux_sym_7730.map fun ω => (Z i ω, fun α => V α i ω))
    ((aux_decl_805 (z i)).prod (Measure.pi fun α => aux_decl_805 (v α i))) fun c (o : Option σ) => o.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete ((measurable_lem_45 (aux_sym_5944.1 () i)).prodMk (measurable_lem_114 (h.1 · i))),
    AuxNs4295.measure_option_lem] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((aux_le_lem_5041 _ _ _).trans (add_le_add le_rfl (prod_le_of_measure_lem _ _ _ _))))
  congr 2
  · funext ω o
    cases o <;> rfl
  · funext o
    cases o <;> rfl

theorem aux_exists_lem_200 {Z Z' : σ → auxDef_6683} (h : ∀ α i, Loc (Z α i)) (h' : ∀ α i, Loc (Z' α i))
    (hl : R.AuxNs2429 Z Z') : ∃ g : aux_sym_7646, ∀ α, R.AuxNs2649 (g • Z α) (Z' α) := by
  choose g hg using fun i => le_of_measurable_lem_5 (aux_sym_1256.Loc.aux_decl_151 (h · i)) (aux_sym_1256.Loc.aux_decl_151 (h' · i))
  refine ⟨g, fun α => AuxNs803.mono hl (fun _ => measureReal_nonneg) fun i => le_trans ?_ (hg i)⟩
  exact measureReal_mono fun ω hω hc => hω (congrFun hc α)

private theorem measure_eq_lem_14 {Z : σ → auxDef_6683} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.AuxNs2477 (w β)) :
    ∃ W : τ → auxDef_6683, R.AuxNs212 W w ∧ (∀ i, aux_sym_7730.map (fun ω β => W β i ω) = Measure.pi fun β => aux_decl_805 (w β i)) ∧
      ∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) aux_sym_7730 := by
  choose W hl h_step_25479 hi using fun i => aux_lem_2491 (aux_sym_1256.Loc.aux_decl_151 (h · i)) (w · i)
  refine ⟨fun β i => W i β, ⟨fun β i => hl i β, hw, ?_⟩, h_step_25479, hi⟩
  simpa only [h_step_25479, eq_zero_of_measure_lem_2] using aux_lem_31535

theorem aux_sym_2695 {Z : σ → auxDef_6683} (h : ∀ α i, Loc (Z α i)) {w : ℕ → ℝ} (hw : R.AuxNs2477 w) :
    ∃ W : auxDef_6683, R.AuxNs131 W w ∧ ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω α => Z α i ω) aux_sym_7730 := by
  obtain ⟨W, hW, -, hi⟩ := measure_eq_lem_14 h (w := fun _ : Unit => w) fun _ => hw
  exact ⟨W (), hW.aux_sym_10048 (), fun i => (hi i).comp (measurable_pi_apply ()) measurable_id⟩
theorem aux_exists_lem_49 {Z : σ → auxDef_6683} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.AuxNs2477 (w β)) :
    ∃ W : τ → auxDef_6683, R.AuxNs212 W w ∧
      (∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) aux_sym_7730) ∧
      ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ) (y : ρ → ℕ → ℝ),
        R.AuxNs212 (fun γ i ω => f γ i fun α => Z α i ω) y →
        R.AuxNs212 (Sum.elim (fun γ i ω => f γ i fun α => Z α i ω) W) (Sum.elim y w) := by
  obtain ⟨W, hW, h_step_25479, hi⟩ := measure_eq_lem_14 h hw
  refine ⟨W, hW, hi, fun {ρ} _ f y hY => ⟨?_, ?_, hY.2.2.mono (fun _ => le_of_measure_lem_10 _ _) fun i => ?_⟩⟩
  · rintro (γ | β)
    exacts [hY.1 γ, hW.1 β]
  · rintro (γ | β)
    exacts [hY.2.1 γ, hw β]
  have aux_sym_1612 := measurable_lem_114 (hY.1 · i)
  have aux_sym_5687 := measurable_lem_114 (hW.1 · i)
  have hind : ProbabilityTheory.IndepFun (fun ω γ => f γ i fun α => Z α i ω) (fun ω β => W β i ω) aux_sym_7730 :=
    (hi i).symm.comp (φ := fun x γ => f γ i x) Measurable.of_discrete measurable_id
  have h₁ := aux_le_lem_1140 (aux_sym_7730.map fun ω => (fun γ => f γ i fun α => Z α i ω, fun β => W β i ω))
    ((Measure.pi fun γ => aux_decl_805 (y γ i)).prod (Measure.pi fun β => aux_decl_805 (w β i))) fun c => Sum.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete (aux_sym_1612.prodMk aux_sym_5687), AuxNs4295.measure_prod_eq_lem_3,
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map aux_sym_1612.aemeasurable aux_sym_5687.aemeasurable).1 hind, h_step_25479] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((prod_le_of_measure_lem _ _ _ _).trans_eq (by rw [eq_zero_of_measure_lem_2, add_zero])))
  congr 2
  · funext ω s
    cases s <;> rfl
  · funext s
    cases s <;> rfl

private def subgroupFinsetDef_4 (I : Finset aux_sym_247) : Subgroup aux_sym_4202 where
  carrier := {k | ∀ ω, ∀ m ∈ I, k.1 ω m = ω m}
  one_mem' _ _ _ := rfl
  mul_mem' {_ k'} hk hk' ω m hm := (hk (k'.1 ω) m hm).trans (hk' ω m hm)
  inv_mem' {k} hk ω m hm := (hk (k.1.symm ω) m hm).symm.trans (congrFun (k.1.apply_symm_apply ω) m)

theorem AuxNs4920.aux_lem_20 {ι : Type} {H : ι → Set aux_sym_7646} (h : AuxNs4920 H) (a : ι) :
    ∃ K : Subgroup aux_sym_7646, (K : Set aux_sym_7646) = H a := by
  obtain ⟨g, I, -, hH⟩ := h
  refine ⟨(Subgroup.pi Set.univ fun i => subgroupFinsetDef_4 (I a i)).comap (MulAut.conj g⁻¹).toMonoidHom, ?_⟩
  rw [hH]
  ext k
  simp only [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ, forall_const, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]
  rfl
end AuxNs6363

end aux_sym_4249.AuxNs1028
