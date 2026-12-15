module

public import Proofs.ConvexMeasure.ConvexMeasureCellsNsConvexMeasureCentral

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureCellsNs
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_eq_of_tendsto_lem_2 (x : FilteredRingGrading L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, u n < a) (lim : Tendsto u atTop (𝓝 a)) :
    ⨅ n, x.step (u n) = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun n => x.anti (lt n).le)
  obtain ⟨n, hn⟩ := (lim.eventually_const_lt hb).exists
  exact iInf_le_of_le n (x.anti hn.le)

theorem convex_measure_mem_of_tendsto_lem (x : FilteredRingGrading L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, a < u n) (lim : Tendsto u atTop (𝓝 a)) :
    ⨆ n, x.step (u n) = ⨆ b ∈ Ioi a, x.step b := by
  refine le_antisymm (iSup_le fun n => le_iSup₂_of_le (u n) (lt n) le_rfl) (iSup₂_le fun b hb => ?_)
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hb).exists
  exact le_iSup_of_le n (x.anti hn.le)

theorem convex_measure_lt_lem_298 (x : FilteredRingGrading L) (a : ℝ) : ⨅ q : {q : ℚ // (q : ℝ) < a}, x.step q.1 = x.step a := by
  refine le_antisymm (x.left a ▸ le_iInf₂ fun b hb => ?_) (le_iInf fun q => x.anti q.2.le)
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show b < a from hb)
  exact iInf_le_of_le ⟨q, h₂⟩ (x.anti h₁.le)

theorem convex_measure_eq_lem_1774 (x : FilteredRingGrading L) : ⨅ n : ℕ, x.step n = ⊥ := by
  refine le_bot_iff.1 (x.bot ▸ le_iInf fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge a
  exact iInf_le_of_le n (x.anti hn)

theorem convex_measure_eq_lem_1496 (x : FilteredRingGrading L) : ⨆ n : ℕ, x.step (-n) = ⊤ := by
  refine top_le_iff.1 (x.top ▸ iSup_le fun a => ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact le_iSup_of_le n (x.anti (neg_le.1 hn))

theorem convex_measure_mem_lem_470 {K : Sublattice L} (closed : ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (K : Set L) ⊆ K) {x x' : FilteredRingGrading L} (h : FilteredRingGrading.ConvexMeasureShiftNs x x')
    (hx : ∀ a, x.step a ∈ K) (hx' : ∀ a, x'.step a ∈ K) (polynomial_rings_prop_lem_2038 : ∀ S ∈ K, FilteredRingGrading.ConvexMeasureShiftNs2 x x' S) (a : ℝ) :
    x.step a ∈ convexMeasureDef_30 K := by
  have dense : Dense {t | 0 < x.schemes_curves_eq_lem_2 {b | id b = t}}ᶜ :=
    (Measure.countable_meas_level_set_pos measurable_id).dense_compl ℝ
  obtain ⟨u, mono, mem, lim⟩ := dense.exists_seq_strictMono_tendsto a
  rw [← convex_measure_eq_of_tendsto_lem_2 x (fun n => (mem n).1) lim]
  refine convex_measure_mem_lem_320 closed (fun n => ?_) fun _ _ l => x.anti (mono.monotone l)
  have null : x.schemes_curves_eq_lem_2 {u n} = 0 := by simpa using (mem n).2
  exact ⟨_, hx _, hx' _, h.convex_measure_prop_lem_14 null, fun S hS => (h.convex_measure_iff_lem_22 S).1 (polynomial_rings_prop_lem_2038 S hS) _ null⟩

section Cells
variable {Ω : Type*} [MeasurableSpace Ω] (C : ConvexMeasureNs992 Ω L)

theorem convex_measure_eq_of_measurable_lem_30 {ι : Type*} [Countable ι] [Nonempty ι] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) : C.cell (⋂ i, E i) = ⨅ i, C.cell (E i) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  rw [← he.iInter_comp, C.measurable_eq_lem_28 fun n => hE _, ← he.iInf_comp]

theorem measurable_eq_zero_lem {E : Set Ω} (hE : MeasurableSet E) (h : C.cell E = ⊥) : C.ν E = 0 :=
  (measureReal_eq_zero_iff).1 (by rw [← C.measurable_eq_fld_4 E hE, h, CoreArithmeticExtendNs4.val_bot])

theorem convex_measure_eq_of_measurable_lem_6 {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : IsCompl (C.cell E) (C.cell F)) : C.cell F = C.cell Eᶜ := by
  have h₁ : C.ν (E ∩ F) = 0 := measurable_eq_zero_lem C (hE.inter hF) (by rw [C.measurable_eq_fld E F hE hF, h.inf_eq_bot])
  have h₂ : C.ν (E ∪ F)ᶜ = 0 := measurable_eq_zero_lem C (hE.union hF).compl (by
    have c := C.measurable_eq_lem_244 (hE.union hF)
    rw [C.measurable_eq_fld_2 E F hE hF, h.sup_eq_top] at c
    exact eq_bot_of_top_isCompl c)
  refine (C.convex_measure_le_of_measurable_lem_48 hF hE.compl ?_).antisymm (C.convex_measure_le_of_measurable_lem_48 hE.compl hF ?_)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₁] with ω hω hF hE using hω ⟨hE, hF⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₂] with ω hω hE using (not_not.1 hω).resolve_left hE

theorem abs_le_of_measurable_lem (x : FilteredRingGrading L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ g : Ω → EReal, Measurable g ∧ ∀ a : ℝ, C.cell {ω | a ≤ g ω} = x.step a := by
  classical
  choose E measurable_exp_eq_of_cont_lem_2 cell using hx
  refine ⟨fun ω => ⨅ q : ℚ, if ω ∈ E q then ⊤ else ((q : ℝ) : EReal),
    .iInf fun q => .ite (measurable_exp_eq_of_cont_lem_2 q) measurable_const measurable_const, fun a => ?_⟩
  have : Nonempty {q : ℚ // (q : ℝ) < a} := (exists_rat_lt a).elim fun q hq => ⟨⟨q, hq⟩⟩
  rw [← convex_measure_lt_lem_298]
  simp only [← cell]
  rw [← convex_measure_eq_of_measurable_lem_30 C fun q : {q : ℚ // (q : ℝ) < a} => measurable_exp_eq_of_cont_lem_2 q.1]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, le_iInf_iff, mem_iInter, Subtype.forall]
  refine forall_congr' fun q => ?_
  by_cases hq : ω ∈ E q <;> simp [hq]

theorem schemes_curves_exists_of_scheme_lem_6 (x : FilteredRingGrading L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ f : Ω → ℝ, Measurable f ∧ ∀ a, C.cell {ω | a ≤ f ω} = x.step a := by
  obtain ⟨g, measurable_exp_eq_of_cont_lem_2, cell⟩ := abs_le_of_measurable_lem C x hx
  have h_step_hyp_34236 : ∀ a : ℝ, MeasurableSet {ω | a ≤ g ω} := fun a => measurableSet_le measurable_const measurable_exp_eq_of_cont_lem_2
  have high : C.ν (⋂ n : ℕ, {ω | ((n : ℝ) : EReal) ≤ g ω}) = 0 :=
    measurable_eq_zero_lem C (.iInter fun n => h_step_hyp_34236 n) (by
      simp only [C.measurable_eq_lem_28 fun n : ℕ => h_step_hyp_34236 n, cell, convex_measure_eq_lem_1774])
  have low : C.ν (⋃ n : ℕ, {ω | ((-n : ℝ) : EReal) ≤ g ω})ᶜ = 0 :=
    measurable_eq_zero_lem C (MeasurableSet.iUnion fun n : ℕ => h_step_hyp_34236 (-n)).compl (by
      have c := C.measurable_eq_lem_244 (MeasurableSet.iUnion fun n : ℕ => h_step_hyp_34236 (-n))
      simp only [C.measurable_eq_lem_168 fun n : ℕ => h_step_hyp_34236 (-n), cell, convex_measure_eq_lem_1496] at c
      exact eq_bot_of_top_isCompl c)
  have real : ∀ᵐ ω ∂C.ν, ((g ω).toReal : EReal) = g ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 high, measure_eq_zero_iff_ae_notMem.1 low] with ω h₁ h₂
    refine EReal.coe_toReal (fun e => h₁ (mem_iInter.2 fun n => le_top.trans e.ge)) fun e => ?_
    obtain ⟨n, hn⟩ := mem_iUnion.1 (not_not.1 h₂)
    exact EReal.coe_ne_bot _ (le_bot_iff.1 (hn.trans e.le))
  refine ⟨fun ω => (g ω).toReal, measurable_exp_eq_of_cont_lem_2.ereal_toReal, fun a => ?_⟩
  have h_measurable_hyp_108 : MeasurableSet {ω | a ≤ (g ω).toReal} := measurableSet_le measurable_const measurable_exp_eq_of_cont_lem_2.ereal_toReal
  rw [← cell]
  refine (C.convex_measure_le_of_measurable_lem_48 h_measurable_hyp_108 (h_step_hyp_34236 a) ?_).antisymm (C.convex_measure_le_of_measurable_lem_48 (h_step_hyp_34236 a) h_measurable_hyp_108 ?_)
  · filter_upwards [real] with ω hω h using (EReal.coe_le_coe_iff.2 h).trans hω.le
  · filter_upwards [real] with ω hω h using EReal.coe_le_coe_iff.1 (le_trans h hω.ge)

theorem abs_le_of_measurable_lem_8 {x x' : FilteredRingGrading L} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') (hx' : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x'.step a)
    {f : Ω → ℝ} (measurable_exp_eq_of_cont_lem_2 : Measurable f) (cell : ∀ a, C.cell {ω | a ≤ f ω} = x.step a) (a : ℝ) :
    C.cell {ω | a ≤ -f ω} = x'.step a := by
  obtain ⟨E, hE, e⟩ := hx' a
  obtain ⟨u, -, lt, lim⟩ := exists_seq_strictAnti_tendsto (-a)
  have h_step_hyp_34236 : ∀ n, MeasurableSet {ω | u n ≤ f ω} := fun n => measurableSet_le measurable_const measurable_exp_eq_of_cont_lem_2
  have compl := (h.symm.convex_measure_mem_lem_280 a).symm
  rw [← convex_measure_mem_of_tendsto_lem x lt lim, ← e] at compl
  simp only [← cell] at compl
  rw [← C.measurable_eq_lem_168 h_step_hyp_34236] at compl
  rw [← e, convex_measure_eq_of_measurable_lem_6 C (.iUnion h_step_hyp_34236) hE compl]
  congr 1
  ext ω
  simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, not_le, le_neg]
  exact ⟨fun l n => l.trans_lt (lt n), fun l => ge_of_tendsto' lim fun n => (l n).le⟩
end Cells

theorem convex_measure_eq_lem_7418 {J : Type} {x x' : J → FilteredRingGrading L} (h : FilteredRingGrading.ConvexMeasureNs1104 x x') :
    ∃ C : ConvexMeasureNs992 (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧ C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, FilteredRingGrading.ConvexMeasureShiftNs2 (x j) (x' j) S) → C.ConvexMeasureShiftNs2 S := by
  have polynomial_rings_ne_zero_of_matrix_abs_lem := fun j => (h.matrix_linear_eq_lem_3368 j).abs_subset_lem_22
  let K : Sublattice L :=
    { carrier := {S | ∀ j, FilteredRingGrading.ConvexMeasureShiftNs2 (x j) (x' j) S}
      supClosed' := fun _ hS _ hT j => (polynomial_rings_ne_zero_of_matrix_abs_lem j).2.2.1 (hS j) (hT j)
      infClosed' := fun _ hS _ hT j => (polynomial_rings_ne_zero_of_matrix_abs_lem j).2.2.2.1 (hS j) (hT j) }
  have closed : ConvexMeasureNs2062.core_arithmetic_eq_lem_154 (K : Set L) ⊆ K := fun S hS j =>
    (polynomial_rings_ne_zero_of_matrix_abs_lem j).2.2.2.2 fun ε hε => (hS ε hε).imp fun _ hT => ⟨hT.1 j, hT.2⟩
  have mem : ∀ j a, (x j).step a ∈ K := fun j a i => (h.polynomial_rings_prop_lem_2038 i j).1 a
  have mem' : ∀ j a, (x' j).step a ∈ K := fun j a i => (h.polynomial_rings_prop_lem_2038 i j).2 a
  obtain ⟨Ω, _, C, cells, cut⟩ := ConvexMeasureNs248 (K := K) (fun j => (polynomial_rings_ne_zero_of_matrix_abs_lem j).1) (fun j => (polynomial_rings_ne_zero_of_matrix_abs_lem j).2.1) closed
  have step := fun j a => cells _ (convex_measure_mem_lem_470 closed (h.matrix_linear_eq_lem_3368 j) (mem j) (mem' j) (fun _ hS => hS j) a)
  have abs_le_lem_2412 := fun j a =>
    cells _ (convex_measure_mem_lem_470 closed (h.matrix_linear_eq_lem_3368 j).symm (mem' j) (mem j) (fun _ hS => (hS j).symm) a)
  choose f measurable_exp_eq_of_cont_lem_2 cell using fun j => schemes_curves_exists_of_scheme_lem_6 C (x j) (step j)
  exact ⟨C.tensorLiouvilleDef_10 (fun ω j => f j ω) (Measurable.of_eval measurable_exp_eq_of_cont_lem_2),
    fun j a => ⟨cell j a, abs_le_of_measurable_lem_8 C (h.matrix_linear_eq_lem_3368 j) (abs_le_lem_2412 j) (measurable_exp_eq_of_cont_lem_2 j) (cell j) a⟩,
    fun S hS E hE => cut S hS _ (Measurable.of_eval measurable_exp_eq_of_cont_lem_2 hE)⟩

end PlacedTensorLiouville.ConvexMeasureCellsNs
