module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure712Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 ConvexMeasureNs2062 FilteredRingGrading

private theorem convex_measure_iff_lem_288 {a : ℝ} : (∀ n : ℕ, a ≤ 1 / ((n : ℝ) + 1)) ↔ a ≤ 0 := by
  refine ⟨fun h => le_of_not_gt fun ha => ?_, fun h n => h.trans Nat.one_div_pos_of_nat.le⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt ha
  linarith [h N]

private theorem convex_measure_le_lem_3620 {u v c : ℝ} (h : c < u + v) :
    ∃ a b : ℚ, (a : ℝ) ≤ u ∧ (b : ℝ) ≤ v ∧ c < a + b := by
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show u - (u + v - c) / 2 < u by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show v - (u + v - c) / 2 < v by linarith)
  exact ⟨a, b, ha'.le, hb'.le, by linarith⟩

private theorem convex_measure_eq_lem_2330 {L : Type*} [CoreArithmeticExtendNs4 L] (x y : FilteredRingGrading L) (a b : ℝ) :
    (complex_analytic_eq_lem_698 x y).real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b) = val (x.step a ⊔ y.step b) := by
  have e := measureReal_union_add_inter (μ := complex_analytic_eq_lem_698 x y) (s := Ici a ×ˢ univ)
    (MeasurableSet.univ.prod (measurableSet_Ici (a := b)))
  rw [prod_inter_prod, inter_univ, univ_inter, tendsto_eq_lem_66, convex_measure_eq_lem_1912, measurable_eq_lem_130] at e
  linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (x.step a) (y.step b)]

private theorem convex_measure_le_lem_4140 {L : Type*} [CoreArithmeticExtendNs4 L] (a b c : L) : rel (a ⊓ b) c + rel a (c ⊔ b) ≤ rel a c := by
  have m := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (a ⊓ b) (a ⊓ c)
  have le : a ⊓ b ⊔ a ⊓ c ≤ a ⊓ (c ⊔ b) :=
    sup_le (inf_le_inf_left _ le_sup_right) (inf_le_inf_left _ le_sup_left)
  rw [← inf_inf_distrib_left] at m
  simp only [ConvexMeasureNs2062.rel, inf_assoc]
  linarith [ConvexMeasureNs2062.convex_measure_le_lem_2072 le]

theorem convex_measure_le_of_measurable_lem_12 {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℕ → Set X} (anti : Antitone C) (measurable_exp_eq_of_cont_lem_2 : ∀ n, MeasurableSet (C n)) {D : Set X}
    (h : ∀ n, ν.real D ≤ μ.real (C n)) : ν.real D ≤ μ.real (⋂ n, C n) :=
  ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (measurable_exp_eq_of_cont_lem_2 n).nullMeasurableSet) anti
        ⟨0, measure_ne_top μ _⟩)) h

theorem convex_measure_le_of_measurable_lem_38 {X J : Type*} [MeasurableSpace X] [Countable J] {μ : Measure X}
    [IsFiniteMeasure μ] {A : J → Set X} {c : ℝ} (h : ∀ s : Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop fun _ _ h => biUnion_subset_biUnion_left h)) h

theorem convex_measure_eq_lem_4790 {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst : μ.map Prod.fst = ν.map Prod.fst) (snd : μ.map Prod.snd = ν.map Prod.snd)
    (hi : ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs : ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')) : μ = ν := by
  have m1 (a : ℝ) : μ.real (Ici a ×ˢ univ) = ν.real (Ici a ×ˢ univ) := by
    rw [prod_univ, ← map_measureReal_apply measurable_fst measurableSet_Ici, fst,
      map_measureReal_apply measurable_fst measurableSet_Ici]
  have log_sum_prod_exists_lem (b : ℝ) : μ.real (univ ×ˢ Ici b) = ν.real (univ ×ˢ Ici b) := by
    rw [univ_prod, ← map_measureReal_apply measurable_snd measurableSet_Ici, snd,
      map_measureReal_apply measurable_snd measurableSet_Ici]
  have sh (a : ℝ) {m n : ℕ} (hmn : m ≤ n) : Ici (a - 1 / ((n : ℝ) + 1)) ⊆ Ici (a - 1 / ((m : ℝ) + 1)) :=
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  have low (a : ℝ) (n : ℕ) : Ici a ⊆ Ioi (a - 1 / ((n : ℝ) + 1)) :=
    Ici_subset_Ioi.2 (sub_lt_self a Nat.one_div_pos_of_nat)
  refine FilteredRingGrading.convex_measure_eq_lem_4226 fun c c' => le_antisymm ?_ ?_
  · have U : ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
      convert convex_measure_le_of_measurable_lem_12 (μ := μ)
        (C := fun n : ℕ => Ici (c - 1 / ((n : ℝ) + 1)) ×ˢ univ ∪ univ ×ˢ Ici (c' - 1 / ((n : ℝ) + 1)))
        (fun m n hmn => union_subset_union (prod_mono (sh c hmn) subset_rfl) (prod_mono subset_rfl (sh c' hmn)))
        (fun n => (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici))
        fun n => (measureReal_mono (union_subset_union (prod_mono (low c n) subset_rfl)
          (prod_mono subset_rfl (low c' n)))).trans (hs _ _) using 2
      ext p
      simp_rw [mem_iInter, mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and, sub_le_iff_le_add,
        ← sub_le_iff_le_add', ← min_le_iff, convex_measure_iff_lem_288, min_le_iff, sub_nonpos]
    have hB : MeasurableSet (univ ×ˢ Ici c' : Set (ℝ × ℝ)) := MeasurableSet.univ.prod measurableSet_Ici
    have h_step_hyp_23602 := measureReal_union_add_inter (μ := μ) (s := Ici c ×ˢ univ) hB
    have h_step_hyp_30360 := measureReal_union_add_inter (μ := ν) (s := Ici c ×ˢ univ) hB
    rw [prod_inter_prod, inter_univ, univ_inter] at h_step_hyp_23602 h_step_hyp_30360
    linarith [m1 c, log_sum_prod_exists_lem c']
  · convert convex_measure_le_of_measurable_lem_12 (μ := μ)
      (C := fun n : ℕ => Ici (c - 1 / ((n : ℝ) + 1)) ×ˢ Ici (c' - 1 / ((n : ℝ) + 1)))
      (fun m n hmn => prod_mono (sh c hmn) (sh c' hmn)) (fun n => measurableSet_Ici.prod measurableSet_Ici)
      fun n => (measureReal_mono (prod_mono (low c n) (low c' n))).trans (hi _ _) using 2
    ext p
    simp_rw [mem_iInter, mem_prod, mem_Ici, forall_and, sub_le_iff_le_add, ← sub_le_iff_le_add',
      convex_measure_iff_lem_288, sub_nonpos]

structure ConvexMeasureNs778 {L : Type*} [CoreArithmeticExtendNs4 L] (𝒜 ℬ : Sublattice L) : Prop where
  bot : ⊥ ∈ 𝒜
  top : ⊤ ∈ 𝒜
  bot' : ⊥ ∈ ℬ
  top' : ⊤ ∈ ℬ
  mul : ∀ U ∈ 𝒜, ∀ V ∈ ℬ, val (U ⊓ V) = val U * val V

namespace ConvexMeasureNs778
variable {L : Type*} [CoreArithmeticExtendNs4 L] {𝒜 ℬ : Sublattice L} (h : ConvexMeasureNs778 𝒜 ℬ)
include h

theorem convex_measure_le_lem_2 {U U' V : L} (hU : U ∈ 𝒜) (hU' : U' ∈ 𝒜) (hV : V ∈ ℬ) : (U ⊔ U') ⊓ V ≤ U ⊓ V ⊔ U' ⊓ V := by
  refine (ConvexMeasureNs2062.convex_measure_le_lem_460 (sup_le (inf_le_inf_right _ le_sup_left)
      (inf_le_inf_right _ le_sup_right)) ?_).ge
  have m1 := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (U ⊓ V) (U' ⊓ V)
  have log_sum_prod_exists_lem := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 U U'
  rw [← inf_inf_distrib_right, h.mul _ (𝒜.inf_mem hU hU') _ hV, h.mul _ hU _ hV, h.mul _ hU' _
      hV] at m1
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV]
  linear_combination val V * log_sum_prod_exists_lem - m1

variable {y y' z z' : FilteredRingGrading L} (hy : ∀ a, y.step a ∈ 𝒜) (hz : ∀ a, z.step a ∈ ℬ)
include hy hz

theorem convex_measure_le_lem_822 : complex_analytic_eq_lem_698 y z = y.schemes_curves_eq_lem_2.prod z.schemes_curves_eq_lem_2 :=
  convex_measure_eq_lem_4326 y z (μ := y.schemes_curves_eq_lem_2.prod z.schemes_curves_eq_lem_2) fun a b => by
    rw [measureReal_prod_prod, convex_measure_eq_lem_1800, convex_measure_eq_lem_1800, h.mul _ (hy a) _ (hz b)]

variable (hy' : ∀ a, y'.step a ∈ 𝒜) (hz' : ∀ a, z'.step a ∈ ℬ)
include hy' hz'

theorem convex_measure_le_lem_3274 {J : Type*} (s : Finset J) {U V : J → L} {A B : J → Set (ℝ × ℝ)} (hU : ∀ j, WittSubspaceNs8 y y' (U j) (A j))
    (hV : ∀ j, WittSubspaceNs8 z z' (V j) (B j)) {W : L} (hW : ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ LinearRecurrenceNs96 LinearRecurrenceNs162 : L}
    {A₀ IsAbsLtPred38 MatrixLinearNs540 : Set (ℝ × ℝ)} (h₀ : WittSubspaceNs8 y y' U₀ A₀) (hp : WittSubspaceNs8 z z' LinearRecurrenceNs96 IsAbsLtPred38) (hm : WittSubspaceNs8 z z' LinearRecurrenceNs162 MatrixLinearNs540)
    (h_step_hyp_49882 : U₀ ⊓ LinearRecurrenceNs96 ≤ W) :
    ((complex_analytic_eq_lem_698 y y').prod (complex_analytic_eq_lem_698 z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (IsAbsLtPred38 \ MatrixLinearNs540)) ≤
      rel (W ⊓ LinearRecurrenceNs96) LinearRecurrenceNs162 := by
  classical
  induction s using Finset.induction_on generalizing U₀ LinearRecurrenceNs96 LinearRecurrenceNs162 A₀ IsAbsLtPred38 MatrixLinearNs540 with
  | empty =>
    have hU₀ := h₀.convex_measure_mem_lem_12 h.bot h.top hy hy'
    have d : (complex_analytic_eq_lem_698 z z').real (IsAbsLtPred38 \ MatrixLinearNs540) = val LinearRecurrenceNs96 - val (LinearRecurrenceNs96 ⊓ LinearRecurrenceNs162) := by
      rw [hp.matrix_linear_eq_lem_226, (hp.convex_measure_prop_lem_8 hm).matrix_linear_eq_lem_226]
      linarith [measureReal_inter_add_sdiff (μ := complex_analytic_eq_lem_698 z z') (s := IsAbsLtPred38) hm.measurable_eq_lem]
    have r := ConvexMeasureNs2062.convex_measure_le_lem_2076 (le_inf h_step_hyp_49882 inf_le_right : U₀ ⊓ LinearRecurrenceNs96 ≤ W ⊓ LinearRecurrenceNs96) LinearRecurrenceNs162
    rw [ConvexMeasureNs2062.rel, inf_assoc, h.mul _ hU₀ _ (hp.convex_measure_mem_lem_12 h.bot' h.top' hz hz'),
      h.mul _ hU₀ _ ((hp.convex_measure_prop_lem_8 hm).convex_measure_mem_lem_12 h.bot' h.top' hz hz')] at r
    rw [show (⋃ j ∈ (∅ : Finset J), A j ×ˢ B j) = ∅ by simp, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod, d, ← h₀.matrix_linear_eq_lem_226, mul_sub]
    exact r
  | insert k s hk ih =>
    have hs : ∀ j ∈ s, U j ⊓ V j ≤ W := fun j hj => hW j (Finset.mem_insert_of_mem hj)
    have core_arithmetic_le_lem_4728 := ih (hW := hs) (h₀ := h₀.abs_eq_lem_14 (hU k)) (hp := hp.convex_measure_prop_lem_8 (hV k)) (hm := hm)
      (h_step_hyp_49882 := (h.convex_measure_le_lem_2 (h₀.convex_measure_mem_lem_12 h.bot h.top hy hy') ((hU k).convex_measure_mem_lem_12 h.bot h.top hy hy')
        ((hp.convex_measure_prop_lem_8 (hV k)).convex_measure_mem_lem_12 h.bot' h.top' hz hz')).trans (sup_le
            ((inf_le_inf_left _ inf_le_left).trans h_step_hyp_49882)
        ((inf_le_inf_left _ inf_le_right).trans (hW k (Finset.mem_insert_self k s)))))
    have core_arithmetic_le_lem_2850 := ih (hW := hs) (h₀ := h₀) (hp := hp) (hm := hm.abs_eq_lem_14 (hV k)) (h_step_hyp_49882 := h_step_hyp_49882)
    rw [← inf_assoc] at core_arithmetic_le_lem_4728
    refine le_of_eq_of_le (measureReal_inter_add_sdiff (t := univ ×ˢ B k)
      (MeasurableSet.univ.prod (hV k).measurable_eq_lem) (measure_ne_top _ _)).symm
      ((add_le_add (le_of_eq_of_le ?_ core_arithmetic_le_lem_4728) (le_of_eq_of_le ?_ core_arithmetic_le_lem_2850)).trans (convex_measure_le_lem_4140 _ _ _))
    all_goals
      congr 1
      ext ⟨u, v⟩
      simp
      tauto

theorem convex_measure_le_lem_2038 {J : Type*} [Countable J] (p q : J → IsCoreArithmeticExistsPred8) {W : L}
    (hW : ∀ j, IsMatrixCoeffMatrixEqZeroPred y y' (p j) ⊓ IsMatrixCoeffMatrixEqZeroPred z z' (q j) ≤ W) :
    ((complex_analytic_eq_lem_698 y y').prod (complex_analytic_eq_lem_698 z z')).real (⋃ j, convexMeasureDef_116 (p j) ×ˢ convexMeasureDef_116 (q j)) ≤ val W := by
  refine convex_measure_le_of_measurable_lem_38 fun s => ?_
  have := h.convex_measure_le_lem_3274 hy hz hy' hz' s (A := fun j => convexMeasureDef_116 (p j)) (B := fun j => convexMeasureDef_116 (q j))
    (hU := fun j => WittSubspaceNs8.convex_measure_eq_lem_5710 (p j)) (hV := fun j => WittSubspaceNs8.convex_measure_eq_lem_5710 (q j))
        (hW := fun j _ => hW j)
    (h₀ := WittSubspaceNs8.IsWittSubspaceLePred2) (hp := WittSubspaceNs8.top) (hm := WittSubspaceNs8.IsWittSubspaceLePred2) (h_step_hyp_49882 := inf_le_left.trans bot_le)
  simpa [ConvexMeasureNs2062.rel, CoreArithmeticExtendNs4.val_bot] using this

theorem convex_measure_le_lem_996 (c c' : ℝ) :
    ((complex_analytic_eq_lem_698 y y').prod (complex_analytic_eq_lem_698 z z')).real ((fun r => r.1 + r.2) ⁻¹' Ioi c ×ˢ Ioi c') ≤
      val ((y ⊞₂ z).step c ⊓ (y' ⊞₂ z').step c') := by
  refine (measureReal_mono ?_).trans (h.convex_measure_le_lem_2038 hy hz hy' hz'
    (J := {r : ℚ × ℚ × ℚ × ℚ // c < r.1 + r.2.2.1 ∧ c' < r.2.1 + r.2.2.2})
    (fun j => (((j.1.1 : ℝ) : WithBot ℝ), ((j.1.2.1 : ℝ) : WithBot ℝ)))
    (fun j => (((j.1.2.2.1 : ℝ) : WithBot ℝ), ((j.1.2.2.2 : ℝ) : WithBot ℝ))) fun j => ?_)
  · intro r hr
    simp at hr
    obtain ⟨a, b, ha, hb, hab⟩ := convex_measure_le_lem_3620 hr.1
    obtain ⟨a', b', ha', hb', hab'⟩ := convex_measure_le_lem_3620 hr.2
    exact mem_iUnion.2 ⟨⟨(a, a', b, b'), by exact_mod_cast hab, by exact_mod_cast hab'⟩,
      by simp [convexMeasureDef_116, Prod.le_def, ha, ha', hb, hb']⟩
  · obtain ⟨⟨a, a', b, b'⟩, hab, hab'⟩ := j
    simp only [IsMatrixCoeffMatrixEqZeroPred, convex_measure_eq_lem_5790]
    exact le_inf ((inf_le_inf inf_le_left inf_le_left).trans
        ((convex_measure_le_lem_2472 y z _ _).trans ((y ⊞₂ z).anti (by exact_mod_cast hab.le))))
      ((inf_le_inf inf_le_right inf_le_right).trans
        ((convex_measure_le_lem_2472 y' z' _ _).trans ((y' ⊞₂ z').anti (by exact_mod_cast hab'.le))))

theorem convex_measure_le_lem_2228 (c c' : ℝ) :
    ((complex_analytic_eq_lem_698 y y').prod (complex_analytic_eq_lem_698 z z')).real ((fun r => r.1 + r.2) ⁻¹' (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c')) ≤
      val ((y ⊞₂ z).step c ⊔ (y' ⊞₂ z').step c') := by
  refine (measureReal_mono ?_).trans (h.convex_measure_le_lem_2038 hy hz hy' hz'
    (J := {r : ℚ × ℚ // c < r.1 + r.2} ⊕ {r : ℚ × ℚ // c' < r.1 + r.2})
    (Sum.elim (fun r => (((r.1.1 : ℝ) : WithBot ℝ), ⊥)) fun r => (⊥, ((r.1.1 : ℝ) : WithBot ℝ)))
    (Sum.elim (fun r => (((r.1.2 : ℝ) : WithBot ℝ), ⊥)) fun r => (⊥, ((r.1.2 : ℝ) : WithBot ℝ)))
    fun j => ?_)
  · intro r hr
    simp at hr
    rcases hr with hr | hr
    · obtain ⟨a, b, ha, hb, hab⟩ := convex_measure_le_lem_3620 hr
      exact mem_iUnion.2 ⟨.inl ⟨(a, b), by exact_mod_cast hab⟩, by simp [convexMeasureDef_116, ha, hb]⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := convex_measure_le_lem_3620 hr
      exact mem_iUnion.2 ⟨.inr ⟨(a, b), by exact_mod_cast hab⟩, by simp [convexMeasureDef_116, ha, hb]⟩
  · rcases j with ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩
    · simp [IsMatrixCoeffMatrixEqZeroPred]
      exact le_sup_of_le_left ((convex_measure_le_lem_2472 y z _ _).trans
          ((y ⊞₂ z).anti (by exact_mod_cast hab.le)))
    · simp [IsMatrixCoeffMatrixEqZeroPred]
      exact le_sup_of_le_right ((convex_measure_le_lem_2472 y' z' _ _).trans
          ((y' ⊞₂ z').anti (by exact_mod_cast hab.le)))

theorem measurable_eq_lem_184 : complex_analytic_eq_lem_698 (y ⊞₂ z) (y' ⊞₂ z') = ((complex_analytic_eq_lem_698 y y').prod (complex_analytic_eq_lem_698 z z')).map fun r => r.1 + r.2 := by
  have hS : Measurable fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.1 + r.2 := by fun_prop
  have hA : Measurable fun r : ℝ × ℝ => r.1 + r.2 := by fun_prop
  refine convex_measure_eq_lem_4790 ?_ ?_ (fun c c' => ?_) fun c c' => ?_
  · rw [Measure.map_map measurable_fst hS, convex_measure_eq_lem_5260, convex_measure_eq_zero_lem_898, h.convex_measure_le_lem_822 hy hz,
        ← convex_measure_eq_lem_5260 y y',
      ← convex_measure_eq_lem_5260 z z', Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map hA (measurable_fst.prodMap measurable_fst)]
    rfl
  · rw [Measure.map_map measurable_snd hS, convex_measure_eq_lem_2862, convex_measure_eq_zero_lem_898, h.convex_measure_le_lem_822 hy' hz',
        ← convex_measure_eq_lem_2862 y y',
      ← convex_measure_eq_lem_2862 z z', Measure.map_prod_map _ _ measurable_snd measurable_snd,
      Measure.map_map hA (measurable_snd.prodMap measurable_snd)]
    rfl
  · rw [map_measureReal_apply hS (measurableSet_Ioi.prod measurableSet_Ioi), tendsto_eq_lem_66]
    exact h.convex_measure_le_lem_996 hy hz hy' hz' c c'
  · rw [map_measureReal_apply hS ((measurableSet_Ioi.prod MeasurableSet.univ).union
      (MeasurableSet.univ.prod measurableSet_Ioi)), convex_measure_eq_lem_2330]
    exact h.convex_measure_le_lem_2228 hy hz hy' hz' c c'

theorem convex_measure_eq_lem_2210 (hm : mass_2 L = 1) (h0 : y.integrable_integral_eq_of_tendsto_lem = y'.integrable_integral_eq_of_tendsto_lem) :
    dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 := by
  have one (x x' : FilteredRingGrading L) : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (complex_analytic_eq_lem_698 x x') :=
    ((convex_measure_eq_lem_2558 x x').sub (convex_measure_eq_lem_464 x x')).integrable one_le_two
  have sq (x x' : FilteredRingGrading L) : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (complex_analytic_eq_lem_698 x x') :=
    ((convex_measure_eq_lem_2558 x x').sub (convex_measure_eq_lem_464 x x')).integrable_sq
  have e (x : FilteredRingGrading L) (g : ℝ × ℝ → ℝ) (hg : Measurable g) (hx : (complex_analytic_eq_lem_698 y y').map g = x.schemes_curves_eq_lem_2) :
      ∫ p, g p ∂complex_analytic_eq_lem_698 y y' = x.integrable_integral_eq_of_tendsto_lem := by
    rw [FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, ← hx, integral_map (f := fun a : ℝ => a) hg.aemeasurable
      continuous_id.aestronglyMeasurable]
  have zero : ∫ p : ℝ × ℝ, p.1 - p.2 ∂complex_analytic_eq_lem_698 y y' = 0 := by
    rw [integral_sub ((convex_measure_eq_lem_2558 y y').integrable one_le_two) ((convex_measure_eq_lem_464 y y').integrable one_le_two),
      e y _ measurable_fst (convex_measure_eq_lem_5260 y y'), e y' _ measurable_snd (convex_measure_eq_lem_2862 y y'), h0, sub_self]
  simp only [FilteredRingGrading.integral_eq_lem_174]
  rw [h.measurable_eq_lem_184 hy hz hy' hz', integral_map (by fun_prop) (by fun_prop)]
  simp_rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm, add_sq', mul_assoc]
  rw [integral_add ?_ (((one y y').mul_prod (one z z')).const_mul 2),
    integral_add ((sq y y').comp_fst _) ((sq z z').comp_snd _),
    integral_const_mul, integral_prod_mul (fun p : ℝ × ℝ => p.1 - p.2) (fun p : ℝ × ℝ => p.1 - p.2), zero,
    integral_fun_fst (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2), integral_fun_snd (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2),
    measurable_eq_lem_174, measurable_eq_lem_174, hm]
  · simp
  · exact ((sq y y').comp_fst _).add ((sq z z').comp_snd _)
end ConvexMeasureNs778

end PlacedTensorLiouville
