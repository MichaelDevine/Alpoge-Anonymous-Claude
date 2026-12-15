module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure712
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 ConvexMeasureNs2062 FilteredRingGrading

theorem convex_measure_le_of_measurable_lem_12 {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℕ → Set X} (anti : Antitone C) (measurable_exp_eq_of_cont_lem_2 : ∀ n, MeasurableSet (C n)) {D : Set X}
    (h : ∀ n, ν.real D ≤ μ.real (C n)) : ν.real D ≤ μ.real (⋂ n, C n) :=
  ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (measurable_exp_eq_of_cont_lem_2 n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩)) h

theorem convex_measure_le_of_measurable_lem_38 {X J : Type*} [MeasurableSpace X] [Countable J] {μ : Measure X}
    [IsFiniteMeasure μ] {A : J → Set X} {c : ℝ} (h : ∀ s : Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  have mono : Monotone fun s : Finset J => ⋃ j ∈ s, A j := fun s t hst => biUnion_subset_biUnion_left hst
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop mono)) h

theorem convex_measure_eq_lem_4790 {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst : μ.map Prod.fst = ν.map Prod.fst) (snd : μ.map Prod.snd = ν.map Prod.snd)
    (hi : ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs : ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')) : μ = ν := by
  refine convex_measure_eq_lem_4226 fun c c' => ?_
  let ε : ℕ → ℝ := fun n => 1 / (n + 1)
  have pos : ∀ n, 0 < ε n := fun n => Nat.one_div_pos_of_nat
  have anti : ∀ a, Antitone fun n => Ici (a - ε n) := fun a m n hmn =>
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  have sub : ∀ a n, Ici a ⊆ Ioi (a - ε n) := fun a n => Ici_subset_Ioi.2 (sub_lt_self a (pos n))
  have small : ∀ {a a' b b' : ℝ}, b < a → b' < a' → ∃ n, b < a - ε n ∧ b' < a' - ε n := fun h h' => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 h) (sub_pos.2 h'))
    exact ⟨n, lt_sub_comm.1 (hn.trans_le (min_le_left _ _)), lt_sub_comm.1 (hn.trans_le (min_le_right _ _))⟩
  have lim : ∀ {a b : ℝ}, (∀ n, a - ε n ≤ b) → a ≤ b := fun h => not_lt.1 fun l =>
    (small l l).elim fun n hn => hn.1.not_ge (h n)
  have inter : ν.real (Ici c ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ Ici c') :=
    (convex_measure_le_of_measurable_lem_12 (C := fun n => Ici (c - ε n) ×ˢ Ici (c' - ε n))
      (fun m n hmn => prod_mono (anti c hmn) (anti c' hmn)) (fun n => measurableSet_Ici.prod measurableSet_Ici)
      fun n => (measureReal_mono (prod_mono (sub c n) (sub c' n))).trans (hi _ _)).trans
    (measureReal_mono fun p hp => ⟨lim fun n => (mem_iInter.1 hp n).1, lim fun n => (mem_iInter.1 hp n).2⟩)
  have union : ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
    refine (convex_measure_le_of_measurable_lem_12 (C := fun n => Ici (c - ε n) ×ˢ univ ∪ univ ×ˢ Ici (c' - ε n))
      (fun m n hmn => union_subset_union (prod_mono (anti c hmn) le_rfl) (prod_mono le_rfl (anti c' hmn)))
      (fun n => (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici))
      fun n => (measureReal_mono (union_subset_union (prod_mono (sub c n) le_rfl)
        (prod_mono le_rfl (sub c' n)))).trans (hs _ _)).trans (measureReal_mono fun p hp => ?_)
    by_contra hn
    simp only [mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and, not_or, not_le, mem_iInter] at hn hp
    obtain ⟨n, h₁, h₂⟩ := small hn.1 hn.2
    exact (hp n).elim h₁.not_ge h₂.not_ge
  have matrix_linear_exists_of_matrix_lem_30 : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ],
      ρ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') + ρ.real (Ici c ×ˢ Ici c') =
        (ρ.map Prod.fst).real (Ici c) + (ρ.map Prod.snd).real (Ici c') := fun ρ _ => by
    rw [map_measureReal_apply measurable_fst measurableSet_Ici, map_measureReal_apply measurable_snd measurableSet_Ici,
      ← prod_univ, ← univ_prod, ← measureReal_union_add_inter (MeasurableSet.univ.prod measurableSet_Ici),
      prod_inter_prod, inter_univ, univ_inter]
  have h₁ := matrix_linear_exists_of_matrix_lem_30 μ
  have h₂ := matrix_linear_exists_of_matrix_lem_30 ν
  rw [fst, snd] at h₁
  linarith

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
  refine (convex_measure_le_lem_460 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).ge
  have h₁ := matrix_linear_exists_of_matrix_lem_30 (U ⊓ V) (U' ⊓ V)
  rw [← inf_inf_distrib_right, h.mul _ hU _ hV, h.mul _ hU' _ hV, h.mul _ (𝒜.inf_mem hU hU') _ hV] at h₁
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (matrix_linear_exists_of_matrix_lem_30 U U')]
  exact le_of_eq (by ring)

variable {y y' z z' : FilteredRingGrading L} (hy : ∀ a, y.step a ∈ 𝒜) (hz : ∀ a, z.step a ∈ ℬ)
include hy hz

theorem convex_measure_le_lem_822 : complex_analytic_eq_lem_698 y z = y.schemes_curves_eq_lem_2.prod z.schemes_curves_eq_lem_2 :=
  convex_measure_eq_lem_4326 y z fun a b => by rw [measureReal_prod_prod, convex_measure_eq_lem_1800, convex_measure_eq_lem_1800, h.mul _ (hy a) _ (hz b)]

variable (hy' : ∀ a, y'.step a ∈ 𝒜) (hz' : ∀ a, z'.step a ∈ ℬ)
include hy' hz'

theorem convex_measure_le_lem_3274 {J : Type*} (s : Finset J) {U V : J → L} {A B : J → Set (ℝ × ℝ)} (hU : ∀ j, WittSubspaceNs8 y y' (U j) (A j))
    (hV : ∀ j, WittSubspaceNs8 z z' (V j) (B j)) {W : L} (hW : ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ LinearRecurrenceNs96 LinearRecurrenceNs162 : L}
    {A₀ IsAbsLtPred38 MatrixLinearNs540 : Set (ℝ × ℝ)} (h₀ : WittSubspaceNs8 y y' U₀ A₀) (hp : WittSubspaceNs8 z z' LinearRecurrenceNs96 IsAbsLtPred38) (hm : WittSubspaceNs8 z z' LinearRecurrenceNs162 MatrixLinearNs540)
    (h_step_hyp_49882 : U₀ ⊓ LinearRecurrenceNs96 ≤ W) :
    ((complex_analytic_eq_lem_698 y y').prod (complex_analytic_eq_lem_698 z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (IsAbsLtPred38 \ MatrixLinearNs540)) ≤
      rel (W ⊓ LinearRecurrenceNs96) LinearRecurrenceNs162 := by
  classical
  have artin_galois_subset_lem_58 : ∀ {U A}, WittSubspaceNs8 y y' U A → U ∈ 𝒜 := fun k => k.convex_measure_mem_lem_12 h.bot h.top hy hy'
  have h_step_hyp_6864 : ∀ {V B}, WittSubspaceNs8 z z' V B → V ∈ ℬ := fun k => k.convex_measure_mem_lem_12 h.bot' h.top' hz hz'
  induction s using Finset.induction_on generalizing U₀ LinearRecurrenceNs96 LinearRecurrenceNs162 A₀ IsAbsLtPred38 MatrixLinearNs540 with
  | empty =>
    refine le_trans (le_of_eq ?_) (convex_measure_le_lem_2076 (le_inf h_step_hyp_49882 inf_le_right) LinearRecurrenceNs162)
    have split := measureReal_inter_add_sdiff (μ := complex_analytic_eq_lem_698 z z') (s := IsAbsLtPred38) hm.measurable_eq_lem (measure_ne_top _ _)
    rw [rel, inf_assoc, h.mul _ (artin_galois_subset_lem_58 h₀) _ (h_step_hyp_6864 hp), h.mul _ (artin_galois_subset_lem_58 h₀) _ (h_step_hyp_6864 (hp.convex_measure_prop_lem_8 hm)), h₀.matrix_linear_eq_lem_226,
      hp.matrix_linear_eq_lem_226, (hp.convex_measure_prop_lem_8 hm).matrix_linear_eq_lem_226, ← split]
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod]
    ring
  | insert j s _ ih =>
    have hW' : ∀ i ∈ s, U i ⊓ V i ≤ W := fun i hi => hW i (Finset.mem_insert_of_mem hi)
    have inside := ih hW' (h₀.abs_eq_lem_14 (hU j)) (hp.convex_measure_prop_lem_8 (hV j)) hm
      ((h.convex_measure_le_lem_2 (artin_galois_subset_lem_58 h₀) (artin_galois_subset_lem_58 (hU j)) (h_step_hyp_6864 (hp.convex_measure_prop_lem_8 (hV j)))).trans (sup_le
        ((inf_le_inf_left _ inf_le_left).trans h_step_hyp_49882)
        ((inf_le_inf_left _ inf_le_right).trans (hW j (Finset.mem_insert_self j s)))))
    have absDef_478 := ih hW' h₀ hp (hm.abs_eq_lem_14 (hV j)) h_step_hyp_49882
    have matrix_linear_le_of_matrix_lem_70 := core_arithmetic_le_lem_6748 (W ⊓ LinearRecurrenceNs96) LinearRecurrenceNs162 (V j)
    refine le_trans (le_trans (measureReal_mono ?_) (measureReal_union_le _ _)) ((add_le_add inside absDef_478).trans ?_)
    · rintro ⟨p, q⟩
      rw [Finset.set_biUnion_insert]
      simp only [mem_inter_iff, mem_union, mem_prod, mem_univ, Set.mem_sdiff, true_and, and_true]
      tauto
    · simp only [rel]
      rw [show W ⊓ (LinearRecurrenceNs96 ⊓ V j) ⊓ LinearRecurrenceNs162 = W ⊓ LinearRecurrenceNs96 ⊓ (LinearRecurrenceNs162 ⊓ V j) by ac_rfl, ← inf_assoc W LinearRecurrenceNs96 (V j)]
      linarith

theorem convex_measure_le_lem_2038 {J : Type*} [Countable J] (p q : J → IsCoreArithmeticExistsPred8) {W : L}
    (hW : ∀ j, IsMatrixCoeffMatrixEqZeroPred y y' (p j) ⊓ IsMatrixCoeffMatrixEqZeroPred z z' (q j) ≤ W) :
    ((complex_analytic_eq_lem_698 y y').prod (complex_analytic_eq_lem_698 z z')).real (⋃ j, convexMeasureDef_116 (p j) ×ˢ convexMeasureDef_116 (q j)) ≤ val W :=
  convex_measure_le_of_measurable_lem_38 fun s => by
    have := h.convex_measure_le_lem_3274 hy hz hy' hz' s (fun j => .convex_measure_eq_lem_5710 (p j)) (fun j => .convex_measure_eq_lem_5710 (q j)) (fun j _ => hW j)
      .IsWittSubspaceLePred2 .top .IsWittSubspaceLePred2 (inf_le_left.trans bot_le)
    simpa [rel, CoreArithmeticExtendNs4.val_bot] using this

theorem convex_measure_le_lem_996 (c c' : ℝ) :
    ((complex_analytic_eq_lem_698 y y').prod (complex_analytic_eq_lem_698 z z')).real ((fun r => r.1 + r.2) ⁻¹' Ioi c ×ˢ Ioi c') ≤
      val ((y ⊞₂ z).step c ⊓ (y' ⊞₂ z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.convex_measure_le_lem_2038 hy hz hy' hz' (J := ℚ × ℚ)
    (fun a => (((a.1 : ℝ) : WithBot ℝ), ((a.2 : ℝ) : WithBot ℝ)))
    (fun a => (((c - a.1 : ℝ) : WithBot ℝ), ((c' - a.2 : ℝ) : WithBot ℝ))) fun a => ?_)
  · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1 + r.2.1 from hr.1))
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2 + r.2.2 from hr.2))
    refine mem_iUnion.2 ⟨(a, b), ?_⟩
    simp only [convexMeasureDef_116, convex_measure_eq_lem_6424, mem_prod, mem_Ici]
    exact ⟨⟨ha'.le, hb'.le⟩, by linarith, by linarith⟩
  · simp only [IsMatrixCoeffMatrixEqZeroPred, convex_measure_eq_lem_5790]
    rw [inf_inf_inf_comm]
    exact inf_le_inf (by simpa using convex_measure_le_lem_2472 y z a.1 (c - a.1))
      (by simpa using convex_measure_le_lem_2472 y' z' a.2 (c' - a.2))

theorem convex_measure_le_lem_2228 (c c' : ℝ) :
    ((complex_analytic_eq_lem_698 y y').prod (complex_analytic_eq_lem_698 z z')).real ((fun r => r.1 + r.2) ⁻¹' (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c')) ≤
      val ((y ⊞₂ z).step c ⊔ (y' ⊞₂ z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.convex_measure_le_lem_2038 hy hz hy' hz' (J := ℚ ⊕ ℚ)
    (Sum.elim (fun a => (((a : ℝ) : WithBot ℝ), ⊥)) fun a => (⊥, ((a : ℝ) : WithBot ℝ)))
    (Sum.elim (fun a => (((c - a : ℝ) : WithBot ℝ), ⊥)) fun a => (⊥, ((c' - a : ℝ) : WithBot ℝ))) ?_)
  · rcases hr with hr | hr
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1 + r.2.1 from hr.1))
      refine mem_iUnion.2 ⟨.inl a, ?_⟩
      simp only [Sum.elim_inl, convexMeasureDef_116, convex_measure_eq_lem_6424, convex_measure_eq_lem_6688, mem_prod, mem_Ici, mem_univ, and_true]
      exact ⟨ha'.le, by linarith⟩
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2 + r.2.2 from hr.2))
      refine mem_iUnion.2 ⟨.inr a, ?_⟩
      simp only [Sum.elim_inr, convexMeasureDef_116, convex_measure_eq_lem_6424, convex_measure_eq_lem_6688, mem_prod, mem_Ici, mem_univ, true_and]
      exact ⟨ha'.le, by linarith⟩
  · rintro (a | a)
    · exact le_sup_of_le_left (by simpa [IsMatrixCoeffMatrixEqZeroPred] using convex_measure_le_lem_2472 y z a (c - a))
    · exact le_sup_of_le_right (by simpa [IsMatrixCoeffMatrixEqZeroPred] using convex_measure_le_lem_2472 y' z' a (c' - a))

theorem measurable_eq_lem_184 : complex_analytic_eq_lem_698 (y ⊞₂ z) (y' ⊞₂ z') = ((complex_analytic_eq_lem_698 y y').prod (complex_analytic_eq_lem_698 z z')).map fun r => r.1 + r.2 := by
  have add : Measurable fun r : (ℝ × ℝ) × ℝ × ℝ => r.1 + r.2 := measurable_add
  refine convex_measure_eq_lem_4790 ?_ ?_ (fun c c' => ?_) fun c c' => ?_
  · rw [convex_measure_eq_lem_5260, convex_measure_eq_zero_lem_898, h.convex_measure_le_lem_822 hy hz, ← convex_measure_eq_lem_5260 y y', ← convex_measure_eq_lem_5260 z z',
      Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map measurable_add (measurable_fst.prodMap measurable_fst), Measure.map_map measurable_fst add]
    rfl
  · rw [convex_measure_eq_lem_2862, convex_measure_eq_zero_lem_898, h.convex_measure_le_lem_822 hy' hz', ← convex_measure_eq_lem_2862 y y', ← convex_measure_eq_lem_2862 z z',
      Measure.map_prod_map _ _ measurable_snd measurable_snd,
      Measure.map_map measurable_add (measurable_snd.prodMap measurable_snd), Measure.map_map measurable_snd add]
    rfl
  · rw [map_measureReal_apply add (measurableSet_Ioi.prod measurableSet_Ioi), tendsto_eq_lem_66]
    exact h.convex_measure_le_lem_996 hy hz hy' hz' c c'
  · have shape := ((WittSubspaceNs8.convex_measure_eq_lem_5710 (x := y ⊞₂ z) (y := y' ⊞₂ z') (c, ⊥)).abs_eq_lem_14 (.convex_measure_eq_lem_5710 (⊥, c'))).matrix_linear_eq_lem_226
    simp only [IsMatrixCoeffMatrixEqZeroPred, convexMeasureDef_116, convex_measure_eq_lem_5790, convex_measure_eq_lem_5252, inf_top_eq, top_inf_eq, convex_measure_eq_lem_6424, convex_measure_eq_lem_6688] at shape
    rw [map_measureReal_apply add ((measurableSet_Ioi.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ioi)),
      ← shape]
    exact h.convex_measure_le_lem_2228 hy hz hy' hz' c c'

theorem convex_measure_eq_lem_2210 (hm : mass_2 L = 1) (h0 : y.integrable_integral_eq_of_tendsto_lem = y'.integrable_integral_eq_of_tendsto_lem) :
    dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 := by
  have normDef_24 : ∀ x x' : FilteredRingGrading L, IsProbabilityMeasure (complex_analytic_eq_lem_698 x x') := fun x x' =>
    isProbabilityMeasure_iff_real.2 (by rw [measurable_eq_lem_174, hm])
  have mem : ∀ x x' : FilteredRingGrading L, MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (complex_analytic_eq_lem_698 x x') := fun x x' =>
    (convex_measure_eq_lem_2558 x x').sub (convex_measure_eq_lem_464 x x')
  have zero : ∫ p, (p.1 - p.2) ∂complex_analytic_eq_lem_698 y y' = 0 := by
    rw [integral_sub (integrable_eq_lem_210 y y') (integrable_eq_lem_126 y y'), ← integral_eq_lem_418, ← integrable_integral_eq_lem_28, h0, sub_self]
  have i₁ := (mem y y').integrable_sq.comp_fst (complex_analytic_eq_lem_698 z z')
  have i₂ := (mem z z').integrable_sq.comp_snd (complex_analytic_eq_lem_698 y y')
  have i₃ := (((mem y y').integrable one_le_two).mul_prod ((mem z z').integrable one_le_two)).const_mul 2
  rw [integral_eq_lem_174, integral_eq_lem_174, integral_eq_lem_174, h.measurable_eq_lem_184 hy hz hy' hz', integral_map (by fun_prop) (by fun_prop)]
  calc _ = ∫ r, ((r.1.1 - r.1.2) ^ 2 + (r.2.1 - r.2.2) ^ 2 + 2 * ((r.1.1 - r.1.2) * (r.2.1 - r.2.2)))
        ∂(complex_analytic_eq_lem_698 y y').prod (complex_analytic_eq_lem_698 z z') :=
        integral_congr_ae (.of_forall fun r => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    _ = _ := by
      rw [integral_add (by exact i₁.add i₂) i₃, integral_add i₁ i₂, integral_const_mul,
        integral_prod_mul (fun p : ℝ × ℝ => p.1 - p.2) fun p : ℝ × ℝ => p.1 - p.2, zero,
        integral_fun_fst fun p : ℝ × ℝ => (p.1 - p.2) ^ 2, integral_fun_snd fun p : ℝ × ℝ => (p.1 - p.2) ^ 2]
      simp
end ConvexMeasureNs778

end PlacedTensorLiouville
