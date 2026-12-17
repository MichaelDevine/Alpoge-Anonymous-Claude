module
public import Proofs.Measure.MeasurableMeasureFilter9
public import Proofs.Measure.MeasurableMeasureIntegrableLe61

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxStruct315 aux_sym_6440

private theorem aux_iff_lem_1622 {a : ℝ} : (∀ n : ℕ, a ≤ 1 / ((n : ℝ) + 1)) ↔ a ≤ 0 := by
  refine ⟨fun h => le_of_not_gt fun ha => ?_, fun h n => h.trans Nat.one_div_pos_of_nat.le⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt ha
  linarith [h N]

private theorem aux_le_lem_8831 {u v c : ℝ} (h : c < u + v) :
    ∃ a b : ℚ, (a : ℝ) ≤ u ∧ (b : ℝ) ≤ v ∧ c < a + b := by
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show u - (u + v - c) / 2 < u by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show v - (u + v - c) / 2 < v by linarith)
  exact ⟨a, b, ha'.le, hb'.le, by linarith⟩

private theorem aux_eq_lem_5113 {L : Type*} [aux_sym_7861 L] (x y : aux_sym_6440 L) (a b : ℝ) :
    (aux_decl_825 x y).real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b) = val (x.step a ⊔ y.step b) := by
  have e := measureReal_union_add_inter (μ := aux_decl_825 x y) (s := Ici a ×ˢ univ)
    (MeasurableSet.univ.prod (measurableSet_Ici (a := b)))
  rw [prod_inter_prod, inter_univ, univ_inter, aux_eq_lem_1601, aux_eq_lem_4120, aux_eq_lem_8665] at e
  linarith [AuxStruct315.aux_sym_4634 (x.step a) (y.step b)]

private theorem aux_lem_31635 {L : Type*} [aux_sym_7861 L] (a b c : L) : rel (a ⊓ b) c + rel a (c ⊔ b) ≤ rel a c := by
  have m := AuxStruct315.aux_sym_4634 (a ⊓ b) (a ⊓ c)
  have le : a ⊓ b ⊔ a ⊓ c ≤ a ⊓ (c ⊔ b) :=
    sup_le (inf_le_inf_left _ le_sup_right) (inf_le_inf_left _ le_sup_left)
  rw [← inf_inf_distrib_left] at m
  simp only [AuxStruct315.rel, inf_assoc]
  linarith [AuxStruct315.aux_sym_5520 le]

theorem i_inter_le_of_measurable_measure_lem {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℕ → Set X} (anti : Antitone C) (aux_sym_8596 : ∀ n, MeasurableSet (C n)) {D : Set X}
    (h : ∀ n, ν.real D ≤ μ.real (C n)) : ν.real D ≤ μ.real (⋂ n, C n) :=
  ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (aux_sym_8596 n).nullMeasurableSet) anti
        ⟨0, measure_ne_top μ _⟩)) h

theorem i_union_le_of_measurable_measure_lem {X J : Type*} [MeasurableSpace X] [Countable J] {μ : Measure X}
    [IsFiniteMeasure μ] {A : J → Set X} {c : ℝ} (h : ∀ s : Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop fun _ _ h => biUnion_subset_biUnion_left h)) h

theorem eq_of_measure_lem_12 {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst : μ.map Prod.fst = ν.map Prod.fst) (snd : μ.map Prod.snd = ν.map Prod.snd)
    (hi : ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs : ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')) : μ = ν := by
  have m1 (a : ℝ) : μ.real (Ici a ×ˢ univ) = ν.real (Ici a ×ˢ univ) := by
    rw [prod_univ, ← map_measureReal_apply measurable_fst measurableSet_Ici, fst,
      map_measureReal_apply measurable_fst measurableSet_Ici]
  have aux_sym_1112 (b : ℝ) : μ.real (univ ×ˢ Ici b) = ν.real (univ ×ˢ Ici b) := by
    rw [univ_prod, ← map_measureReal_apply measurable_snd measurableSet_Ici, snd,
      map_measureReal_apply measurable_snd measurableSet_Ici]
  have sh (a : ℝ) {m n : ℕ} (hmn : m ≤ n) : Ici (a - 1 / ((n : ℝ) + 1)) ⊆ Ici (a - 1 / ((m : ℝ) + 1)) :=
    Ici_subset_Ici.2 (sub_le_sub_left (Nat.one_div_le_one_div hmn) a)
  have low (a : ℝ) (n : ℕ) : Ici a ⊆ Ioi (a - 1 / ((n : ℝ) + 1)) :=
    Ici_subset_Ioi.2 (sub_lt_self a Nat.one_div_pos_of_nat)
  refine aux_sym_6440.eq_of_measure_lem_8 fun c c' => le_antisymm ?_ ?_
  · have U : ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
      convert i_inter_le_of_measurable_measure_lem (μ := μ)
        (C := fun n : ℕ => Ici (c - 1 / ((n : ℝ) + 1)) ×ˢ univ ∪ univ ×ˢ Ici (c' - 1 / ((n : ℝ) + 1)))
        (fun m n hmn => union_subset_union (prod_mono (sh c hmn) subset_rfl) (prod_mono subset_rfl (sh c' hmn)))
        (fun n => (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici))
        fun n => (measureReal_mono (union_subset_union (prod_mono (low c n) subset_rfl)
          (prod_mono subset_rfl (low c' n)))).trans (hs _ _) using 2
      ext p
      simp_rw [mem_iInter, mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and, sub_le_iff_le_add,
        ← sub_le_iff_le_add', ← min_le_iff, aux_iff_lem_1622, min_le_iff, sub_nonpos]
    have hB : MeasurableSet (univ ×ˢ Ici c' : Set (ℝ × ℝ)) := MeasurableSet.univ.prod measurableSet_Ici
    have h_step_20912 := measureReal_union_add_inter (μ := μ) (s := Ici c ×ˢ univ) hB
    have h_step_26797 := measureReal_union_add_inter (μ := ν) (s := Ici c ×ˢ univ) hB
    rw [prod_inter_prod, inter_univ, univ_inter] at h_step_20912 h_step_26797
    linarith [m1 c, aux_sym_1112 c']
  · convert i_inter_le_of_measurable_measure_lem (μ := μ)
      (C := fun n : ℕ => Ici (c - 1 / ((n : ℝ) + 1)) ×ˢ Ici (c' - 1 / ((n : ℝ) + 1)))
      (fun m n hmn => prod_mono (sh c hmn) (sh c' hmn)) (fun n => measurableSet_Ici.prod measurableSet_Ici)
      fun n => (measureReal_mono (prod_mono (low c n) (low c' n))).trans (hi _ _) using 2
    ext p
    simp_rw [mem_iInter, mem_prod, mem_Ici, forall_and, sub_le_iff_le_add, ← sub_le_iff_le_add',
      aux_iff_lem_1622, sub_nonpos]

structure AuxNs2505 {L : Type*} [aux_sym_7861 L] (𝒜 ℬ : Sublattice L) : Prop where
  bot : ⊥ ∈ 𝒜
  top : ⊤ ∈ 𝒜
  bot' : ⊥ ∈ ℬ
  top' : ⊤ ∈ ℬ
  mul : ∀ U ∈ 𝒜, ∀ V ∈ ℬ, val (U ⊓ V) = val U * val V

namespace AuxNs2505
variable {L : Type*} [aux_sym_7861 L] {𝒜 ℬ : Sublattice L} (h : AuxNs2505 𝒜 ℬ)
include h

theorem aux_le_lem_21 {U U' V : L} (hU : U ∈ 𝒜) (hU' : U' ∈ 𝒜) (hV : V ∈ ℬ) : (U ⊔ U') ⊓ V ≤ U ⊓ V ⊔ U' ⊓ V := by
  refine (AuxStruct315.aux_eq_lem_1841 (sup_le (inf_le_inf_right _ le_sup_left)
      (inf_le_inf_right _ le_sup_right)) ?_).ge
  have m1 := AuxStruct315.aux_sym_4634 (U ⊓ V) (U' ⊓ V)
  have aux_sym_1112 := AuxStruct315.aux_sym_4634 U U'
  rw [← inf_inf_distrib_right, h.mul _ (𝒜.inf_mem hU hU') _ hV, h.mul _ hU _ hV, h.mul _ hU' _
      hV] at m1
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV]
  linear_combination val V * aux_sym_1112 - m1

variable {y y' z z' : aux_sym_6440 L} (hy : ∀ a, y.step a ∈ 𝒜) (hz : ∀ a, z.step a ∈ ℬ)
include hy hz

theorem prod_eq_lem_18 : aux_decl_825 y z = y.aux_decl_3.prod z.aux_decl_3 :=
  eq_of_measure_lem_10 y z (μ := y.aux_decl_3.prod z.aux_decl_3) fun a b => by
    rw [measureReal_prod_prod, aux_eq_lem_3850, aux_eq_lem_3850, h.mul _ (hy a) _ (hz b)]

variable (hy' : ∀ a, y'.step a ∈ 𝒜) (hz' : ∀ a, z'.step a ∈ ℬ)
include hy' hz'

theorem i_union_prod_le_of_finset_lem {J : Type*} (s : Finset J) {U V : J → L} {A B : J → Set (ℝ × ℝ)} (hU : ∀ j, AuxNs38 y y' (U j) (A j))
    (hV : ∀ j, AuxNs38 z z' (V j) (B j)) {W : L} (hW : ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ aux_sym_6559 aux_sym_10141 : L}
    {A₀ aux_sym_10112 aux_sym_1872 : Set (ℝ × ℝ)} (h₀ : AuxNs38 y y' U₀ A₀) (hp : AuxNs38 z z' aux_sym_6559 aux_sym_10112) (hm : AuxNs38 z z' aux_sym_10141 aux_sym_1872)
    (h_step_44149 : U₀ ⊓ aux_sym_6559 ≤ W) :
    ((aux_decl_825 y y').prod (aux_decl_825 z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (aux_sym_10112 \ aux_sym_1872)) ≤
      rel (W ⊓ aux_sym_6559) aux_sym_10141 := by
  classical
  induction s using Finset.induction_on generalizing U₀ aux_sym_6559 aux_sym_10141 A₀ aux_sym_10112 aux_sym_1872 with
  | empty =>
    have hU₀ := h₀.aux_sym_208 h.bot h.top hy hy'
    have d : (aux_decl_825 z z').real (aux_sym_10112 \ aux_sym_1872) = val aux_sym_6559 - val (aux_sym_6559 ⊓ aux_sym_10141) := by
      rw [hp.aux_lem_611, (hp.aux_decl_208 hm).aux_lem_611]
      linarith [measureReal_inter_add_sdiff (μ := aux_decl_825 z z') (s := aux_sym_10112) hm.measurable_lem_2]
    have r := AuxStruct315.aux_le_lem_5168 (le_inf h_step_44149 inf_le_right : U₀ ⊓ aux_sym_6559 ≤ W ⊓ aux_sym_6559) aux_sym_10141
    rw [AuxStruct315.rel, inf_assoc, h.mul _ hU₀ _ (hp.aux_sym_208 h.bot' h.top' hz hz'),
      h.mul _ hU₀ _ ((hp.aux_decl_208 hm).aux_sym_208 h.bot' h.top' hz hz')] at r
    rw [show (⋃ j ∈ (∅ : Finset J), A j ×ˢ B j) = ∅ by simp, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod, d, ← h₀.aux_lem_611, mul_sub]
    exact r
  | insert k s hk ih =>
    have hs : ∀ j ∈ s, U j ⊓ V j ≤ W := fun j hj => hW j (Finset.mem_insert_of_mem hj)
    have aux_sym_7635 := ih (hW := hs) (h₀ := h₀.aux_decl_213 (hU k)) (hp := hp.aux_decl_208 (hV k)) (hm := hm)
      (h_step_44149 := (h.aux_le_lem_21 (h₀.aux_sym_208 h.bot h.top hy hy') ((hU k).aux_sym_208 h.bot h.top hy hy')
        ((hp.aux_decl_208 (hV k)).aux_sym_208 h.bot' h.top' hz hz')).trans (sup_le
            ((inf_le_inf_left _ inf_le_left).trans h_step_44149)
        ((inf_le_inf_left _ inf_le_right).trans (hW k (Finset.mem_insert_self k s)))))
    have aux_sym_4725 := ih (hW := hs) (h₀ := h₀) (hp := hp) (hm := hm.aux_decl_213 (hV k)) (h_step_44149 := h_step_44149)
    rw [← inf_assoc] at aux_sym_7635
    refine le_of_eq_of_le (measureReal_inter_add_sdiff (t := univ ×ˢ B k)
      (MeasurableSet.univ.prod (hV k).measurable_lem_2) (measure_ne_top _ _)).symm
      ((add_le_add (le_of_eq_of_le ?_ aux_sym_7635) (le_of_eq_of_le ?_ aux_sym_4725)).trans (aux_lem_31635 _ _ _))
    all_goals
      congr 1
      ext ⟨u, v⟩
      simp
      tauto

theorem i_union_prod_le_lem {J : Type*} [Countable J] (p q : J → auxDef_98) {W : L}
    (hW : ∀ j, aux_sym_161 y y' (p j) ⊓ aux_sym_161 z z' (q j) ≤ W) :
    ((aux_decl_825 y y').prod (aux_decl_825 z z')).real (⋃ j, aux_sym_1413 (p j) ×ˢ aux_sym_1413 (q j)) ≤ val W := by
  refine i_union_le_of_measurable_measure_lem fun s => ?_
  have := h.i_union_prod_le_of_finset_lem hy hz hy' hz' s (A := fun j => aux_sym_1413 (p j)) (B := fun j => aux_sym_1413 (q j))
    (hU := fun j => AuxNs38.aux_lem_25198 (p j)) (hV := fun j => AuxNs38.aux_lem_25198 (q j))
        (hW := fun j _ => hW j)
    (h₀ := AuxNs38.aux_decl_417) (hp := AuxNs38.top) (hm := AuxNs38.aux_decl_417) (h_step_44149 := inf_le_left.trans bot_le)
  simpa [AuxStruct315.rel, aux_sym_7861.val_bot] using this

theorem prod_le_lem_12 (c c' : ℝ) :
    ((aux_decl_825 y y').prod (aux_decl_825 z z')).real ((fun r => r.1 + r.2) ⁻¹' Ioi c ×ˢ Ioi c') ≤
      val ((y ⊞₂ z).step c ⊓ (y' ⊞₂ z').step c') := by
  refine (measureReal_mono ?_).trans (h.i_union_prod_le_lem hy hz hy' hz'
    (J := {r : ℚ × ℚ × ℚ × ℚ // c < r.1 + r.2.2.1 ∧ c' < r.2.1 + r.2.2.2})
    (fun j => (((j.1.1 : ℝ) : WithBot ℝ), ((j.1.2.1 : ℝ) : WithBot ℝ)))
    (fun j => (((j.1.2.2.1 : ℝ) : WithBot ℝ), ((j.1.2.2.2 : ℝ) : WithBot ℝ))) fun j => ?_)
  · intro r hr
    simp at hr
    obtain ⟨a, b, ha, hb, hab⟩ := aux_le_lem_8831 hr.1
    obtain ⟨a', b', ha', hb', hab'⟩ := aux_le_lem_8831 hr.2
    exact mem_iUnion.2 ⟨⟨(a, a', b, b'), by exact_mod_cast hab, by exact_mod_cast hab'⟩,
      by simp [aux_sym_1413, Prod.le_def, ha, ha', hb, hb']⟩
  · obtain ⟨⟨a, a', b, b'⟩, hab, hab'⟩ := j
    simp only [aux_sym_161, aux_eq_lem_12696]
    exact le_inf ((inf_le_inf inf_le_left inf_le_left).trans
        ((aux_le_lem_6193 y z _ _).trans ((y ⊞₂ z).anti (by exact_mod_cast hab.le))))
      ((inf_le_inf inf_le_right inf_le_right).trans
        ((aux_le_lem_6193 y' z' _ _).trans ((y' ⊞₂ z').anti (by exact_mod_cast hab'.le))))

theorem prod_le_lem_31 (c c' : ℝ) :
    ((aux_decl_825 y y').prod (aux_decl_825 z z')).real ((fun r => r.1 + r.2) ⁻¹' (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c')) ≤
      val ((y ⊞₂ z).step c ⊔ (y' ⊞₂ z').step c') := by
  refine (measureReal_mono ?_).trans (h.i_union_prod_le_lem hy hz hy' hz'
    (J := {r : ℚ × ℚ // c < r.1 + r.2} ⊕ {r : ℚ × ℚ // c' < r.1 + r.2})
    (Sum.elim (fun r => (((r.1.1 : ℝ) : WithBot ℝ), ⊥)) fun r => (⊥, ((r.1.1 : ℝ) : WithBot ℝ)))
    (Sum.elim (fun r => (((r.1.2 : ℝ) : WithBot ℝ), ⊥)) fun r => (⊥, ((r.1.2 : ℝ) : WithBot ℝ)))
    fun j => ?_)
  · intro r hr
    simp at hr
    rcases hr with hr | hr
    · obtain ⟨a, b, ha, hb, hab⟩ := aux_le_lem_8831 hr
      exact mem_iUnion.2 ⟨.inl ⟨(a, b), by exact_mod_cast hab⟩, by simp [aux_sym_1413, ha, hb]⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := aux_le_lem_8831 hr
      exact mem_iUnion.2 ⟨.inr ⟨(a, b), by exact_mod_cast hab⟩, by simp [aux_sym_1413, ha, hb]⟩
  · rcases j with ⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩
    · simp [aux_sym_161]
      exact le_sup_of_le_left ((aux_le_lem_6193 y z _ _).trans
          ((y ⊞₂ z).anti (by exact_mod_cast hab.le)))
    · simp [aux_sym_161]
      exact le_sup_of_le_right ((aux_le_lem_6193 y' z' _ _).trans
          ((y' ⊞₂ z').anti (by exact_mod_cast hab.le)))

theorem aux_eq_lem_11724 : aux_decl_825 (y ⊞₂ z) (y' ⊞₂ z') = ((aux_decl_825 y y').prod (aux_decl_825 z z')).map fun r => r.1 + r.2 := by
  have hS : Measurable fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.1 + r.2 := by fun_prop
  have hA : Measurable fun r : ℝ × ℝ => r.1 + r.2 := by fun_prop
  refine eq_of_measure_lem_12 ?_ ?_ (fun c c' => ?_) fun c c' => ?_
  · rw [Measure.map_map measurable_fst hS, aux_eq_lem_11641, aux_eq_lem_12986, h.prod_eq_lem_18 hy hz,
        ← aux_eq_lem_11641 y y',
      ← aux_eq_lem_11641 z z', Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map hA (measurable_fst.prodMap measurable_fst)]
    rfl
  · rw [Measure.map_map measurable_snd hS, aux_eq_lem_6242, aux_eq_lem_12986, h.prod_eq_lem_18 hy' hz',
        ← aux_eq_lem_6242 y y',
      ← aux_eq_lem_6242 z z', Measure.map_prod_map _ _ measurable_snd measurable_snd,
      Measure.map_map hA (measurable_snd.prodMap measurable_snd)]
    rfl
  · rw [map_measureReal_apply hS (measurableSet_Ioi.prod measurableSet_Ioi), aux_eq_lem_1601]
    exact h.prod_le_lem_12 hy hz hy' hz' c c'
  · rw [map_measureReal_apply hS ((measurableSet_Ioi.prod MeasurableSet.univ).union
      (MeasurableSet.univ.prod measurableSet_Ioi)), aux_eq_lem_5113]
    exact h.prod_le_lem_31 hy hz hy' hz' c c'

theorem dist_eq_lem_39 (hm : aux_sym_127 L = 1) (h0 : y.aux_sym_181 = y'.aux_sym_181) :
    dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 := by
  have one (x x' : aux_sym_6440 L) : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (aux_decl_825 x x') :=
    ((aux_lem_11108 x x').sub (aux_lem_1879 x x')).integrable one_le_two
  have sq (x x' : aux_sym_6440 L) : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (aux_decl_825 x x') :=
    ((aux_lem_11108 x x').sub (aux_lem_1879 x x')).integrable_sq
  have e (x : aux_sym_6440 L) (g : ℝ × ℝ → ℝ) (hg : Measurable g) (hx : (aux_decl_825 y y').map g = x.aux_decl_3) :
      ∫ p, g p ∂aux_decl_825 y y' = x.aux_sym_181 := by
    rw [aux_sym_6440.aux_sym_181, ← hx, integral_map (f := fun a : ℝ => a) hg.aemeasurable
      continuous_id.aestronglyMeasurable]
  have zero : ∫ p : ℝ × ℝ, p.1 - p.2 ∂aux_decl_825 y y' = 0 := by
    rw [integral_sub ((aux_lem_11108 y y').integrable one_le_two) ((aux_lem_1879 y y').integrable one_le_two),
      e y _ measurable_fst (aux_eq_lem_11641 y y'), e y' _ measurable_snd (aux_eq_lem_6242 y y'), h0, sub_self]
  simp only [aux_sym_6440.aux_sym_4449]
  rw [h.aux_eq_lem_11724 hy hz hy' hz', integral_map (by fun_prop) (by fun_prop)]
  simp_rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm, add_sq', mul_assoc]
  rw [integral_add ?_ (((one y y').mul_prod (one z z')).const_mul 2),
    integral_add ((sq y y').comp_fst _) ((sq z z').comp_snd _),
    integral_const_mul, integral_prod_mul (fun p : ℝ × ℝ => p.1 - p.2) (fun p : ℝ × ℝ => p.1 - p.2), zero,
    integral_fun_fst (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2), integral_fun_snd (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2),
    aux_eq_lem_11026, aux_eq_lem_11026, hm]
  · simp
  · exact ((sq y y').comp_fst _).add ((sq z z').comp_snd _)
end AuxNs2505

end aux_sym_4249
