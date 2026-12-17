module

public import Proofs.Measure.MeasurableMeasureFilter4
public import Proofs.Measure.MeasureIntegrableIntegralLe20

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxStruct315 aux_sym_6440

theorem i_inter_le_of_measurable_measure_lem {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {C : ℕ → Set X} (anti : Antitone C) (aux_sym_8596 : ∀ n, MeasurableSet (C n)) {D : Set X}
    (h : ∀ n, ν.real D ≤ μ.real (C n)) : ν.real D ≤ μ.real (⋂ n, C n) :=
  ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (tendsto_measure_iInter_atTop (fun n => (aux_sym_8596 n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩)) h

theorem i_union_le_of_measurable_measure_lem {X J : Type*} [MeasurableSpace X] [Countable J] {μ : Measure X}
    [IsFiniteMeasure μ] {A : J → Set X} {c : ℝ} (h : ∀ s : Finset J, μ.real (⋃ j ∈ s, A j) ≤ c) :
    μ.real (⋃ j, A j) ≤ c := by
  have mono : Monotone fun s : Finset J => ⋃ j ∈ s, A j := fun s t hst => biUnion_subset_biUnion_left hst
  rw [iUnion_eq_iUnion_finset]
  exact le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop mono)) h

theorem eq_of_measure_lem_12 {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (fst : μ.map Prod.fst = ν.map Prod.fst) (snd : μ.map Prod.snd = ν.map Prod.snd)
    (hi : ∀ c c', ν.real (Ioi c ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ Ici c'))
    (hs : ∀ c c', ν.real (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c')) : μ = ν := by
  refine eq_of_measure_lem_8 fun c c' => ?_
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
    (i_inter_le_of_measurable_measure_lem (C := fun n => Ici (c - ε n) ×ˢ Ici (c' - ε n))
      (fun m n hmn => prod_mono (anti c hmn) (anti c' hmn)) (fun n => measurableSet_Ici.prod measurableSet_Ici)
      fun n => (measureReal_mono (prod_mono (sub c n) (sub c' n))).trans (hi _ _)).trans
    (measureReal_mono fun p hp => ⟨lim fun n => (mem_iInter.1 hp n).1, lim fun n => (mem_iInter.1 hp n).2⟩)
  have union : ν.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') ≤ μ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') := by
    refine (i_inter_le_of_measurable_measure_lem (C := fun n => Ici (c - ε n) ×ˢ univ ∪ univ ×ˢ Ici (c' - ε n))
      (fun m n hmn => union_subset_union (prod_mono (anti c hmn) le_rfl) (prod_mono le_rfl (anti c' hmn)))
      (fun n => (measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici))
      fun n => (measureReal_mono (union_subset_union (prod_mono (sub c n) le_rfl)
        (prod_mono le_rfl (sub c' n)))).trans (hs _ _)).trans (measureReal_mono fun p hp => ?_)
    by_contra hn
    simp only [mem_union, mem_prod, mem_Ici, mem_univ, and_true, true_and, not_or, not_le, mem_iInter] at hn hp
    obtain ⟨n, h₁, h₂⟩ := small hn.1 hn.2
    exact (hp n).elim h₁.not_ge h₂.not_ge
  have aux_sym_4634 : ∀ (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ],
      ρ.real (Ici c ×ˢ univ ∪ univ ×ˢ Ici c') + ρ.real (Ici c ×ˢ Ici c') =
        (ρ.map Prod.fst).real (Ici c) + (ρ.map Prod.snd).real (Ici c') := fun ρ _ => by
    rw [map_measureReal_apply measurable_fst measurableSet_Ici, map_measureReal_apply measurable_snd measurableSet_Ici,
      ← prod_univ, ← univ_prod, ← measureReal_union_add_inter (MeasurableSet.univ.prod measurableSet_Ici),
      prod_inter_prod, inter_univ, univ_inter]
  have h₁ := aux_sym_4634 μ
  have h₂ := aux_sym_4634 ν
  rw [fst, snd] at h₁
  linarith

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
  refine (aux_eq_lem_1841 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).ge
  have h₁ := aux_sym_4634 (U ⊓ V) (U' ⊓ V)
  rw [← inf_inf_distrib_right, h.mul _ hU _ hV, h.mul _ hU' _ hV, h.mul _ (𝒜.inf_mem hU hU') _ hV] at h₁
  rw [h.mul _ (𝒜.sup_mem hU hU') _ hV, eq_sub_of_add_eq h₁, eq_sub_of_add_eq (aux_sym_4634 U U')]
  exact le_of_eq (by ring)

variable {y y' z z' : aux_sym_6440 L} (hy : ∀ a, y.step a ∈ 𝒜) (hz : ∀ a, z.step a ∈ ℬ)
include hy hz

theorem prod_eq_lem_18 : aux_decl_825 y z = y.aux_decl_3.prod z.aux_decl_3 :=
  eq_of_measure_lem_10 y z fun a b => by rw [measureReal_prod_prod, aux_eq_lem_3850, aux_eq_lem_3850, h.mul _ (hy a) _ (hz b)]

variable (hy' : ∀ a, y'.step a ∈ 𝒜) (hz' : ∀ a, z'.step a ∈ ℬ)
include hy' hz'

theorem i_union_prod_le_of_finset_lem {J : Type*} (s : Finset J) {U V : J → L} {A B : J → Set (ℝ × ℝ)} (hU : ∀ j, AuxNs38 y y' (U j) (A j))
    (hV : ∀ j, AuxNs38 z z' (V j) (B j)) {W : L} (hW : ∀ j ∈ s, U j ⊓ V j ≤ W) {U₀ aux_sym_6559 aux_sym_10141 : L}
    {A₀ aux_sym_10112 aux_sym_1872 : Set (ℝ × ℝ)} (h₀ : AuxNs38 y y' U₀ A₀) (hp : AuxNs38 z z' aux_sym_6559 aux_sym_10112) (hm : AuxNs38 z z' aux_sym_10141 aux_sym_1872)
    (h_step_44149 : U₀ ⊓ aux_sym_6559 ≤ W) :
    ((aux_decl_825 y y').prod (aux_decl_825 z z')).real ((A₀ ×ˢ univ ∪ ⋃ j ∈ s, A j ×ˢ B j) ∩ univ ×ˢ (aux_sym_10112 \ aux_sym_1872)) ≤
      rel (W ⊓ aux_sym_6559) aux_sym_10141 := by
  classical
  have aux_sym_9163 : ∀ {U A}, AuxNs38 y y' U A → U ∈ 𝒜 := fun k => k.aux_sym_208 h.bot h.top hy hy'
  have h_step_6001 : ∀ {V B}, AuxNs38 z z' V B → V ∈ ℬ := fun k => k.aux_sym_208 h.bot' h.top' hz hz'
  induction s using Finset.induction_on generalizing U₀ aux_sym_6559 aux_sym_10141 A₀ aux_sym_10112 aux_sym_1872 with
  | empty =>
    refine le_trans (le_of_eq ?_) (aux_le_lem_5168 (le_inf h_step_44149 inf_le_right) aux_sym_10141)
    have split := measureReal_inter_add_sdiff (μ := aux_decl_825 z z') (s := aux_sym_10112) hm.measurable_lem_2 (measure_ne_top _ _)
    rw [rel, inf_assoc, h.mul _ (aux_sym_9163 h₀) _ (h_step_6001 hp), h.mul _ (aux_sym_9163 h₀) _ (h_step_6001 (hp.aux_decl_208 hm)), h₀.aux_lem_611,
      hp.aux_lem_611, (hp.aux_decl_208 hm).aux_lem_611, ← split]
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty, prod_inter_prod, inter_univ,
      univ_inter, measureReal_prod_prod]
    ring
  | insert j s _ ih =>
    have hW' : ∀ i ∈ s, U i ⊓ V i ≤ W := fun i hi => hW i (Finset.mem_insert_of_mem hi)
    have inside := ih hW' (h₀.aux_decl_213 (hU j)) (hp.aux_decl_208 (hV j)) hm
      ((h.aux_le_lem_21 (aux_sym_9163 h₀) (aux_sym_9163 (hU j)) (h_step_6001 (hp.aux_decl_208 (hV j)))).trans (sup_le
        ((inf_le_inf_left _ inf_le_left).trans h_step_44149)
        ((inf_le_inf_left _ inf_le_right).trans (hW j (Finset.mem_insert_self j s)))))
    have aux_sym_9187 := ih hW' h₀ hp (hm.aux_decl_213 (hV j)) h_step_44149
    have aux_sym_9525 := aux_le_lem_10552 (W ⊓ aux_sym_6559) aux_sym_10141 (V j)
    refine le_trans (le_trans (measureReal_mono ?_) (measureReal_union_le _ _)) ((add_le_add inside aux_sym_9187).trans ?_)
    · rintro ⟨p, q⟩
      rw [Finset.set_biUnion_insert]
      simp only [mem_inter_iff, mem_union, mem_prod, mem_univ, Set.mem_sdiff, true_and, and_true]
      tauto
    · simp only [rel]
      rw [show W ⊓ (aux_sym_6559 ⊓ V j) ⊓ aux_sym_10141 = W ⊓ aux_sym_6559 ⊓ (aux_sym_10141 ⊓ V j) by ac_rfl, ← inf_assoc W aux_sym_6559 (V j)]
      linarith

theorem i_union_prod_le_lem {J : Type*} [Countable J] (p q : J → auxDef_98) {W : L}
    (hW : ∀ j, aux_sym_161 y y' (p j) ⊓ aux_sym_161 z z' (q j) ≤ W) :
    ((aux_decl_825 y y').prod (aux_decl_825 z z')).real (⋃ j, aux_sym_1413 (p j) ×ˢ aux_sym_1413 (q j)) ≤ val W :=
  i_union_le_of_measurable_measure_lem fun s => by
    have := h.i_union_prod_le_of_finset_lem hy hz hy' hz' s (fun j => .aux_lem_25198 (p j)) (fun j => .aux_lem_25198 (q j)) (fun j _ => hW j)
      .aux_decl_417 .top .aux_decl_417 (inf_le_left.trans bot_le)
    simpa [rel, aux_sym_7861.val_bot] using this

theorem prod_le_lem_12 (c c' : ℝ) :
    ((aux_decl_825 y y').prod (aux_decl_825 z z')).real ((fun r => r.1 + r.2) ⁻¹' Ioi c ×ˢ Ioi c') ≤
      val ((y ⊞₂ z).step c ⊓ (y' ⊞₂ z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.i_union_prod_le_lem hy hz hy' hz' (J := ℚ × ℚ)
    (fun a => (((a.1 : ℝ) : WithBot ℝ), ((a.2 : ℝ) : WithBot ℝ)))
    (fun a => (((c - a.1 : ℝ) : WithBot ℝ), ((c' - a.2 : ℝ) : WithBot ℝ))) fun a => ?_)
  · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1 + r.2.1 from hr.1))
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2 + r.2.2 from hr.2))
    refine mem_iUnion.2 ⟨(a, b), ?_⟩
    simp only [aux_sym_1413, aux_eq_lem_13907, mem_prod, mem_Ici]
    exact ⟨⟨ha'.le, hb'.le⟩, by linarith, by linarith⟩
  · simp only [aux_sym_161, aux_eq_lem_12696]
    rw [inf_inf_inf_comm]
    exact inf_le_inf (by simpa using aux_le_lem_6193 y z a.1 (c - a.1))
      (by simpa using aux_le_lem_6193 y' z' a.2 (c' - a.2))

theorem prod_le_lem_31 (c c' : ℝ) :
    ((aux_decl_825 y y').prod (aux_decl_825 z z')).real ((fun r => r.1 + r.2) ⁻¹' (Ioi c ×ˢ univ ∪ univ ×ˢ Ioi c')) ≤
      val ((y ⊞₂ z).step c ⊔ (y' ⊞₂ z').step c') := by
  refine le_trans (measureReal_mono fun r hr => ?_) (h.i_union_prod_le_lem hy hz hy' hz' (J := ℚ ⊕ ℚ)
    (Sum.elim (fun a => (((a : ℝ) : WithBot ℝ), ⊥)) fun a => (⊥, ((a : ℝ) : WithBot ℝ)))
    (Sum.elim (fun a => (((c - a : ℝ) : WithBot ℝ), ⊥)) fun a => (⊥, ((c' - a : ℝ) : WithBot ℝ))) ?_)
  · rcases hr with hr | hr
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c < r.1.1 + r.2.1 from hr.1))
      refine mem_iUnion.2 ⟨.inl a, ?_⟩
      simp only [Sum.elim_inl, aux_sym_1413, aux_eq_lem_13907, aux_eq_lem_14491, mem_prod, mem_Ici, mem_univ, and_true]
      exact ⟨ha'.le, by linarith⟩
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_iff_lt_add.2 (show c' < r.1.2 + r.2.2 from hr.2))
      refine mem_iUnion.2 ⟨.inr a, ?_⟩
      simp only [Sum.elim_inr, aux_sym_1413, aux_eq_lem_13907, aux_eq_lem_14491, mem_prod, mem_Ici, mem_univ, true_and]
      exact ⟨ha'.le, by linarith⟩
  · rintro (a | a)
    · exact le_sup_of_le_left (by simpa [aux_sym_161] using aux_le_lem_6193 y z a (c - a))
    · exact le_sup_of_le_right (by simpa [aux_sym_161] using aux_le_lem_6193 y' z' a (c' - a))

theorem aux_eq_lem_11724 : aux_decl_825 (y ⊞₂ z) (y' ⊞₂ z') = ((aux_decl_825 y y').prod (aux_decl_825 z z')).map fun r => r.1 + r.2 := by
  have add : Measurable fun r : (ℝ × ℝ) × ℝ × ℝ => r.1 + r.2 := measurable_add
  refine eq_of_measure_lem_12 ?_ ?_ (fun c c' => ?_) fun c c' => ?_
  · rw [aux_eq_lem_11641, aux_eq_lem_12986, h.prod_eq_lem_18 hy hz, ← aux_eq_lem_11641 y y', ← aux_eq_lem_11641 z z',
      Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map measurable_add (measurable_fst.prodMap measurable_fst), Measure.map_map measurable_fst add]
    rfl
  · rw [aux_eq_lem_6242, aux_eq_lem_12986, h.prod_eq_lem_18 hy' hz', ← aux_eq_lem_6242 y y', ← aux_eq_lem_6242 z z',
      Measure.map_prod_map _ _ measurable_snd measurable_snd,
      Measure.map_map measurable_add (measurable_snd.prodMap measurable_snd), Measure.map_map measurable_snd add]
    rfl
  · rw [map_measureReal_apply add (measurableSet_Ioi.prod measurableSet_Ioi), aux_eq_lem_1601]
    exact h.prod_le_lem_12 hy hz hy' hz' c c'
  · have shape := ((AuxNs38.aux_lem_25198 (x := y ⊞₂ z) (y := y' ⊞₂ z') (c, ⊥)).aux_decl_213 (.aux_lem_25198 (⊥, c'))).aux_lem_611
    simp only [aux_sym_161, aux_sym_1413, aux_eq_lem_12696, aux_eq_lem_11624, inf_top_eq, top_inf_eq, aux_eq_lem_13907, aux_eq_lem_14491] at shape
    rw [map_measureReal_apply add ((measurableSet_Ioi.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ioi)),
      ← shape]
    exact h.prod_le_lem_31 hy hz hy' hz' c c'

theorem dist_eq_lem_39 (hm : aux_sym_127 L = 1) (h0 : y.aux_sym_181 = y'.aux_sym_181) :
    dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 := by
  have aux_sym_10912 : ∀ x x' : aux_sym_6440 L, IsProbabilityMeasure (aux_decl_825 x x') := fun x x' =>
    isProbabilityMeasure_iff_real.2 (by rw [aux_eq_lem_11026, hm])
  have mem : ∀ x x' : aux_sym_6440 L, MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (aux_decl_825 x x') := fun x x' =>
    (aux_lem_11108 x x').sub (aux_lem_1879 x x')
  have zero : ∫ p, (p.1 - p.2) ∂aux_decl_825 y y' = 0 := by
    rw [integral_sub (integrable_lem_87 y y') (integrable_lem_50 y y'), ← integral_eq_lem_109, ← integral_eq_lem_87, h0, sub_self]
  have i₁ := (mem y y').integrable_sq.comp_fst (aux_decl_825 z z')
  have i₂ := (mem z z').integrable_sq.comp_snd (aux_decl_825 y y')
  have i₃ := (((mem y y').integrable one_le_two).mul_prod ((mem z z').integrable one_le_two)).const_mul 2
  rw [aux_sym_4449, aux_sym_4449, aux_sym_4449, h.aux_eq_lem_11724 hy hz hy' hz', integral_map (by fun_prop) (by fun_prop)]
  calc _ = ∫ r, ((r.1.1 - r.1.2) ^ 2 + (r.2.1 - r.2.2) ^ 2 + 2 * ((r.1.1 - r.1.2) * (r.2.1 - r.2.2)))
        ∂(aux_decl_825 y y').prod (aux_decl_825 z z') :=
        integral_congr_ae (.of_forall fun r => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    _ = _ := by
      rw [integral_add (by exact i₁.add i₂) i₃, integral_add i₁ i₂, integral_const_mul,
        integral_prod_mul (fun p : ℝ × ℝ => p.1 - p.2) fun p : ℝ × ℝ => p.1 - p.2, zero,
        integral_fun_fst fun p : ℝ × ℝ => (p.1 - p.2) ^ 2, integral_fun_snd fun p : ℝ × ℝ => (p.1 - p.2) ^ 2]
      simp
end AuxNs2505

end aux_sym_4249
