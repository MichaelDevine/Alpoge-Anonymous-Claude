module

public import Proofs.Measure.MeasurableMeasureSubgroup

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace aux_sym_4249.AuxNs1028

section AuxNs1889
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]

theorem le_of_measure_lem_7 {p q : Measure α} [IsProbabilityMeasure p] [IsProbabilityMeasure q] {ε : ℝ}
    (h : ∀ A, p.real A ≤ q.real A + ε) : aux_sym_5955 p q ≤ ε := by
  refine ciSup_le fun A => abs_sub_le_iff.2 ⟨by linarith [h A], ?_⟩
  have hc := h Aᶜ
  rw [probReal_compl_eq_one_sub (MeasurableSet.of_discrete),
    probReal_compl_eq_one_sub (MeasurableSet.of_discrete)] at hc
  linarith

theorem aux_eq_lem_7170 {A : Set α} (hA : A.Finite) (S : Set α) :
    (uniformOn A).real S = ((A ∩ S).ncard : ℝ) / A.ncard := by
  have hS : (A ∩ S).Finite := hA.inter_of_left S
  rw [measureReal_def, uniformOn, cond_apply MeasurableSet.of_discrete, Measure.count_apply_finite _ hA,
    Measure.count_apply_finite _ hS, Set.ncard_eq_toFinset_card _ hA, Set.ncard_eq_toFinset_card _ hS]
  simp [div_eq_inv_mul]

theorem aux_le_lem_9170 {A B : Set α} (hA : A.Finite) (hB : B.Finite) (hA' : A.Nonempty) (hB' : B.Nonempty)
    {d : ℝ} (h₁ : ((A \ B).ncard : ℝ) ≤ d) (h₂ : ((B \ A).ncard : ℝ) ≤ d) :
    aux_sym_5955 (uniformOn A) (uniformOn B) ≤ 2 * d / A.ncard := by
  have := isProbabilityMeasure_uniformOn hA hA'
  have := isProbabilityMeasure_uniformOn hB hB'
  have ha : (0 : ℝ) < A.ncard := by exact_mod_cast (Set.ncard_pos hA).2 hA'
  have hb : (0 : ℝ) < B.ncard := by exact_mod_cast (Set.ncard_pos hB).2 hB'
  refine le_of_measure_lem_7 fun S => ?_
  rw [aux_eq_lem_7170 hA, aux_eq_lem_7170 hB]
  have e₁ : ((A ∩ S).ncard : ℝ) ≤ (B ∩ S).ncard + d := by
    have : (A ∩ S).ncard ≤ (B ∩ S).ncard + (A \ B).ncard :=
      (Set.ncard_le_ncard (by intro x hx; by_cases x ∈ B <;> simp_all)
        ((hB.inter_of_left S).union (hA.sdiff))).trans (Set.ncard_union_le _ _)
    have : ((A ∩ S).ncard : ℝ) ≤ (B ∩ S).ncard + (A \ B).ncard := by exact_mod_cast this
    linarith
  have e₂ : (B.ncard : ℝ) ≤ A.ncard + d := by
    have : B.ncard ≤ A.ncard + (B \ A).ncard :=
      (Set.ncard_le_ncard (by intro x hx; by_cases x ∈ A <;> simp_all)
        (hA.union (hB.sdiff))).trans (Set.ncard_union_le _ _)
    have : (B.ncard : ℝ) ≤ A.ncard + (B \ A).ncard := by exact_mod_cast this
    linarith
  have e₃ : ((B ∩ S).ncard : ℝ) ≤ B.ncard := by exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left hB
  have hd : 0 ≤ d := le_trans (Nat.cast_nonneg _) h₁
  have e₄ : ((B ∩ S).ncard : ℝ) / A.ncard ≤ (B ∩ S).ncard / B.ncard + d / A.ncard := by
    rw [div_add_div _ _ hb.ne' ha.ne', div_le_div_iff₀ ha (mul_pos hb ha)]
    have h0 : (0 : ℝ) ≤ (B ∩ S).ncard := Nat.cast_nonneg _
    have : ((B ∩ S).ncard : ℝ) * B.ncard ≤ (B ∩ S).ncard * A.ncard + B.ncard * d := by nlinarith
    nlinarith
  have e₅ : ((A ∩ S).ncard : ℝ) / A.ncard ≤ ((B ∩ S).ncard + d) / A.ncard := by gcongr
  rw [add_div] at e₅
  have : 2 * d / A.ncard = d / A.ncard + d / A.ncard := by ring
  linarith

theorem aux_eq_lem_10241 {A : Set α} (hA : A.Finite) {f : α → β} (hf : Function.Injective f) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply (Measurable.of_discrete) hS, aux_eq_lem_7170 hA,
    aux_eq_lem_7170 (hA.image f), ← Set.image_inter_preimage, Set.ncard_image_of_injective _ hf,
    Set.ncard_image_of_injective _ hf]

theorem aux_eq_lem_12440 {A : Set α} (hA : A.Finite) (a : α) [Decidable (a ∈ A)] :
    (uniformOn A).real {a} = if a ∈ A then 1 / (A.ncard : ℝ) else 0 := by
  rw [aux_eq_lem_7170 hA]
  split_ifs with h
  · simp [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.2 h)]
  · simp [Set.inter_singleton_eq_empty.2 h]

theorem prod_eq_lem_111 [Countable α] [Countable β] {A : Set α} {B : Set β} (hA : A.Finite) (hB : B.Finite) :
    (uniformOn A).prod (uniformOn B) = uniformOn (A ×ˢ B) := by
  classical
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, aux_eq_lem_12440 (hA.prod hB), ← Set.singleton_prod_singleton,
    measureReal_prod_prod, aux_eq_lem_12440 hA, aux_eq_lem_12440 hB, Set.ncard_prod]
  by_cases h : c.1 ∈ A <;> by_cases h' : c.2 ∈ B <;> simp [h, h', mul_comm]

theorem prod_le_of_measure_lem_5 [Countable α] [Countable β] (p p' : Measure α) (q : Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : β → α → α) (aux_sym_8494 : Set β) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ v ∉ aux_sym_8494, aux_sym_5955 (p.map (f v)) p' ≤ ε) :
    aux_sym_5955 ((p.prod q).map fun c => (f c.2 c.1, c.2)) (p'.prod q) ≤ ε + q.real aux_sym_8494 := by
  refine le_of_measure_lem_7 fun A => ?_
  have key : ((p.prod q).map fun c => (f c.2 c.1, c.2)) A ≤ (p'.prod q) A + (ENNReal.ofReal ε + q aux_sym_8494) := by
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      Measure.prod_apply_symm MeasurableSet.of_discrete, Measure.prod_apply_symm MeasurableSet.of_discrete]
    have e : ENNReal.ofReal ε + q aux_sym_8494 = ∫⁻ v, ENNReal.ofReal ε + aux_sym_8494.indicator 1 v ∂q := by
      rw [lintegral_add_left Measurable.of_discrete, lintegral_indicator_one MeasurableSet.of_discrete]
      simp
    rw [e, ← lintegral_add_left Measurable.of_discrete]
    refine lintegral_mono fun v => ?_
    by_cases aux_sym_6589 : v ∈ aux_sym_8494
    · simp only [Set.indicator_of_mem aux_sym_6589, Pi.one_apply]
      exact prob_le_one.trans (le_add_left le_add_self)
    · have h1 := (abs_sub_le_iff.1 ((aux_le_lem_4699 (p.map (f v)) p' ((fun x => (x, v)) ⁻¹' A)).trans (h v aux_sym_6589))).1
      rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete, sub_le_iff_le_add'] at h1
      have h2 := ENNReal.ofReal_le_ofReal h1
      rw [ENNReal.ofReal_add measureReal_nonneg hε, ofReal_measureReal, ofReal_measureReal] at h2
      simp only [Set.indicator_of_notMem aux_sym_6589, add_zero]
      exact h2
  have h2 := ENNReal.toReal_mono (by finiteness) key
  rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal hε] at h2

omit [DiscreteMeasurableSpace α] in
theorem measure_eq_lem_5 {σ τ : Type} [Fintype σ] [Fintype τ] (μ : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    (e : τ ↪ σ) : (Measure.pi μ).map (fun x b => x (e b)) = Measure.pi fun b => μ (e b) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).precomp e.injective
  rw [iIndepFun_iff_map_fun_eq_pi_map fun b => (measurable_pi_apply _).aemeasurable] at h
  rw [h]
  congr 1
  funext b
  exact (measurePreserving_eval μ (e b)).map_eq
end AuxNs1889

section Box
noncomputable abbrev measureDef_15 (u : ℤ) : Measure ℤ := uniformOn (Set.Ico (0 : ℤ) u)

theorem aux_lem_26072 {u : ℤ} (hu : 1 ≤ u) : IsProbabilityMeasure (measureDef_15 u) :=
  isProbabilityMeasure_uniformOn (Set.finite_Ico _ _) ⟨0, le_rfl, hu⟩

private theorem exp_le_lem_62 (z : ℝ) : 0 ≤ ⌊Real.exp z⌋ := Int.floor_nonneg.2 (Real.exp_pos z).le

private theorem exp_le_lem_223 (z : ℝ) : Real.exp z ≤ (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard := by
  have h0 := exp_le_lem_62 z
  have h1 := Int.lt_floor_add_one (Real.exp z)
  have h2 : (((Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard : ℤ) : ℝ) = ((2 * ⌊Real.exp z⌋ + 1 : ℤ) : ℝ) := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc_of_le _ _ (by omega)]
    congr 1
    ring
  have h3 : (0 : ℝ) ≤ ⌊Real.exp z⌋ := by exact_mod_cast h0
  push_cast at h2
  linarith

private theorem aux_le_lem_2377 {S : Set ℤ} {a d : ℤ} (hd : 0 ≤ d) (h : S ⊆ Set.Ico a (a + d)) :
    (S.ncard : ℝ) ≤ d := by
  have h1 := Set.ncard_le_ncard h (Set.finite_Ico _ _)
  have h2 : ((Set.Ico a (a + d)).ncard : ℤ) = d := by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico_of_le _ _ (by omega)]
    ring
  have : (S.ncard : ℤ) ≤ d := by omega
  exact_mod_cast this

private theorem exp_le_lem_99 {z : ℝ} {B : Set ℤ} (hB : B.Finite) (hB' : B.Nonempty) {d : ℝ}
    (h₁ : ((Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋ \ B).ncard : ℝ) ≤ d)
    (h₂ : ((B \ Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard : ℝ) ≤ d) :
    aux_sym_5955 (aux_decl_805 z) (uniformOn B) ≤ 2 * d / Real.exp z := by
  have h0 := exp_le_lem_62 z
  have hd : 0 ≤ d := le_trans (Nat.cast_nonneg _) h₁
  refine (aux_le_lem_9170 (Set.finite_Icc _ _) hB ⟨0, by simp [h0]⟩ hB' h₁ h₂).trans ?_
  gcongr
  exact exp_le_lem_223 z

theorem exp_le_lem_349 (z : ℝ) (m : ℤ) : aux_sym_5955 ((aux_decl_805 z).map (· + m)) (aux_decl_805 z) ≤ 2 * |(m : ℝ)| / Real.exp z := by
  have h0 := exp_le_lem_62 z
  rw [eq_of_measure_lem_4, aux_decl_805, aux_eq_lem_10241 (Set.finite_Icc _ _) (add_left_injective m), Set.image_add_const_Icc,
    ← Int.cast_abs]
  refine exp_le_lem_99 (Set.finite_Icc _ _) ⟨m, by simp [h0]⟩ ?_ ?_
  · rcases le_total 0 m with hm | hm
    · refine aux_le_lem_2377 (a := -⌊Real.exp z⌋) (abs_nonneg m) fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, abs_of_nonneg hm] at hx ⊢
      omega
    · refine aux_le_lem_2377 (a := ⌊Real.exp z⌋ + m + 1) (abs_nonneg m) fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, abs_of_nonpos hm] at hx ⊢
      omega
  · rcases le_total 0 m with hm | hm
    · refine aux_le_lem_2377 (a := ⌊Real.exp z⌋ + 1) (abs_nonneg m) fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, abs_of_nonneg hm] at hx ⊢
      omega
    · refine aux_le_lem_2377 (a := -⌊Real.exp z⌋ + m) (abs_nonneg m) fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, abs_of_nonpos hm] at hx ⊢
      omega

noncomputable abbrev measureLogProdDef (z : ℝ) (u : ℕ) : Measure (ℤ × ℤ) := (aux_decl_805 (z - Real.log u)).prod (measureDef_15 u)

theorem aux_lem_15130 (z : ℝ) {u : ℕ} (hu : 1 ≤ u) : IsProbabilityMeasure (measureLogProdDef z u) := by
  have := aux_lem_26072 (u := u) (by exact_mod_cast hu)
  infer_instance

private theorem measure_exp_le_lem_2 (z : ℝ) {u : ℕ} (hu : 1 ≤ u) : ∃ ρ : Measure ℤ, IsProbabilityMeasure ρ ∧
    ρ.map (fun x => (x / (u : ℤ), x % (u : ℤ))) = measureLogProdDef z u ∧ aux_sym_5955 (aux_decl_805 z) ρ ≤ 2 * u / Real.exp z := by
  have h0 := exp_le_lem_62 z
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have hM : ⌊Real.exp (z - Real.log u)⌋ = ⌊Real.exp z⌋ / u := by
    rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hu), Int.floor_div_natCast]
  set M := ⌊Real.exp z⌋ with h_step_20107
  have hq : 0 ≤ M / u := Int.ediv_nonneg h0 hu'.le
  have aux_sym_2075 := Int.mul_ediv_add_emod M u
  have hr0 := Int.emod_nonneg M hu'.ne'
  have hr1 := Int.emod_lt_of_pos M hu'
  have aux_sym_8036 : (Set.Ico (-(u * (M / u))) (u * (M / u) + u) : Set ℤ).Nonempty :=
    ⟨0, by constructor <;> nlinarith [mul_nonneg hu'.le hq]⟩
  refine ⟨uniformOn (Set.Ico (-(u * (M / u))) (u * (M / u) + u)),
    isProbabilityMeasure_uniformOn (Set.finite_Ico _ _) aux_sym_8036, ?_, ?_⟩
  · have hinj : Function.Injective fun x : ℤ => (x / (u : ℤ), x % (u : ℤ)) := fun x y hxy => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
      rw [← Int.mul_ediv_add_emod x u, ← Int.mul_ediv_add_emod y u, h1, h2]
    rw [aux_eq_lem_10241 (Set.finite_Ico _ _) hinj, measureLogProdDef, aux_decl_805, hM,
      prod_eq_lem_111 (Set.finite_Icc _ _) (Set.finite_Ico _ _)]
    congr 1
    ext ⟨a, b⟩
    simp only [Set.mem_image, Set.mem_Ico, Set.mem_prod, Set.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl, rfl⟩
      refine ⟨⟨?_, ?_⟩, Int.emod_nonneg x hu'.ne', Int.emod_lt_of_pos x hu'⟩
      · rw [Int.le_ediv_iff_mul_le hu']
        linarith
      · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hu']
        linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨b + u * a, ⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
      · rw [Int.add_mul_ediv_left _ _ hu'.ne', Int.ediv_eq_zero_of_lt h3 h4, zero_add]
      · rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h3 h4]
  · rw [← Int.cast_natCast u]
    refine exp_le_lem_99 (Set.finite_Ico _ _) aux_sym_8036 ?_ ?_
    · refine aux_le_lem_2377 (a := -M) hu'.le fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, ← h_step_20107] at hx ⊢
      omega
    · refine aux_le_lem_2377 (a := M + 1) hu'.le fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, ← h_step_20107] at hx ⊢
      omega

theorem exp_le_lem_30 (z : ℝ) {u : ℕ} (hu : 1 ≤ u) :
    aux_sym_5955 ((aux_decl_805 z).map fun x => (x / (u : ℤ), x % (u : ℤ))) (measureLogProdDef z u) ≤ 2 * u / Real.exp z := by
  obtain ⟨ρ, _, h₁, h₂⟩ := measure_exp_le_lem_2 z hu
  rw [← h₁]
  exact (aux_le_lem_1140 _ _ _).trans h₂

theorem exp_le_lem_335 (z : ℝ) {u : ℕ} (hu : 1 ≤ u) :
    aux_sym_5955 ((measureLogProdDef z u).map fun c => (u : ℤ) * c.1 + c.2) (aux_decl_805 z) ≤ 2 * u / Real.exp z := by
  obtain ⟨ρ, _, h₁, h₂⟩ := measure_exp_le_lem_2 z hu
  rw [← h₁, Measure.map_map Measurable.of_discrete Measurable.of_discrete, eq_of_measure_lem_4]
  have : ((fun c : ℤ × ℤ => (u : ℤ) * c.1 + c.2) ∘ fun x => (x / (u : ℤ), x % (u : ℤ))) = id :=
    funext fun x => Int.mul_ediv_add_emod x u
  rwa [this, Measure.map_id]

theorem exp_log_le_lem_68 (z : ℝ) {u : ℕ} (hu : 1 ≤ u) :
    aux_sym_5955 ((aux_decl_805 z).map fun x => x / (u : ℤ)) (aux_decl_805 (z - Real.log u)) ≤ 2 * u / Real.exp z := by
  have := aux_lem_26072 (u := u) (by exact_mod_cast hu)
  have h := (aux_le_lem_1140 _ _ Prod.fst).trans (exp_le_lem_30 z hu)
  rwa [Measure.map_map Measurable.of_discrete Measurable.of_discrete, Measure.map_fst_prod, measure_univ,
    one_smul] at h

theorem exp_le_lem_286 (z : ℝ) {u : ℕ} (hu : 1 ≤ u) :
    aux_sym_5955 ((aux_decl_805 z).map fun x => x % (u : ℤ)) (measureDef_15 u) ≤ 2 * u / Real.exp z := by
  have := aux_lem_26072 (u := u) (by exact_mod_cast hu)
  have h := (aux_le_lem_1140 _ _ Prod.snd).trans (exp_le_lem_30 z hu)
  rwa [Measure.map_map Measurable.of_discrete Measurable.of_discrete, Measure.map_snd_prod, measure_univ,
    one_smul] at h

theorem eq_of_measure_lem (p : Measure ℤ) [IsProbabilityMeasure p] : p.map (fun x => x % (1 : ℤ)) = measureDef_15 1 := by
  have h : Set.Ico (0 : ℤ) 1 = {0} := by ext x; simp only [Set.mem_Ico, Set.mem_singleton_iff]; omega
  simp only [Int.emod_one, Measure.map_const, measure_univ, one_smul, measureDef_15, h]
  ext S hS
  classical
  rw [uniformOn_singleton, Measure.dirac_apply, Set.indicator_apply]
  rfl

theorem measure_sum_le_lem {σ : Type} [Fintype σ] (z : σ → ℝ) (Q : σ → ℕ) (hQ : ∀ α, 1 ≤ Q α) :
    aux_sym_5955 ((Measure.pi fun α => aux_decl_805 (z α)).map fun x α => x α % (Q α : ℤ)) (Measure.pi fun α => measureDef_15 (Q α)) ≤
      ∑ α, aux_sym_5955 ((aux_decl_805 (z α)).map fun x => x % (Q α : ℤ)) (measureDef_15 (Q α)) := by
  have := fun α => aux_lem_26072 (u := Q α) (by exact_mod_cast hQ α)
  rw [Measure.pi_map_pi (f := fun α (x : ℤ) => x % (Q α : ℤ)) fun _ => Measurable.of_discrete.aemeasurable]
  exact measure_sum_le_lem_4 _ _
end Box

end aux_sym_4249.AuxNs1028
