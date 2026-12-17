module

public import Proofs.Measure.MeasurableMeasureIntegrableEqZero

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.Flat
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g h : Ω → ℝ} {x y z : aux_sym_6440 L} {A B : Set Ω} {S T : L}

theorem aux_sym_9005 (hx : Φ.Rep f x) : aux_sym_2804 x ^ 2 = ∫ ω, f ω ^ 2 ∂ν := by
  rw [← aux_sym_2604, Φ.aux_sym_4277 hx hx]
  simp only [sq]

theorem aux_sym_4449 (hx : Φ.Rep f x) (hy : Φ.Rep g y) : dist x y ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂ν := by
  have i₁ := (Φ.memLp hx).integrable_sq
  have i₂ := (Φ.memLp hy).integrable_sq
  have i₃ : Integrable (fun ω => 2 * (f ω * g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄ : Integrable (fun ω => f ω ^ 2 + g ω ^ 2) ν := i₁.add i₂
  rw [dist_lem, aux_sym_9005 hx, aux_sym_9005 hy, Φ.aux_sym_4277 hx hy, ← integral_add i₁ i₂, ← integral_const_mul,
    ← integral_sub i₄ i₃]
  congr 1
  ext ω
  ring

theorem aux_lem_392 (hx : Φ.Rep f x) (hy : Φ.Rep f y) : x = y := by
  simpa using aux_sym_4449 hx hy

theorem aux_sym_256 (Φ : Flat L ν) : Φ.Rep (fun _ => 0) 0 := by
  obtain ⟨x, hx⟩ := Φ.ex (f := fun _ => 0) measurable_const MemLp.zero'
  simpa using Φ.smul 0 hx

theorem aux_eq_lem_9729 (Φ : Flat L ν) : ν.real univ = aux_sym_127 L := by
  rw [← aux_eq_lem_8542 0, Φ.law Φ.aux_sym_256, map_measureReal_apply measurable_const .univ, preimage_univ]

theorem aux_lem_33439 (hx : Φ.Rep f x) (a : ℝ) : val (x.step a) = ν.real (f ⁻¹' Ici a) := by
  rw [← aux_eq_lem_3850, Φ.law hx, map_measureReal_apply (Φ.aux_sym_8596 hx) measurableSet_Ici]

theorem integral_eq_lem_42 (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) : ∫ t, F t ∂x.aux_decl_3 = ∫ ω, F (f ω) ∂ν := by
  rw [Φ.law hx, integral_map (Φ.aux_sym_8596 hx).aemeasurable hF.aestronglyMeasurable]

theorem integrable_lem_68 (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    Integrable F x.aux_decl_3 ↔ Integrable (fun ω => F (f ω)) ν := by
  rw [Φ.law hx, integrable_map_measure hF.aestronglyMeasurable (Φ.aux_sym_8596 hx).aemeasurable]
  rfl

structure aux_sym_9184 (Φ : Flat L ν) (A : Set Ω) (S : L) : Prop where
  aux_sym_8596 : MeasurableSet A
  rep : Φ.Rep (A.indicator 1) (aux_sym_294 S)

theorem aux_sym_9184.aux_sym_4277 (hS : Φ.aux_sym_9184 A S) (hx : Φ.Rep f x) : aux_sym_6129 (aux_sym_294 S) x = ∫ ω in A, f ω ∂ν := by
  rw [Φ.aux_sym_4277 hS.rep hx, ← integral_indicator hS.aux_sym_8596]
  simp only [← indicator_mul_left, Pi.one_apply, one_mul]

theorem aux_sym_9184.aux_eq_lem_196 (hS : Φ.aux_sym_9184 A S) (hT : Φ.aux_sym_9184 B T) : val (S ⊓ T) = ν.real (A ∩ B) := by
  rw [← aux_eq_lem_4130, hS.aux_sym_4277 hT.rep, integral_indicator_one hT.aux_sym_8596, measureReal_restrict_apply hT.aux_sym_8596, inter_comm]

theorem aux_sym_9184.aux_lem_611 (hS : Φ.aux_sym_9184 A S) : val S = ν.real A := by simpa using hS.aux_eq_lem_196 hS

theorem aux_sym_9184.mono (hS : Φ.aux_sym_9184 A S) (hT : Φ.aux_sym_9184 B T) (h : A ⊆ B) : S ≤ T :=
  inf_eq_left.1 (AuxStruct315.aux_eq_lem_1841 inf_le_left (by rw [hS.aux_eq_lem_196 hT, inter_eq_left.2 h, hS.aux_lem_611]))

variable [IsFiniteMeasure ν]
theorem aux_lem_13146 (Φ : Flat L ν) (hA : MeasurableSet A) : ∃ S, Φ.aux_sym_9184 A S := by
  obtain ⟨x, hx⟩ := Φ.ex (measurable_one.indicator hA) ((memLp_const (1 : ℝ)).indicator hA)
  refine ⟨x.step 1, hA, ?_⟩
  have one : ∀ {a : ℝ}, 0 < a → a ≤ 1 → A.indicator (1 : Ω → ℝ) ⁻¹' Ici a = A := fun h₀ h₁ => by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω, h₀, h₁]
  have range : ∀ ω, A.indicator (1 : Ω → ℝ) ω ∈ Icc (0 : ℝ) 1 := fun ω => by by_cases hω : ω ∈ A <;> simp [hω]
  convert hx
  ext1
  funext a
  rcases le_or_gt a 0 with h₀ | h₀
  · rw [aux_eq_lem_13615 _ h₀, eq_comm]
    refine aux_sym_7861.aux_eq_lem_10454 ?_
    rw [aux_lem_33439 hx, eq_univ_of_forall (s := _ ⁻¹' Ici a) fun ω => h₀.trans (range ω).1, Φ.aux_eq_lem_9729]
  rcases le_or_gt a 1 with h₁ | h₁
  · rw [aux_eq_lem_7326 _ h₀ h₁]
    exact AuxStruct315.aux_eq_lem_1841 (x.anti h₁) (by rw [aux_lem_33439 hx, aux_lem_33439 hx, one h₀ h₁, one one_pos le_rfl])
  · rw [aux_eq_lem_12890 _ h₁, eq_comm]
    refine aux_sym_7861.aux_eq_lem_16269 ?_
    rw [aux_lem_33439 hx, eq_empty_of_forall_notMem (s := _ ⁻¹' Ici a) fun ω hω => ((range ω).2.trans_lt h₁).not_ge hω,
      measureReal_empty]

theorem aux_sym_9184.aux_decl_208 (hS : Φ.aux_sym_9184 A S) (hT : Φ.aux_sym_9184 B T) : Φ.aux_sym_9184 (A ∩ B) (S ⊓ T) := by
  obtain ⟨U, hU⟩ := Φ.aux_lem_13146 (hS.aux_sym_8596.inter hT.aux_sym_8596)
  rwa [← AuxStruct315.aux_eq_lem_1841 (le_inf (hU.mono hS inter_subset_left) (hU.mono hT inter_subset_right))
    (by rw [hS.aux_eq_lem_196 hT, hU.aux_lem_611])]

theorem aux_sym_9184.aux_decl_213 (hS : Φ.aux_sym_9184 A S) (hT : Φ.aux_sym_9184 B T) : Φ.aux_sym_9184 (A ∪ B) (S ⊔ T) := by
  obtain ⟨U, hU⟩ := Φ.aux_lem_13146 (hS.aux_sym_8596.union hT.aux_sym_8596)
  have aux_sym_4634 := AuxStruct315.aux_sym_4634 S T
  rw [hS.aux_eq_lem_196 hT, hS.aux_lem_611, hT.aux_lem_611, ← measureReal_union_add_inter hT.aux_sym_8596, ← hU.aux_lem_611] at aux_sym_4634
  rwa [AuxStruct315.aux_eq_lem_1841 (sup_le (hS.mono hU subset_union_left) (hT.mono hU subset_union_right))
    (by linarith)]

theorem aux_lem_13132 (hx : Φ.Rep f x) (a : ℝ) : Φ.aux_sym_9184 (f ⁻¹' Ici a) (x.step a) := by
  obtain ⟨S, hS⟩ := Φ.aux_lem_13146 (Φ.aux_sym_8596 hx measurableSet_Ici)
  have int : Integrable f ν := (Φ.memLp hx).integrable one_le_two
  have i₁ : Integrable (fun p : ℝ × ℝ => max (p.2 - a) 0) (aux_decl_825 (aux_sym_294 S) x) :=
    ((integrable_lem_50 _ _).sub (integrable_const a)).pos_part
  have i₂ : Integrable (fun p : ℝ × ℝ => a * p.1) (aux_decl_825 (aux_sym_294 S) x) := (integrable_lem_87 _ _).const_mul a
  have i₃ : Integrable (fun p : ℝ × ℝ => p.1 * p.2 - a * p.1) (aux_decl_825 (aux_sym_294 S) x) :=
    (integrable_lem_9 _ _).sub i₂
  have e₁ : ∫ p, max (p.2 - a) 0 ∂aux_decl_825 (aux_sym_294 S) x = ∫ ω in f ⁻¹' Ici a, (f ω - a) ∂ν := by
    rw [← integral_map (f := fun t => max (t - a) 0) measurable_snd.aemeasurable (by fun_prop), aux_eq_lem_6242,
      integral_eq_lem_42 hx (by fun_prop), ← integral_indicator hS.aux_sym_8596]
    congr 1
    ext ω
    by_cases hω : a ≤ f ω
    · rw [indicator_of_mem (s := f ⁻¹' Ici a) hω, max_eq_left (sub_nonneg.2 hω)]
    · rw [indicator_of_notMem (s := f ⁻¹' Ici a) hω, max_eq_right (sub_nonpos.2 (not_le.1 hω).le)]
  have e₂ : ∫ p, (p.1 * p.2 - a * p.1) ∂aux_decl_825 (aux_sym_294 S) x = ∫ ω in f ⁻¹' Ici a, (f ω - a) ∂ν := by
    rw [integral_sub (integrable_lem_9 _ _) i₂, integral_const_mul, ← aux_sym_6440.aux_sym_4277, ← integral_eq_lem_109, aux_eq_lem_8348,
      hS.aux_sym_4277 hx, hS.aux_lem_611, integral_sub int.integrableOn (integrable_const a).integrableOn, setIntegral_const,
      smul_eq_mul, mul_comm]
  have range : ∀ᵐ p ∂aux_decl_825 (aux_sym_294 S) x, p.1 ∈ Icc (0 : ℝ) 1 := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    rw [aux_eq_lem_11641, Φ.law hS.rep]
    refine (ae_map_iff (Φ.aux_sym_8596 hS.rep).aemeasurable measurableSet_Icc).2 (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ f ⁻¹' Ici a <;> simp only [hω, indicator_of_mem, indicator_of_notMem, not_false_eq_true] <;> simp
  have le : (fun p : ℝ × ℝ => p.1 * p.2 - a * p.1) ≤ᵐ[aux_decl_825 (aux_sym_294 S) x] fun p => max (p.2 - a) 0 :=
    range.mono fun p hp => by
      nlinarith [mul_nonneg hp.1 (sub_nonneg.2 (le_max_left (p.2 - a) 0)),
        mul_nonneg (sub_nonneg.2 hp.2) (le_max_right (p.2 - a) 0)]
  have sub : Ici (1 : ℝ) ×ˢ (univ : Set ℝ) ≤ᵐ[aux_decl_825 (aux_sym_294 S) x] Ici (1 : ℝ) ×ˢ Ici a := by
    filter_upwards [range, (integral_eq_iff_of_ae_le i₃ i₁ le).1 (e₂.trans e₁.symm)] with p hp eq mem
    have one : p.1 = 1 := le_antisymm hp.2 mem.1
    rw [one] at eq
    exact ⟨mem.1, mem_Ici.2 (by linarith [le_max_right (p.2 - a) 0])⟩
  have below : S ≤ x.step a := inf_eq_left.1 (AuxStruct315.aux_eq_lem_1841 inf_le_left (by
    have := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
    rwa [← Measure.real, ← Measure.real, aux_eq_lem_1601, aux_eq_lem_4120, aux_eq_lem_8024] at this))
  rwa [← AuxStruct315.aux_eq_lem_1841 below (by rw [aux_lem_33439 hx, hS.aux_lem_611])]

theorem aux_eq_lem_7996 (hx : Φ.Rep f x) (hy : Φ.Rep g y) : aux_decl_825 x y = ν.map fun ω => (f ω, g ω) :=
  eq_of_measure_lem_10 _ _ fun a b => by
    rw [map_measureReal_apply ((Φ.aux_sym_8596 hx).prodMk (Φ.aux_sym_8596 hy)) (measurableSet_Ici.prod measurableSet_Ici),
      (aux_lem_13132 hx a).aux_eq_lem_196 (aux_lem_13132 hy b)]
    rfl

theorem integral_eq_zero_of_measurable_integrable_lem (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z)
    (inf : ∀ a b, 0 ≤ aux_sym_6129 (aux_sym_294 (y.step a ⊓ z.step b)) x) (sup : ∀ a b, 0 ≤ aux_sym_6129 (aux_sym_294 (y.step a ⊔ z.step b)) x)
    (hy0 : ∀ a, aux_sym_6129 (aux_sym_294 (y.step a)) x = 0) (h_step_18726 : ∀ b, aux_sym_6129 (aux_sym_294 (z.step b)) x = 0) {F : ℝ × ℝ → ℝ}
    (hF : Measurable F) (aux_sym_3811 : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have int : Integrable f ν := (Φ.memLp hx).integrable one_le_two
  refine integral_eq_zero_of_measurable_measure_lem (Φ.aux_sym_8596 hx) int ((Φ.aux_sym_8596 hy).prodMk (Φ.aux_sym_8596 hz)) (fun a b => ?_) hF aux_sym_3811
  have aux_sym_6198 := aux_lem_13132 hy a
  have aux_sym_6682 := aux_lem_13132 hz b
  have h₁ := inf a b
  have h₂ := sup a b
  have h₃ := hy0 a
  have h₄ := h_step_18726 b
  rw [(aux_sym_6198.aux_decl_208 aux_sym_6682).aux_sym_4277 hx] at h₁
  rw [(aux_sym_6198.aux_decl_213 aux_sym_6682).aux_sym_4277 hx] at h₂
  rw [aux_sym_6198.aux_sym_4277 hx] at h₃
  rw [aux_sym_6682.aux_sym_4277 hx] at h₄
  have aux_sym_4634 := Measure.restrict_union_add_inter (μ := ν) (g ⁻¹' Ici a) aux_sym_6682.aux_sym_8596
  have := congrArg (fun m => ∫ ω, f ω ∂m) aux_sym_4634
  simp only [integral_add_measure int.integrableOn int.integrableOn] at this
  change ∫ ω in g ⁻¹' Ici a ∩ h ⁻¹' Ici b, f ω ∂ν = 0
  linarith

theorem integral_eq_lem_112 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (a : ℝ) : integralDef_10 x y a = ∫ ω in g ⁻¹' Ici a, f ω ^ 2 ∂ν := by
  rw [integralDef_10, aux_eq_lem_7996 hx hy, setIntegral_map (MeasurableSet.univ.prod measurableSet_Ici) (by fun_prop)
    ((Φ.aux_sym_8596 hx).prodMk (Φ.aux_sym_8596 hy)).aemeasurable]
  simp [mk_preimage_prod]

theorem eq_of_nnreal_lem_544 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (c : ℝ≥0) (a : ℝ) : integralDef_10 (c • x) y a = c ^ 2 * integralDef_10 x y a := by
  simp only [integral_eq_lem_112 (Φ.smul c hx) hy, integral_eq_lem_112 hx hy, mul_pow, integral_const_mul]

theorem aux_eq_lem_1916 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ)
    (h0 : ∫ ω in h ⁻¹' Ici a, f ω * g ω ∂ν = 0) : integralDef_10 (x ⊞₂ y) z a = integralDef_10 x z a + integralDef_10 y z a := by
  have i₁ := (Φ.memLp hx).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₂ := (Φ.memLp hy).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₃ : Integrable (fun ω => 2 * (f ω * g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄ : IntegrableOn (fun ω => f ω ^ 2 + g ω ^ 2) (h ⁻¹' Ici a) ν := i₁.add i₂
  have e : ∀ ω, (f ω + g ω) ^ 2 = f ω ^ 2 + g ω ^ 2 + 2 * (f ω * g ω) := fun ω => by ring
  simp only [integral_eq_lem_112 (Φ.add hx hy) hz, integral_eq_lem_112 hx hz, integral_eq_lem_112 hy hz, e]
  rw [integral_add i₄ i₃.integrableOn, integral_add i₁ i₂, integral_const_mul, h0, mul_zero, add_zero]

theorem dist_le_lem_13 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ) :
    |√(integralDef_10 x z a) - √(integralDef_10 y z a)| ≤ dist x y := by
  have hA : MeasurableSet (h ⁻¹' Ici a) := Φ.aux_sym_8596 hz measurableSet_Ici
  have cut : ∀ {f x}, Φ.Rep f x → ∃ u, Φ.Rep ((h ⁻¹' Ici a).indicator f) u ∧ √(integralDef_10 x z a) = aux_sym_2804 u := fun hx => by
    obtain ⟨u, hu⟩ := Φ.ex ((Φ.aux_sym_8596 hx).indicator hA) ((Φ.memLp hx).indicator hA)
    refine ⟨u, hu, ?_⟩
    rw [← Real.sqrt_sq (aux_sym_6881 u), aux_sym_9005 hu, integral_eq_lem_112 hx hz, ← integral_indicator hA]
    simp only [sq, ← indicator_mul_left, ← indicator_mul_right, indicator_indicator, inter_self]
  obtain ⟨u, hu, aux_sym_538⟩ := cut hx
  obtain ⟨v, aux_sym_6589, ev⟩ := cut hy
  rw [aux_sym_538, ev]
  refine (abs_dist_sub_le u v 0).trans ((sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_)
  rw [aux_sym_4449 hu aux_sym_6589, aux_sym_4449 hx hy]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((Φ.memLp hx).sub (Φ.memLp hy)).integrable_sq
    (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ h ⁻¹' Ici a
  · simp only [indicator_of_mem hω, le_refl]
  · simpa only [indicator_of_notMem hω, sub_self, zero_pow two_ne_zero] using sq_nonneg _

theorem integral_eq_of_measurable_integrable_lem_2 (hx : Φ.Rep f x) (hy : Φ.Rep g y) {c : ℝ} (hc : ∀ a, integralDef_10 x y a = val (y.step a) * c)
    {F : ℝ → ℝ} (hF : Measurable F) (i₁ : Integrable (fun ω => f ω ^ 2 * F (g ω)) ν)
    (i₂ : Integrable (fun ω => F (g ω)) ν) : ∫ ω, f ω ^ 2 * F (g ω) ∂ν = c * ∫ ω, F (g ω) ∂ν := by
  have int := (Φ.memLp hx).integrable_sq
  have := integral_eq_zero_of_measurable_measure_lem (f := fun ω => f ω ^ 2 - c) (G := fun ω => (g ω, g ω))
    (((Φ.aux_sym_8596 hx).pow_const 2).sub_const c) (int.sub (integrable_const c)) ((Φ.aux_sym_8596 hy).prodMk (Φ.aux_sym_8596 hy))
    (fun a b => ?_) (hF.comp measurable_fst) (by simp only [sub_mul]; exact i₁.sub (i₂.const_mul c))
  · simp only [sub_mul, Function.comp_apply] at this
    rwa [integral_sub i₁ (i₂.const_mul c), integral_const_mul, sub_eq_zero] at this
  · rw [mk_preimage_prod, ← preimage_inter, Ici_inter_Ici,
      integral_sub int.integrableOn (integrable_const c).integrableOn, ← integral_eq_lem_112 hx hy, hc, setIntegral_const,
      aux_lem_33439 hy, smul_eq_mul, sub_self]

end aux_sym_4249.aux_sym_6440.Flat
