import Proofs.Measure.MeasurableMeasureIntegral20

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory Asymptotics
open scoped ContDiff ComplexOrder InnerProductSpace

namespace aux_sym_7646.aux_sym_8701

namespace aux_sym_1637

theorem aux_le_lem_2730 {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hc
  have hc' : b < a := not_le.1 hc
  nlinarith

theorem aux_le_lem_49 {C a b w : ℝ} (hC : 0 < C) (ha : 0 ≤ a) (h : a ≤ C * b) (hw : C⁻¹ ≤ w) : a ^ 2 ≤ C ^ 3 * (w * b ^ 2) := by
  have h1 : a ^ 2 ≤ (C * b) ^ 2 := pow_le_pow_left₀ ha h 2
  have h2 : (C * b) ^ 2 = C ^ 3 * (C⁻¹ * b ^ 2) := by field_simp
  have h3 : C⁻¹ * b ^ 2 ≤ w * b ^ 2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  exact h1.trans (h2.le.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))

theorem aux_le_lem_52 {C a b w : ℝ} (hC : 0 < C) (hb : 0 ≤ b) (h : b ≤ C * a) (hw : w ≤ C) : w * b ^ 2 ≤ C ^ 3 * a ^ 2 := by
  have h1 : b ^ 2 ≤ (C * a) ^ 2 := pow_le_pow_left₀ hb h 2
  have h2 : C * (C * a) ^ 2 = C ^ 3 * a ^ 2 := by ring
  exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans ((mul_le_mul_of_nonneg_left h1 hC.le).trans h2.le)

theorem integral_eq_of_measurable_measure_lem {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ} (h : Integrable f μ) :
    ∫ x, (f x).re ∂μ = (∫ x, f x ∂μ).re := Complex.reCLM.integral_comp_comm h

theorem aux_sym_4795 {M B : Type} [TopologicalSpace M] [CompactSpace M] {l : Filter B} {P : M → B → Prop}
    (h : ∀ x, ∀ᶠ q in 𝓝 x ×ˢ l, P q.1 q.2) : ∀ᶠ t in l, ∀ x, P x t := by
  have key : ∀ᶠ t in l, ∀ x ∈ (Set.univ : Set M), P x t := by
    refine isCompact_univ.induction_on (p := fun S : Set M => ∀ᶠ t in l, ∀ x ∈ S, P x t) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun t x hx => hx.elim
    · intro S T hST hT
      exact hT.mono fun t ht x hx => ht x (hST hx)
    · intro S T hS hT
      filter_upwards [hS, hT] with t h1 h2 x hx
      exact hx.elim (h1 x) (h2 x)
    · intro x _
      obtain ⟨U, hU, W, hW, hs⟩ := mem_prod_iff.1 (h x)
      refine ⟨U, mem_nhdsWithin_of_mem_nhds hU, ?_⟩
      filter_upwards [hW] with t ht y hy
      exact hs (Set.mk_mem_prod hy ht)
  exact key.mono fun t ht x => ht x (Set.mem_univ x)

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem of_complex_lem_488 {a : E n → V →L[ℂ] V} {u : E n → V} {y : E n} (ha : ContDiffAt ℝ ∞ a y)
    (hu : ContDiffAt ℝ ∞ u y) : ContDiffAt ℝ ∞ (fun z => a z (u z)) y := by
  have h0 : ContDiff ℂ ∞ fun p : (V →L[ℂ] V) × V => p.1 p.2 := contDiff_fst.clm_apply contDiff_snd
  exact (h0.restrict_scalars ℝ).contDiffAt.comp y (ha.prodMk hu)

variable [FiniteDimensional ℂ V] {G : AuxNs3443 n V} {Z : AuxNs6851 n}

theorem aux_lem_28664 (d1 : auxDef_5440) (d2 : auxDef_8623) (d3 : complexContinuousDef_5) {u : Z.M → V} (hu : eventuallyNhdsNormDef (G.rep u)) :
    eventuallyNhdsNormDef (G.rep fun x => G.σ (Z.g x) (u x)) := by
  obtain ⟨-, h2, h3, -⟩ := d2 n V G Z
  obtain ⟨-, t2, -, aux_sym_8421, -⟩ := d3 n V G Z
  refine h2 _ fun x => ?_
  have hc : detDef_3 (chartAt (E n) x) := ((d1 n Z).1 _ (Z.aux_sym_5811 x)).1
  refine ⟨chartAt (E n) x, hc, mem_chart_source _ x, ?_⟩
  have hx := mem_chart_target (E n) x
  have ha : eventuallyNhdsNormDef (G.complexDef_488 fun x : Z.M => G.σ (Z.g x)) := aux_sym_8421 _ (by simp)
  have h := of_complex_lem_488 (((t2 _ hc _ hx).1 _).1 ha) ((h3 u hu).2 _ hc _ hx).1
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (E n) x).open_target.mem_nhds hx] with y hy
  exact ((t2 _ hc y hy).1 (fun x : Z.M => G.σ (Z.g x))).2.1 u

theorem det_eq_of_complex_lem_3 (l : AuxStruct51) (x : Z.M) (w : ℂ) : (w / (Z.g x).det).re = w.re / (Z.g x).det.re := by
  obtain ⟨-, h2, -⟩ := (l.aux_sym_4746 n).2.1 _ (Z.pos x)
  conv_lhs => rw [h2, div_ofReal_re]

theorem aux_sym_9005 (l : AuxStruct51) (u : Z.M → V) (x : Z.M) :
    aux_sym_2804 G Z u x ^ 2 = (G.q (u x) (G.σ (Z.g x) (u x)) / (Z.g x).det).re := by
  refine Real.sq_sqrt ?_
  rw [det_eq_of_complex_lem_3 l]
  refine div_nonneg ?_ ((l.aux_sym_4746 n).2.1 _ (Z.pos x)).1.le
  by_cases h : u x = 0
  · simp [h]
  · exact ((l.aux_sym_6404 n V G _ (Z.pos x)).2.2.1 _ h).le

theorem det_lem_5 (l : AuxStruct51) (u : Z.M → V) (c : AuxStruct121 n Z.M) (y : E n) :
    (G.q (G.rep u c y) (G.rep (fun x => G.σ (Z.g x) (u x)) c y)).re =
      (toP c y).det * (Z.g (c.symm y)).det.re * aux_sym_2804 G Z u (c.symm y) ^ 2 := by
  have h1 := ((l.aux_sym_4746 n).2.1 _ (Z.pos (c.symm y))).1.ne'
  have h3 : G.q (G.rep u c y) (G.rep (fun x => G.σ (Z.g x) (u x)) c y) =
      (((toP c y).det : ℝ) : ℂ) * G.q (u (c.symm y)) (G.σ (Z.g (c.symm y)) (u (c.symm y))) :=
    (l.G2 n V G).2.2.2.2.1 (toP c y) (u (c.symm y)) (G.σ (Z.g (c.symm y)) (u (c.symm y)))
  rw [aux_sym_9005 l, h3, re_ofReal_mul, det_eq_of_complex_lem_3 l]
  field_simp

omit [FiniteDimensional ℂ V] in
theorem aux_sym_6881 (u : Z.M → V) (x : Z.M) : 0 ≤ aux_sym_2804 G Z u x := Real.sqrt_nonneg _

theorem aux_decl_367 (aux_sym_7310 : auxDef_3803) (c : AuxStruct121 n Z.M) (x : Z.M) (hc : detDef_3 c) (hx : x ∈ c.source) :
    ∃ C > (0 : ℝ), ∀ᶠ x' in 𝓝 x, ∀ u : Z.M → V,
      ‖G.rep u c (c x')‖ ≤ C * aux_sym_2804 G Z u x' ∧ aux_sym_2804 G Z u x' ≤ C * ‖G.rep u c (c x')‖ := by
  obtain ⟨A, hA, hs, hK⟩ := local_compact_nhds (c.open_target.mem_nhds (c.map_source hx))
  obtain ⟨C, hC, hb⟩ := (aux_sym_7310 n V G Z).2 c A hc hK hs
  refine ⟨C, hC, ?_⟩
  filter_upwards [(c.continuousAt hx).preimage_mem_nhds hA, c.open_source.mem_nhds hx] with x' h1 h2 u
  have := (hb _ h1).1 u
  rwa [c.left_inv h2] at this

section
variable (l : AuxStruct51) (d1 : auxDef_5440) (d2 : auxDef_8623) (d3 : complexContinuousDef_5) (aux_sym_7310 : auxDef_3803) (K : AuxNs400 G Z)
include l d1 d2 d3 aux_sym_7310

theorem aux_sym_9800 (s : K.S) : Continuous (aux_sym_2804 G Z (K.ι s)) ∧ ‖s‖ ^ 2 = ∫ x, aux_sym_2804 G Z (K.ι s) x ^ 2 ∂K.μ := by
  haveI := K.aux_sym_10069.1
  have hu : eventuallyNhdsNormDef (G.rep (K.ι s)) := (K.range _).1 ⟨s, rfl⟩
  have hF := ((aux_sym_7310 n V G Z).1 _ _ hu (aux_lem_28664 d1 d2 d3 hu)).1
  refine ⟨Real.continuous_sqrt.comp (Complex.continuous_re.comp hF), ?_⟩
  have h_step_43354 : Integrable (fun x => G.q (K.ι s x) (G.σ (Z.g x) (K.ι s x)) / (Z.g x).det) K.μ :=
    integrableOn_univ.1 (hF.continuousOn.integrableOn_compact isCompact_univ)
  simp only [aux_sym_9005 l]
  rw [integral_eq_of_measurable_measure_lem h_step_43354, ← K.inner s s]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) s).symm

theorem integrable_lem_40 (s : K.S) : Integrable (fun x => aux_sym_2804 G Z (K.ι s) x ^ 2) K.μ := by
  haveI := K.aux_sym_10069.1
  exact integrableOn_univ.1 (((aux_sym_9800 l d1 d2 d3 aux_sym_7310 K s).1.pow 2).continuousOn.integrableOn_compact isCompact_univ)

theorem aux_sym_3108 (s s' : K.S) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ x, aux_sym_2804 G Z (K.ι s') x ≤ ε * aux_sym_2804 G Z (K.ι s) x) :
    ‖s'‖ ≤ ε * ‖s‖ := by
  refine aux_le_lem_2730 (by positivity) ?_
  rw [mul_pow, (aux_sym_9800 l d1 d2 d3 aux_sym_7310 K s).2, (aux_sym_9800 l d1 d2 d3 aux_sym_7310 K s').2, ← integral_const_mul]
  refine integral_mono (integrable_lem_40 l d1 d2 d3 aux_sym_7310 K s') ((integrable_lem_40 l d1 d2 d3 aux_sym_7310 K s).const_mul _) fun x => ?_
  show aux_sym_2804 G Z (K.ι s') x ^ 2 ≤ ε ^ 2 * aux_sym_2804 G Z (K.ι s) x ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (aux_sym_6881 _ _) (h x) 2

theorem norm_le_lem_93 (s : K.S) (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ x, aux_sym_2804 G Z (K.ι s) x ≤ δ) :
    ‖s‖ ≤ (K.μ.real Set.univ + 1) * δ := by
  haveI := K.aux_sym_10069.1
  have hm : 0 ≤ K.μ.real Set.univ := measureReal_nonneg
  refine aux_le_lem_2730 (by positivity) ?_
  have h1 : ∫ x, aux_sym_2804 G Z (K.ι s) x ^ 2 ∂K.μ ≤ ∫ _x, δ ^ 2 ∂K.μ :=
    integral_mono (integrable_lem_40 l d1 d2 d3 aux_sym_7310 K s) (integrable_const _) fun x => pow_le_pow_left₀ (aux_sym_6881 _ _) (h x) 2
  rw [integral_const, smul_eq_mul] at h1
  rw [(aux_sym_9800 l d1 d2 d3 aux_sym_7310 K s).2, mul_pow]
  exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))

theorem integral_norm_le_of_compact_lem (c : AuxStruct121 n Z.M) (A : Set (E n)) (hc : detDef_3 c) (hA : IsCompact A) (hs : A ⊆ c.target) :
    ∃ D ≥ (0 : ℝ), ∀ s : K.S,
      ∫ y in A, ‖G.rep (K.ι s) c y‖ ^ 2 ≤ D * ∫ x in c.symm '' A, aux_sym_2804 G Z (K.ι s) x ^ 2 ∂K.μ ∧
      ∫ x in c.symm '' A, aux_sym_2804 G Z (K.ι s) x ^ 2 ∂K.μ ≤ D * ∫ y in A, ‖G.rep (K.ι s) c y‖ ^ 2 := by
  obtain ⟨p1, p2⟩ := aux_sym_7310 n V G Z
  obtain ⟨C, hC, hb⟩ := p2 c A hc hA hs
  refine ⟨C ^ 3, by positivity, fun s => ?_⟩
  haveI := K.aux_sym_10069.1
  have hu : eventuallyNhdsNormDef (G.rep (K.ι s)) := (K.range _).1 ⟨s, rfl⟩
  have aux_sym_6589 := aux_lem_28664 d1 d2 d3 hu
  obtain ⟨hF, hI⟩ := p1 _ _ hu aux_sym_6589
  have hA' : IsCompact (c.symm '' A) := hA.image_of_continuousOn (c.continuousOn_symm.mono hs)
  have hsub : c.symm '' A ⊆ c.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact c.map_target (hs hy)
  have h_step_5657 : c '' (c.symm '' A) = A := by
    ext y
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [c.right_inv (hs hz)]
      exact hz
    · intro hy
      exact ⟨_, ⟨y, hy, rfl⟩, c.right_inv (hs hy)⟩
  have e1 := hI K.μ K.aux_sym_10069 c hc _ hsub hA'.measurableSet
  rw [h_step_5657] at e1
  have aux_sym_1945 : ContinuousOn (G.rep (K.ι s) c) A := fun y hy =>
    (((d2 n V G Z).2.2.1 _ hu).2 c hc y (hs hy)).1.continuousAt.continuousWithinAt
  have aux_sym_3836 : ContinuousOn (G.rep (fun x => G.σ (Z.g x) (K.ι s x)) c) A := fun y hy =>
    (((d2 n V G Z).2.2.1 _ aux_sym_6589).2 c hc y (hs hy)).1.continuousAt.continuousWithinAt
  have aux_sym_8218 : ContinuousOn (fun y => G.q (G.rep (K.ι s) c y) (G.rep (fun x => G.σ (Z.g x) (K.ι s x)) c y)) A :=
    (G.q.continuous.comp_continuousOn aux_sym_1945).clm_apply aux_sym_3836
  have iq : IntegrableOn (fun y => G.q (G.rep (K.ι s) c y) (G.rep (fun x => G.σ (Z.g x) (K.ι s x)) c y)) A :=
    aux_sym_8218.integrableOn_compact hA
  have h_step_43354 : IntegrableOn (fun x => G.q (K.ι s x) (G.σ (Z.g x) (K.ι s x)) / (Z.g x).det) (c.symm '' A) K.μ :=
    hF.continuousOn.integrableOn_compact hA'
  have e2 : ∫ x in c.symm '' A, aux_sym_2804 G Z (K.ι s) x ^ 2 ∂K.μ =
      ∫ y in A, (G.q (G.rep (K.ι s) c y) (G.rep (fun x => G.σ (Z.g x) (K.ι s x)) c y)).re := by
    rw [integral_eq_of_measurable_measure_lem iq, ← e1, ← integral_eq_of_measurable_measure_lem h_step_43354]
    simp only [aux_sym_9005 l]
  have h_step_27446 : IntegrableOn (fun y => (G.q (G.rep (K.ι s) c y) (G.rep (fun x => G.σ (Z.g x) (K.ι s x)) c y)).re) A :=
    (Complex.continuous_re.comp_continuousOn aux_sym_8218).integrableOn_compact hA
  have aux_sym_6253 : IntegrableOn (fun y => ‖G.rep (K.ι s) c y‖ ^ 2) A := (aux_sym_1945.norm.pow 2).integrableOn_compact hA
  rw [e2, ← integral_const_mul, ← integral_const_mul]
  constructor
  · refine setIntegral_mono_on aux_sym_6253 (h_step_27446.const_mul _) hA.measurableSet fun y hy => ?_
    obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := hb y hy
    rw [det_lem_5 l]
    exact aux_le_lem_49 hC (norm_nonneg _) (aux_sym_8407 _).1 aux_sym_6691
  · refine setIntegral_mono_on h_step_27446 (aux_sym_6253.const_mul _) hA.measurableSet fun y hy => ?_
    obtain ⟨aux_sym_8407, -, aux_sym_5404⟩ := hb y hy
    rw [det_lem_5 l]
    exact aux_le_lem_52 hC (aux_sym_6881 _ _) (aux_sym_8407 _).2 aux_sym_5404

theorem aux_lem_29062 (c : AuxStruct121 n Z.M) (A : Set (E n)) (hc : detDef_3 c) (hA : IsCompact A) (hs : A ⊆ c.target) :
    ∃ C ≥ (0 : ℝ), ∀ s : K.S, ∫ y in A, ‖G.rep (K.ι s) c y‖ ^ 2 ≤ C * ‖s‖ ^ 2 ∧
      ∀ f : E n → V, AuxNs147 A f → K.ι s = G.ext c f → ‖s‖ ≤ C * aux_sym_1247 f := by
  obtain ⟨D, hD0, hD⟩ := integral_norm_le_of_compact_lem l d1 d2 d3 aux_sym_7310 K c A hc hA hs
  have h_step_16218 : 0 ≤ D := hD0
  refine ⟨D + 1, by positivity, fun s => ⟨?_, fun f hf he => ?_⟩⟩
  · have h1 : ∫ x in c.symm '' A, aux_sym_2804 G Z (K.ι s) x ^ 2 ∂K.μ ≤ ‖s‖ ^ 2 := by
      rw [(aux_sym_9800 l d1 d2 d3 aux_sym_7310 K s).2]
      exact setIntegral_le_integral (integrable_lem_40 l d1 d2 d3 aux_sym_7310 K s) (Eventually.of_forall fun x => sq_nonneg _)
    refine (hD s).1.trans ((mul_le_mul_of_nonneg_left h1 h_step_16218).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · have z : ∀ x, x ∉ c.symm '' A → aux_sym_2804 G Z (K.ι s) x ^ 2 = 0 := by
      intro x hx
      have h0 : K.ι s x = 0 := by
        rw [he]
        unfold AuxNs3443.ext
        by_cases hx' : x ∈ c.source
        · rw [Set.indicator_of_mem hx', hf.2.2 (c x) fun h => hx ⟨_, h, c.left_inv hx'⟩, map_zero]
        · exact Set.indicator_of_notMem hx' _
      simp [aux_sym_2804, h0]
    have e1 : ‖s‖ ^ 2 = ∫ x in c.symm '' A, aux_sym_2804 G Z (K.ι s) x ^ 2 ∂K.μ := by
      rw [(aux_sym_9800 l d1 d2 d3 aux_sym_7310 K s).2]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero z).symm
    have z' : ∀ y, y ∉ A → ‖f y‖ ^ 2 = 0 := fun y hy => by simp [hf.2.2 y hy]
    have e2 : ∫ y in A, ‖G.rep (K.ι s) c y‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 := by
      refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero z')
      refine setIntegral_congr_fun hA.measurableSet fun y hy => ?_
      simp only [he, ((d2 n V G Z).2.2.2 c A f hc hs hf).2.1 y (hs hy)]
    have aux_sym_1186 : 0 ≤ ∫ y, ‖f y‖ ^ 2 := integral_nonneg fun y => sq_nonneg _
    have aux_sym_7858 : aux_sym_1247 f ^ 2 = ∫ y, ‖f y‖ ^ 2 := Real.sq_sqrt aux_sym_1186
    have aux_sym_9071 : 0 ≤ aux_sym_1247 f := Real.sqrt_nonneg _
    refine aux_le_lem_2730 (by positivity) ?_
    rw [mul_pow, aux_sym_7858, e1]
    refine (hD s).2.trans ?_
    rw [e2]
    exact mul_le_mul_of_nonneg_right (by nlinarith) aux_sym_1186

theorem aux_lem_12727 (m : ℕ) (c : Fin m → AuxStruct121 n Z.M) (A : Fin m → Set (E n))
    (h : ∀ j, detDef_3 (c j) ∧ IsCompact (A j) ∧ A j ⊆ (c j).target) (hcov : ∀ x, ∃ j, x ∈ (c j).source ∧ c j x ∈ A j) :
    ∃ C : ℝ, ∀ s : K.S, ‖s‖ ^ 2 ≤ C * ∑ j, ∫ y in A j, ‖G.rep (K.ι s) (c j) y‖ ^ 2 := by
  choose D hD0 hD using fun j => integral_norm_le_of_compact_lem l d1 d2 d3 aux_sym_7310 K (c j) (A j) (h j).1 (h j).2.1 (h j).2.2
  refine ⟨∑ j, D j, fun s => ?_⟩
  have hm : ∀ j, MeasurableSet ((c j).symm '' A j) := fun j =>
    ((h j).2.1.image_of_continuousOn ((c j).continuousOn_symm.mono (h j).2.2)).measurableSet
  have hi := integrable_lem_40 l d1 d2 d3 aux_sym_7310 K s
  have h1 : ∫ x, aux_sym_2804 G Z (K.ι s) x ^ 2 ∂K.μ ≤
      ∫ x, ∑ j, ((c j).symm '' A j).indicator (fun x => aux_sym_2804 G Z (K.ι s) x ^ 2) x ∂K.μ := by
    refine integral_mono hi (integrable_finset_sum _ fun j _ => hi.indicator (hm j)) fun x => ?_
    obtain ⟨j, hj, hj'⟩ := hcov x
    have hx : x ∈ (c j).symm '' A j := ⟨_, hj', (c j).left_inv hj⟩
    refine le_trans (le_of_eq (Set.indicator_of_mem hx fun x => aux_sym_2804 G Z (K.ι s) x ^ 2).symm) ?_
    exact Finset.single_le_sum (f := fun j => ((c j).symm '' A j).indicator (fun x => aux_sym_2804 G Z (K.ι s) x ^ 2) x)
      (fun k _ => Set.indicator_nonneg (fun y _ => sq_nonneg _) x) (Finset.mem_univ j)
  rw [integral_finset_sum _ fun j _ => hi.indicator (hm j)] at h1
  rw [(aux_sym_9800 l d1 d2 d3 aux_sym_7310 K s).2, Finset.mul_sum]
  refine h1.trans (Finset.sum_le_sum fun j _ => ?_)
  rw [integral_indicator (hm j)]
  exact (hD j s).2.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := D) (fun k _ => hD0 k) (Finset.mem_univ j)) (integral_nonneg fun y => sq_nonneg _))

theorem aux_lem_26437 {B : Type} (F : Filter B) (ρ : B → ℝ) (hρ : ∀ t, 0 ≤ ρ t) (X : B → K.S →L[ℂ] K.S)
    (hX : ∀ x, ∃ c : AuxStruct121 n Z.M, detDef_3 c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ F, ∀ s,
      ‖G.rep (K.ι (X q.2 s)) c q.1‖ ≤ ε * ρ q.2 * ‖G.rep (K.ι s) c q.1‖) : X =o[F] ρ := by
  refine IsLittleO.of_bound fun ε hε => ?_
  have key : ∀ᶠ t in F, ∀ x, ∀ s, aux_sym_2804 G Z (K.ι (X t s)) x ≤ (ε * ρ t) * aux_sym_2804 G Z (K.ι s) x := by
    refine aux_sym_4795 (P := fun x t => ∀ s, aux_sym_2804 G Z (K.ι (X t s)) x ≤ (ε * ρ t) * aux_sym_2804 G Z (K.ι s) x) fun x => ?_
    obtain ⟨c, hc, hx, h⟩ := hX x
    obtain ⟨C, hC, hb⟩ := aux_decl_367 (G := G) aux_sym_7310 c x hc hx
    have hC' : 0 < C := hC
    have t1 : Tendsto (fun q : Z.M × B => (c q.1, q.2)) (𝓝 x ×ˢ F) (𝓝 (c x) ×ˢ F) :=
      ((c.continuousAt hx).tendsto.comp tendsto_fst).prodMk tendsto_snd
    filter_upwards [t1.eventually (h (ε / C ^ 2) (by positivity)), tendsto_fst.eventually hb] with q a b s
    have r := hρ q.2
    calc aux_sym_2804 G Z (K.ι (X q.2 s)) q.1 ≤ C * ‖G.rep (K.ι (X q.2 s)) c (c q.1)‖ := (b _).2
      _ ≤ C * (ε / C ^ 2 * ρ q.2 * (C * aux_sym_2804 G Z (K.ι s) q.1)) :=
        mul_le_mul_of_nonneg_left ((a s).trans (mul_le_mul_of_nonneg_left (b _).1 (by positivity))) hC'.le
      _ = _ := by field_simp
  filter_upwards [key] with t ht
  have r := hρ t
  rw [Real.norm_of_nonneg r]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun s =>
    aux_sym_3108 l d1 d2 d3 aux_sym_7310 K s (X t s) _ (by positivity) fun x => ht x s

theorem aux_lem_7223 {B : Type} (F : Filter B) (ρ : B → ℝ) (hρ : ∀ t, 0 ≤ ρ t) (s : B → K.S)
    (hX : ∀ x, ∃ c : AuxStruct121 n Z.M, detDef_3 c ∧ x ∈ c.source ∧ ∀ ε > (0 : ℝ), ∀ᶠ q in 𝓝 (c x) ×ˢ F,
      ‖G.rep (K.ι (s q.2)) c q.1‖ ≤ ε * ρ q.2) : s =o[F] ρ := by
  refine IsLittleO.of_bound fun ε hε => ?_
  have hm : 0 ≤ K.μ.real Set.univ := measureReal_nonneg
  have key : ∀ᶠ t in F, ∀ x, aux_sym_2804 G Z (K.ι (s t)) x ≤ ε / (K.μ.real Set.univ + 1) * ρ t := by
    refine aux_sym_4795 (P := fun x t => aux_sym_2804 G Z (K.ι (s t)) x ≤ ε / (K.μ.real Set.univ + 1) * ρ t) fun x => ?_
    obtain ⟨c, hc, hx, h⟩ := hX x
    obtain ⟨C, hC, hb⟩ := aux_decl_367 (G := G) aux_sym_7310 c x hc hx
    have hC' : 0 < C := hC
    have t1 : Tendsto (fun q : Z.M × B => (c q.1, q.2)) (𝓝 x ×ˢ F) (𝓝 (c x) ×ˢ F) :=
      ((c.continuousAt hx).tendsto.comp tendsto_fst).prodMk tendsto_snd
    filter_upwards [t1.eventually (h (ε / (K.μ.real Set.univ + 1) / C) (by positivity)), tendsto_fst.eventually hb]
      with q a b
    calc aux_sym_2804 G Z (K.ι (s q.2)) q.1 ≤ C * ‖G.rep (K.ι (s q.2)) c (c q.1)‖ := (b _).2
      _ ≤ C * (ε / (K.μ.real Set.univ + 1) / C * ρ q.2) := mul_le_mul_of_nonneg_left a hC'.le
      _ = _ := by field_simp
  filter_upwards [key] with t ht
  have r := hρ t
  rw [Real.norm_of_nonneg r]
  refine (norm_le_lem_93 l d1 d2 d3 aux_sym_7310 K (s t) _ (by positivity) ht).trans (le_of_eq ?_)
  field_simp

end

end aux_sym_1637

theorem aux_lem_17104 : AuxStruct51 → auxDef_5440 → auxDef_8623 → complexContinuousDef_5 → auxDef_3803 → aux_decl_590 := by
  intro l d1 d2 d3 aux_sym_7310 n V _ _ _ G Z K
  exact ⟨aux_sym_1637.aux_sym_9800 l d1 d2 d3 aux_sym_7310 K, aux_sym_1637.aux_sym_3108 l d1 d2 d3 aux_sym_7310 K, aux_sym_1637.aux_lem_29062 l d1 d2 d3 aux_sym_7310 K, aux_sym_1637.aux_lem_12727 l d1 d2 d3 aux_sym_7310 K,
    fun _ F ρ hρ => ⟨aux_sym_1637.aux_lem_26437 l d1 d2 d3 aux_sym_7310 K F ρ hρ, aux_sym_1637.aux_lem_7223 l d1 d2 d3 aux_sym_7310 K F ρ hρ⟩⟩

end aux_sym_7646.aux_sym_8701
