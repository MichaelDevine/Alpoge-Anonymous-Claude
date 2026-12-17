import Proofs.General.AuxLemmas812

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.AuxNs896
open aux_sym_5167.aux_sym_7962.Order
open AuxNs5459 (AuxStruct22 aux_sym_1914)

section Lemmas
variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]

private lemma complex_nhds_eq_lem_4 (h_step_38439 : convexMvpolyPolyDef) {C : aux_sym_2191 X 1} {π : Z → X} (aux_sym_2720 : C.mvpolyEvalDef_9)
    (hpr : AuxNs186 G π C.Ω) {t : ℂ} (ht : t ∉ aux_decl_388 C) : ∃ O ∈ 𝓝 t, ∃ τ : Fin C.aux_sym_377 → ℂ → Z,
      (∀ i, aux_decl_654 (C.pull π) O (τ i)) ∧ ∀ t' ∈ O, ∀ g : X → ℝ, ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t'), g x = ∑ i, g (π (τ i t')) := by
  obtain ⟨-, hfin, h_step_8849, -, -⟩ := h_step_38439 X Z G C π aux_sym_2720 hpr
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl t ht
  obtain ⟨τ, hτ, hbij⟩ := h_step_8849 (ball t ε) isOpen_ball (convex_ball t ε) hball
  refine ⟨ball t ε, ball_mem_nhds t hε, τ, hτ, fun t' ht' g => ?_⟩
  rw [← (hbij t' ht').image_eq, finsum_mem_image (hbij t' ht').injOn, finsum_mem_univ,
    finsum_eq_sum_of_fintype]

private lemma continuous_sum_mem_of_complex_lem (h_step_38439 : convexMvpolyPolyDef) {C : aux_sym_2191 X 1} {π : Z → X} (aux_sym_2720 : C.mvpolyEvalDef_9)
    (hpr : AuxNs186 G π C.Ω) {L : X → ℝ} (hL : ContinuousOn L C.Ω) {t : ℂ} (ht : t ∉ aux_decl_388 C) :
    ContinuousAt (fun t => ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), L x) t := by
  obtain ⟨O, hO, τ, hτ, hsum⟩ := complex_nhds_eq_lem_4 h_step_38439 aux_sym_2720 hpr ht
  have hi : ∀ i, ContinuousAt (fun t' => L (π (τ i t'))) t := fun i =>
    (hL.comp (hpr.covering.continuousOn.comp (hτ i).2.1 fun t' ht' => ((hτ i).2.2 t' ht').1)
      fun t' ht' => ((hτ i).2.2 t' ht').1).continuousAt hO
  have hcont : ContinuousAt (fun t' => ∑ i, L (π (τ i t'))) t := tendsto_finsetSum Finset.univ fun i _ => hi i
  exact hcont.congr (eventually_of_mem hO fun t' ht' => (hsum t' ht' L).symm)

end Lemmas

private lemma subset_of_mvpoly_complex_lem_2 {X : Type} (C : aux_sym_2191 X 1) (L : X → ℝ) (δ c : ℝ) (a : ℂ →₀ ℝ)
    (hcont : ∀ t ∉ aux_decl_388 C, ContinuousAt (fun t => ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), L x) t)
    (ha : ∀ s : AuxStruct22 1, MvPolynomial.eval s C.Δ ≠ 0 → s 0 ∉ a.support → |∑ᶠ x ∈ C.aux_sym_124 s, L x -
      (a.sum fun β r => r * Real.log (‖s 0 - β‖ ^ 2)) - δ * Real.log (1 + aux_sym_1914 s)| ≤ c) :
    ↑a.support ⊆ aux_decl_388 C := by
  intro β hβ
  by_contra hr
  have hβ' : β ∈ a.support := hβ
  have h_step_36335 : a β ≠ 0 := Finsupp.mem_support_iff.1 hβ'
  have h_step_36865 : ∀ t : ℂ, aux_sym_1914 (aux_sym_283 t) = ‖t‖ ^ 2 := fun t => by simp [aux_sym_1914, aux_sym_283]
  set E := a.support.erase β with hE
  set f : ℂ → ℝ := fun t => ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), L x -
    ((∑ β' ∈ E, a β' * Real.log (‖t - β'‖ ^ 2)) + δ * Real.log (1 + ‖t‖ ^ 2)) with hf
  have hfc : ContinuousAt f β := by
    refine (hcont β hr).sub (ContinuousAt.add ?_ ?_)
    · refine tendsto_finsetSum E fun β' hβ' => ContinuousAt.mul continuousAt_const ?_
      refine ContinuousAt.log (by fun_prop) ?_
      have : β' ≠ β := (Finset.mem_erase.1 hβ').1
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 this.symm))
    · refine continuousAt_const.mul (ContinuousAt.log (by fun_prop) (by positivity))
  have h_step_2030 : ∀ t, t ≠ β → t ∉ E → t ∉ aux_decl_388 C → |f t - a β * Real.log (‖t - β‖ ^ 2)| ≤ c := by
    intro t h_step_53964 h_step_1203 aux_sym_6778
    have h1 : MvPolynomial.eval (aux_sym_283 t) C.Δ ≠ 0 := aux_sym_6778
    have h2 : (aux_sym_283 t) 0 ∉ a.support := by
      intro h
      exact h_step_1203 (Finset.mem_erase.2 ⟨h_step_53964, h⟩)
    have := ha (aux_sym_283 t) h1 h2
    have hsum : (a.sum fun β r => r * Real.log (‖(aux_sym_283 t) 0 - β‖ ^ 2)) =
        a β * Real.log (‖t - β‖ ^ 2) + ∑ β' ∈ E, a β' * Real.log (‖t - β'‖ ^ 2) := by
      rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hβ']
      rfl
    rw [hsum, h_step_36865] at this
    convert this using 2
    simp only [hf]
    ring
  have h_step_2205 : ∀ᶠ t in 𝓝[≠] β, |f t - f β| < 1 := by
    have := hfc.eventually (Metric.ball_mem_nhds (f β) one_pos)
    refine nhdsWithin_le_nhds (this.mono fun t ht => ?_)
    simpa [Real.dist_eq] using ht
  have h_step_39440 : ∀ᶠ t in 𝓝[≠] β, t ∉ E := by
    have h_step_8540 : β ∉ E := Finset.notMem_erase β a.support
    exact nhdsWithin_le_nhds ((E.finite_toSet.isClosed.isOpen_compl).mem_nhds h_step_8540)
  have h_step_41626 : ∀ᶠ t in 𝓝[≠] β, t ∉ aux_decl_388 C := by
    have hcont' : Continuous fun t : ℂ => MvPolynomial.eval (aux_sym_283 t) C.Δ :=
      (MvPolynomial.continuous_eval C.Δ).comp (continuous_pi fun _ => continuous_id)
    have : {t : ℂ | MvPolynomial.eval (aux_sym_283 t) C.Δ ≠ 0} ∈ 𝓝 β :=
      (isOpen_ne_fun hcont' continuous_const).mem_nhds hr
    exact nhdsWithin_le_nhds this
  have h_step_42231 : ∀ᶠ t in 𝓝[≠] β, t ≠ β := self_mem_nhdsWithin
  set M := (c + |f β| + 1) / |a β| with hM
  have hlim : Tendsto (fun t : ℂ => Real.log (‖t - β‖ ^ 2)) (𝓝[≠] β) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℂ => ‖t - β‖ ^ 2) (𝓝 β) (𝓝 (‖β - β‖ ^ 2)) := by
        exact ((continuous_id.sub continuous_const).norm.pow 2).tendsto β
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [h_step_42231] with t ht
      exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ht)) 2
  have h_step_48302 : ∀ᶠ t in 𝓝[≠] β, Real.log (‖t - β‖ ^ 2) < -M := hlim.eventually (eventually_lt_atBot _)
  obtain ⟨t, h1, h2, h3, h4, h5⟩ := (h_step_2205.and (h_step_39440.and (h_step_41626.and (h_step_42231.and h_step_48302)))).exists
  have hk := h_step_2030 t h4 h2 h3
  have hpos : 0 < |a β| := abs_pos.2 h_step_36335
  have hbound : |a β| * |Real.log (‖t - β‖ ^ 2)| ≤ c + |f β| + 1 := by
    rw [← abs_mul]
    have e1 : |a β * Real.log (‖t - β‖ ^ 2)| ≤ |f t - a β * Real.log (‖t - β‖ ^ 2)| + |f t| := by
      have := abs_sub (f t) (f t - a β * Real.log (‖t - β‖ ^ 2))
      simp only [sub_sub_cancel] at this
      linarith [abs_sub_comm (f t) (f t - a β * Real.log (‖t - β‖ ^ 2))]
    have e2 : |f t| ≤ |f β| + 1 := by
      have := abs_sub_abs_le_abs_sub (f t) (f β)
      linarith
    linarith
  have hlt : M < |Real.log (‖t - β‖ ^ 2)| := by
    rw [abs_of_neg (by
      have : 0 ≤ M := div_nonneg (by linarith [abs_nonneg (f β), show 0 ≤ c from (abs_nonneg _).trans hk]) hpos.le
      linarith)]
    linarith
  have : c + |f β| + 1 < |a β| * |Real.log (‖t - β‖ ^ 2)| := by
    have := mul_lt_mul_of_pos_left hlt hpos
    rwa [hM, mul_div_cancel₀ _ hpos.ne'] at this
  linarith

private lemma log_le_of_complex_lem_3 {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] [MulAction G T] {C : aux_sym_2191 X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hd : aux_decl_860 G C π c s L) : ∃ K, 0 ≤ K ∧ ∀ x ∈ C.Ω, Real.log (aux_sym_134 π s x) ≤ L x + K := by
  obtain ⟨-, C₀, hC₀⟩ := hd.aux_sym_1052
  refine ⟨max (Real.log C₀) 0, le_max_right _ _, fun x hx => ?_⟩
  have hsum : ∀ u : Finset (π ⁻¹' {x}), ∑ z ∈ u, ‖s z‖ ^ 2 ≤ C₀ * Real.exp (L x) := by
    intro u
    have aux_sym_5060 : ∑ z ∈ u, ‖s z‖ ^ 2 = ∑ z ∈ u.map (Function.Embedding.subtype _), ‖s z‖ ^ 2 := by
      rw [Finset.sum_map]; rfl
    rw [aux_sym_5060]
    refine hC₀ x hx _ fun z hz => ?_
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hz
    exact y.2
  have hnn : 0 ≤ fun z : π ⁻¹' {x} => ‖s z‖ ^ 2 := fun z => by positivity
  have aux_sym_4595 : Summable fun z : π ⁻¹' {x} => ‖s z‖ ^ 2 := summable_of_sum_le hnn hsum
  have hle : aux_sym_134 π s x ≤ C₀ * Real.exp (L x) := aux_sym_4595.tsum_le_of_sum_le hsum
  obtain ⟨z, hz, aux_sym_2965⟩ := hd.alive (C.p x) x ⟨hx, rfl⟩
  have hpos : 0 < aux_sym_134 π s x :=
    lt_of_lt_of_le (by positivity) (aux_sym_4595.le_tsum ⟨z, hz⟩ fun j _ => hnn j)
  have hC : 0 < C₀ := pos_of_mul_pos_left (hpos.trans_le hle) (Real.exp_pos _).le
  calc Real.log (aux_sym_134 π s x) ≤ Real.log (C₀ * Real.exp (L x)) := Real.log_le_log hpos hle
    _ = Real.log C₀ + L x := by rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ L x + max (Real.log C₀) 0 := by linarith [le_max_left (Real.log C₀) 0]

theorem aux_lem_7804 : auxDef_10441 := by
  intro _ h_step_38439 hgauge hconn htrace h_step_46747 h_step_37738 X Z G T _ _ _ _ _ _ C π c s L δ k β e σ r₀ m hd aux_sym_8921 h_step_13132
    h_step_47203
  obtain ⟨t₀⟩ : Nonempty T := inferInstance
  obtain ⟨u, hu⟩ := hgauge X Z G T C π c s L t₀ hd
  obtain ⟨μ, a, ha⟩ := hconn X Z G T C π c s L t₀ u hd hu
  obtain ⟨-, -, hμ, hW, hA, h_step_51591⟩ :=
    htrace X Z G T C π c (fun x => Real.log (aux_sym_134 π s x)) μ a u hd.aux_sym_10485 hd.principal ha
  obtain ⟨-, hfin, -⟩ := h_step_38439 X Z G C π hd.aux_sym_10485 hd.principal
  set S := hfin.toFinset with hS
  have hSc : ((↑S : Set ℂ)ᶜ) = (aux_decl_388 C)ᶜ := by simp [hS]
  have h_step_50922 : ∀ t, t ∈ S ↔ t ∈ aux_decl_388 C := fun t => hfin.mem_toFinset
  obtain ⟨b, c₀, hb⟩ := aux_sym_8921
  have hsupp := subset_of_mvpoly_complex_lem_2 C L δ c₀ b
    (fun t ht => continuous_sum_mem_of_complex_lem h_step_38439 hd.aux_sym_10485 hd.principal hd.cont ht) hb
  obtain ⟨K, hK0, hK⟩ := log_le_of_complex_lem_3 hd
  have h_step_41657 : complexNormLogDef_7 S (fun t => ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), Real.log (aux_sym_134 π s x)) δ := by
    refine ⟨hSc ▸ hW, fun t ht => ?_, b, c₀ + C.aux_sym_377 * K, fun t ht => ?_⟩
    · rw [(h_step_51591 t ((h_step_50922 t).not.1 ht)).1]
      exact finsum_nonneg fun x => finsum_nonneg fun hx => hμ x hx.1
    · have aux_sym_6778 : t ∉ aux_decl_388 C := (h_step_50922 t).not.1 ht
      obtain ⟨O, hO, τ, hτ, hsum⟩ := complex_nhds_eq_lem_4 h_step_38439 hd.aux_sym_10485 hd.principal aux_sym_6778
      have h_step_38711 := mem_of_mem_nhds hO
      have h1 := hb (aux_sym_283 t) aux_sym_6778 fun h => aux_sym_6778 (hsupp h)
      have h_step_36865 : aux_sym_1914 (aux_sym_283 t) = ‖t‖ ^ 2 := by simp [aux_sym_1914, aux_sym_283]
      have hbs : (b.sum fun β r => r * Real.log (‖(aux_sym_283 t) 0 - β‖ ^ 2)) =
          ∑ β ∈ S, b β * Real.log (‖t - β‖ ^ 2) :=
        Finsupp.sum_of_support_subset b (fun x hx => (h_step_50922 x).2 (hsupp hx)) _ fun _ _ => by simp
      rw [hbs, h_step_36865] at h1
      have h2 : ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), Real.log (aux_sym_134 π s x) ≤ ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), L x + C.aux_sym_377 * K := by
        rw [hsum t h_step_38711, hsum t h_step_38711]
        calc ∑ i, Real.log (aux_sym_134 π s (π (τ i t))) ≤ ∑ i, (L (π (τ i t)) + K) :=
              Finset.sum_le_sum fun i _ => hK _ ((hτ i).2.2 t h_step_38711).1
          _ = ∑ i, L (π (τ i t)) + C.aux_sym_377 * K := by simp [Finset.sum_add_distrib]
      linarith [(abs_le.1 h1).2]
  have h_step_1853 : ∀ i, β i ∈ S.insertNone := by
    intro i
    cases hi : β i with
    | none => exact Finset.none_mem_insertNone
    | some b' => exact Finset.some_mem_insertNone.2 ((h_step_50922 b').2 ((h_step_13132.2.2.1 i).2.1 b' hi))
  have key := h_step_46747 S (fun t => ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), Real.log (aux_sym_134 π s x))
    (fun t => ∑ᶠ x ∈ C.aux_sym_124 (aux_sym_283 t), a x) (fun b' => ∑ i with β i = b', m i) δ C.aux_sym_377 h_step_41657 (hSc ▸ hA)
    (fun t ht => by rw [(h_step_51591 t ((h_step_50922 t).not.1 ht)).1]; exact (h_step_51591 t ((h_step_50922 t).not.1 ht)).2) fun b' hb' =>
      h_step_37738 X Z G T C π c _ μ a u k β e σ r₀ m b' hd.aux_sym_10485 hd.principal ha h_step_13132 h_step_47203 fun c' hc' => by
        subst hc'
        exact (h_step_50922 c').1 (Finset.some_mem_insertNone.1 hb')
  rwa [Finset.sum_fiberwise_of_maps_to fun i _ => h_step_1853 i] at key

end aux_sym_5167.aux_sym_7962.AuxNs896
