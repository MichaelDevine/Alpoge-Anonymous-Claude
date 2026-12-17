import Proofs.Measure.MeasurableMeasureIntegral43

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs20

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs4692

variable {n : ℕ}

def aux_sym_378 (a ξ : AuxStruct22 (n + 1)) : ℂ := ξ 0 - (a 0 + ∑ i : Fin n, a i.succ * ξ i.succ)

def aux_sym_390 : AuxStruct22 (n + 1) := Pi.single 0 1

lemma aux_sym_4866 (a ξ : AuxStruct22 (n + 1)) (t : ℂ) : aux_sym_378 a (ξ + t • aux_sym_390) = aux_sym_378 a ξ + t := by
  simp [aux_sym_378, aux_sym_390, Fin.succ_ne_zero]
  ring

lemma norm_eq_of_complex_lem_40 (t : ℂ) : ‖t • (aux_sym_390 : AuxStruct22 (n + 1))‖ = ‖t‖ := by
  rw [norm_smul, aux_sym_390, Pi.norm_single, norm_one, mul_one]

lemma complex_deriv_lem_161 (a : AuxStruct22 (n + 1)) : Differentiable ℂ (aux_sym_378 a) := by
  unfold aux_sym_378
  fun_prop

lemma continuous_lem_109 (a : AuxStruct22 (n + 1)) : Continuous (aux_sym_378 a) := (complex_deriv_lem_161 a).continuous

lemma aux_lem_88 (a : AuxStruct22 (n + 1)) {O : Set (AuxStruct22 (n + 1))} (hO : IsOpen O) {ξ : AuxStruct22 (n + 1)}
    (hξ : ξ ∈ O) : ξ ∈ closure {η ∈ O | aux_sym_378 a η ≠ 0} := by
  have ht : Tendsto (fun t : ℂ => ξ + t • (aux_sym_390 : AuxStruct22 (n + 1))) (𝓝[≠] 0) (𝓝 ξ) := by
    have hc : Continuous (fun t : ℂ => ξ + t • (aux_sym_390 : AuxStruct22 (n + 1))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ξ + t • aux_sym_390 ∈ O := ht.eventually (hO.mem_nhds hξ)
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ -aux_sym_378 a ξ := by
    by_cases h : aux_sym_378 a ξ = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [h] using ht
    · exact (eventually_ne_nhds (by intro h'; apply h; linear_combination h')).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [h1, h2] with t h1 h2
  refine ⟨h1, ?_⟩
  rw [aux_sym_4866]
  intro h
  exact h2 (by linear_combination h)

lemma eq_zero_of_complex_continuous_lem_3 (a : AuxStruct22 (n + 1)) {O : Set (AuxStruct22 (n + 1))} (hO : IsOpen O)
    {G : AuxStruct22 (n + 1) → ℂ} (hG : ContinuousOn G O) (h0 : ∀ η ∈ O, aux_sym_378 a η ≠ 0 → G η = 0)
    {ξ : AuxStruct22 (n + 1)} (hξ : ξ ∈ O) : G ξ = 0 := by
  have hc : ContinuousWithinAt G {η ∈ O | aux_sym_378 a η ≠ 0} ξ := (hG ξ hξ).mono (sep_subset _ _)
  have hm := hc.mem_closure_image (aux_lem_88 a hO hξ)
  have hsub : G '' {η ∈ O | aux_sym_378 a η ≠ 0} ⊆ {0} := by
    rintro _ ⟨η, ⟨h1, h2⟩, rfl⟩
    exact h0 η h1 h2
  simpa using closure_mono hsub hm

lemma aux_lem_22559 (a : AuxStruct22 (n + 1)) {ξ : AuxStruct22 (n + 1)} (hl : aux_sym_378 a ξ = 0) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ z in 𝓝 ξ, ‖aux_sym_378 a z‖ < ρ / 4 ∧ dist z ξ < ρ / 4 := by
  have ht := (continuous_lem_109 a).tendsto ξ
  rw [hl] at ht
  have h1 : ∀ᶠ z in 𝓝 ξ, ‖aux_sym_378 a z‖ < ρ / 4 := by
    have := ht.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  exact h1.and (Metric.ball_mem_nhds ξ (by positivity))

lemma aux_sym_1865 (a z ξ : AuxStruct22 (n + 1)) {ρ : ℝ} (h_step_26775 : ‖aux_sym_378 a z‖ < ρ / 4) (h_step_24935 : dist z ξ < ρ / 4)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) (ρ / 2)) : z + (t - aux_sym_378 a z) • aux_sym_390 ∈ ball ξ ρ := by
  rw [mem_ball, dist_eq_norm] at *
  rw [sub_zero] at ht
  calc ‖z + (t - aux_sym_378 a z) • aux_sym_390 - ξ‖ = ‖(z - ξ) + (t - aux_sym_378 a z) • aux_sym_390‖ := by congr 1; abel
    _ ≤ ‖z - ξ‖ + ‖t - aux_sym_378 a z‖ := by rw [← norm_eq_of_complex_lem_40 (n := n)]; exact norm_add_le          _ _
    _ ≤ ‖z - ξ‖ + (‖t‖ + ‖aux_sym_378 a z‖) := by gcongr; exact norm_sub_le _ _
    _ < ρ / 4 + (ρ / 2 + ρ / 4) := by gcongr
    _ = ρ := by ring

lemma eq_of_complex_lem_728 (a z : AuxStruct22 (n + 1)) (t : ℂ) : aux_sym_378 a (z + (t - aux_sym_378 a z) • aux_sym_390) = t := by
  rw [aux_sym_4866]; ring

lemma complex_deriv_lem_144 (a z : AuxStruct22 (n + 1)) :
    Differentiable ℂ (fun t : ℂ => z + (t - aux_sym_378 a z) • (aux_sym_390 : AuxStruct22 (n + 1))) := by
  fun_prop

lemma aux_lem_5742 (a : AuxStruct22 (n + 1)) {O : Set (AuxStruct22 (n + 1))} (hO : IsOpen O)
    {h : AuxStruct22 (n + 1) → ℂ} (hd : DifferentiableOn ℂ h O) (hz : ∀ η ∈ O, aux_sym_378 a η = 0 → h η = 0)
    {ξ : AuxStruct22 (n + 1)} (hξ : ξ ∈ O) :
    ∃ r > 0, ∃ M : ℝ, ∀ z ∈ ball ξ r ∩ {η ∈ O | aux_sym_378 a η ≠ 0}, ‖h z / aux_sym_378 a z‖ ≤ M := by
  have hc : ContinuousAt h ξ := hd.continuousOn.continuousAt (hO.mem_nhds hξ)
  by_cases hl : aux_sym_378 a ξ = 0
  · obtain ⟨R, hR, h_step_16706⟩ := Metric.isOpen_iff.mp hO ξ hξ
    obtain ⟨R', hR', h_step_32442⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
    set ρ := min R R' with h_step_44124
    have hρ : 0 < ρ := lt_min hR hR'
    have hball : ∀ w ∈ ball ξ ρ, w ∈ O ∧ ‖h w‖ ≤ 1 := by
      intro w hw
      refine ⟨h_step_16706 (ball_subset_ball (min_le_left _ _) hw), ?_⟩
      have := h_step_32442 (lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _))
      rw [dist_eq_norm, hz ξ hξ hl, sub_zero] at this
      exact this.le
    obtain ⟨r, hr, aux_sym_9763⟩ := Metric.eventually_nhds_iff_ball.mp (aux_lem_22559 a hl hρ)
    refine ⟨r, hr, 1 / (ρ / 2), fun z hz' => ?_⟩
    obtain ⟨h_step_26775, h_step_24935⟩ := aux_sym_9763 z hz'.1
    set φ : ℂ → ℂ := fun t => h (z + (t - aux_sym_378 a z) • aux_sym_390) with hφ
    have hmem := fun t (ht : t ∈ ball (0 : ℂ) (ρ / 2)) => aux_sym_1865 a z ξ h_step_26775 h_step_24935 ht
    have h_step_20666 : DifferentiableOn ℂ φ (ball 0 (ρ / 2)) :=
      (hd.mono (fun w hw => (hball w hw).1)).comp (complex_deriv_lem_144 a z).differentiableOn hmem
    have h_step_1004 : φ 0 = 0 := by
      apply hz _ (hball _ (hmem 0 (mem_ball_self (by positivity)))).1
      exact eq_of_complex_lem_728 a z 0
    have hmaps : MapsTo φ (ball 0 (ρ / 2)) (closedBall (φ 0) 1) := by
      intro t ht
      rw [mem_closedBall, h_step_1004, dist_zero_right]
      exact (hball _ (hmem t ht)).2
    have aux_sym_7472 : aux_sym_378 a z ∈ ball (0 : ℂ) (ρ / 2) := by
      rw [mem_ball, dist_zero_right]; linarith
    have key := Complex.norm_dslope_le_div_of_mapsTo_ball h_step_20666 hmaps aux_sym_7472
    rw [dslope_of_ne _ hz'.2.2, slope_def_module, h_step_1004, sub_zero, sub_zero] at key
    have h_step_47166 : φ (aux_sym_378 a z) = h z := by simp [hφ]
    rw [h_step_47166, smul_eq_mul, inv_mul_eq_div] at key
    exact key
  · have hq : ContinuousAt (fun η => h η / aux_sym_378 a η) ξ := hc.div (continuous_lem_109 a).continuousAt hl
    have aux_sym_398 : ∀ᶠ z in 𝓝 ξ, ‖h z / aux_sym_378 a z‖ < ‖h ξ / aux_sym_378 a ξ‖ + 1 :=
      hq.norm.eventually (gt_mem_nhds (by linarith))
    obtain ⟨r, hr, aux_sym_9763⟩ := Metric.eventually_nhds_iff_ball.mp aux_sym_398
    exact ⟨r, hr, _, fun z hz' => (aux_sym_9763 z hz'.1).le⟩

lemma complex_deriv_eq_lem_39 (h_step_1963 : integralComplexDerivDef_13) (a : AuxStruct22 (n + 1)) {O : Set (AuxStruct22 (n + 1))} (hO : IsOpen O)
    {h : AuxStruct22 (n + 1) → ℂ} (hd : DifferentiableOn ℂ h O) (hz : ∀ η ∈ O, aux_sym_378 a η = 0 → h η = 0) :
    ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, h η = aux_sym_378 a η * G η := by
  have h_step_49406 : DifferentiableOn ℂ (fun η => h η / aux_sym_378 a η) {η ∈ O | aux_sym_378 a η ≠ 0} := by
    have : DifferentiableOn ℂ (fun η => h η * (aux_sym_378 a η)⁻¹) {η ∈ O | aux_sym_378 a η ≠ 0} :=
      (hd.mono (sep_subset _ _)).mul
        ((complex_deriv_lem_161 a).differentiableOn.inv (fun η hη => hη.2))
    simpa only [div_eq_mul_inv] using this
  obtain ⟨G, hG, h_step_23409⟩ := h_step_1963 (n + 1) O (aux_sym_378 a) (fun η => h η / aux_sym_378 a η) hO
    (complex_deriv_lem_161 a).differentiableOn (fun ξ hξ => aux_lem_88 a hO hξ) h_step_49406 (by
      intro ξ hξ
      obtain ⟨r, hr, M, hM⟩ := aux_lem_5742 a hO hd hz hξ
      refine ⟨r, hr, ?_⟩
      calc ∫⁻ z in ball ξ r ∩ {η ∈ O | aux_sym_378 a η ≠ 0}, ‖h z / aux_sym_378 a z‖ₑ ^ 2
          ≤ ∫⁻ _ in ball ξ r ∩ {η ∈ O | aux_sym_378 a η ≠ 0}, ENNReal.ofReal M ^ 2 := by
            apply setLIntegral_mono measurable_const
            intro z hz'
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hM z hz')
        _ < ⊤ := by
            rw [setLIntegral_const]
            exact ENNReal.mul_lt_top (by simp)
              (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top))
  refine ⟨G, hG, fun η hη => ?_⟩
  have := eq_zero_of_complex_continuous_lem_3 a hO (G := fun η => h η - aux_sym_378 a η * G η)
    (hd.continuousOn.sub ((continuous_lem_109 a).continuousOn.mul hG.continuousOn))
    (fun η hη hl => by
      show h η - aux_sym_378 a η * G η = 0
      rw [h_step_23409 ⟨hη, hl⟩]
      field_simp
      ring) hη
  exact sub_eq_zero.mp this

lemma nhds_lem_5 (a : AuxStruct22 (n + 1)) {O : Set (AuxStruct22 (n + 1))} (hO : IsOpen O)
    {h : AuxStruct22 (n + 1) → ℂ}
    (aux_sym_2075 : ∀ u : ℕ, ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, h η = aux_sym_378 a η ^ u * G η)
    {ξ : AuxStruct22 (n + 1)} (hξ : ξ ∈ O) (hl : aux_sym_378 a ξ = 0) : ∀ᶠ η in 𝓝 ξ, h η = 0 := by
  obtain ⟨R, hR, h_step_16706⟩ := Metric.isOpen_iff.mp hO ξ hξ
  have hd : DifferentiableOn ℂ h O := by
    obtain ⟨G, hG, h_step_23409⟩ := aux_sym_2075 0
    exact hG.congr (fun η hη => by simpa using h_step_23409 η hη)
  filter_upwards [aux_lem_22559 a hl hR] with z ⟨h_step_26775, h_step_24935⟩
  set φ : ℂ → ℂ := fun t => h (z + (t - aux_sym_378 a z) • aux_sym_390) with hφ
  have hmem := fun t (ht : t ∈ ball (0 : ℂ) (R / 2)) => h_step_16706 (aux_sym_1865 a z ξ h_step_26775 h_step_24935 ht)
  have hφa : AnalyticOnNhd ℂ φ (ball 0 (R / 2)) :=
    (hd.comp (complex_deriv_lem_144 a z).differentiableOn hmem).analyticOnNhd isOpen_ball
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (R / 2) := mem_ball_self (by positivity)
  have htop : analyticOrderAt φ 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr (fun u => ?_)
    rw [natCast_le_analyticOrderAt (hφa 0 h0)]
    obtain ⟨G, hG, h_step_23409⟩ := aux_sym_2075 u
    refine ⟨fun t => G (z + (t - aux_sym_378 a z) • aux_sym_390),
      (hG.comp (complex_deriv_lem_144 a z).differentiableOn hmem).analyticOnNhd isOpen_ball 0 h0, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    simp only [hφ, sub_zero, smul_eq_mul]
    rw [h_step_23409 _ (hmem t ht), eq_of_complex_lem_728]
  rw [analyticOrderAt_eq_top] at htop
  have aux_sym_6647 := hφa.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) (R / 2)).isPreconnected h0 htop
  have aux_sym_7472 : aux_sym_378 a z ∈ ball (0 : ℂ) (R / 2) := by
    rw [mem_ball, dist_zero_right]; linarith
  have := aux_sym_6647 aux_sym_7472
  simpa [hφ] using this

lemma aux_sym_4309 {m : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (F : Fin (n + 1) → MvPolynomial (Fin m) ℂ)
    (η : AuxStruct22 m) : MvPolynomial.eval η (MvPolynomial.aeval F P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval η (F i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

lemma aux_lem_593 {X : Type} (U : aux_sym_2191 X (n + 1)) (a : AuxStruct22 (n + 1))
    (aux_sym_8119 : (U.slice a).Δ ≠ 0) : ∃ ξ : AuxStruct22 (n + 1), aux_sym_378 a ξ = 0 ∧ MvPolynomial.eval ξ U.Δ ≠ 0 := by
  obtain ⟨η, hη⟩ : ∃ η : AuxStruct22 n, MvPolynomial.eval η (U.slice a).Δ ≠ 0 := by
    by_contra aux_sym_3246
    push Not at aux_sym_3246
    exact aux_sym_8119 (MvPolynomial.funext (fun η => by simpa using aux_sym_3246 η))
  refine ⟨Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η, by simp [aux_sym_378], ?_⟩
  convert hη using 1
  simp only [aux_sym_2191.slice]
  rw [aux_sym_4309]
  congr 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

end AuxNs4692

theorem AuxNs4692 : auxDef_3770 := by
  intro l n X _ U a f hU hf
  obtain ⟨hpc, hcard, -, hloc, h_step_52819, -, -, hcomp⟩ := l.aux_sym_8886 (n + 1) X U hU
  have aux_sym_4336 : ∀ x, U.aux_sym_198 a x = AuxNs4692.aux_sym_378 a (U.p x) := fun x => rfl
  have h_step_45126 : ∀ x ∈ U.Ω, ∃ O σ, U.auxDef_2664 O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
    intro x hx
    obtain ⟨O, σ, hs, h1, h2, -⟩ := (h_step_52819 f).1 hf x hx
    exact ⟨O, σ, hs, h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hz x hx
    obtain ⟨O, σ, hs, h1, h2⟩ := h_step_45126 x hx
    have := AuxNs4692.eq_zero_of_complex_continuous_lem_3 a hs.1 (G := f ∘ σ) (hf O σ hs).continuousOn
      (fun η hη hl => by
        have h3 := hz (σ η) (hs.2.2 η hη).1
        rw [aux_sym_4336, (hs.2.2 η hη).2] at h3
        exact (mul_eq_zero.mp h3).resolve_left hl) h1
    simpa [h2] using this
  · intro aux_sym_8119
    have h_step_28353 : ∀ O σ, U.auxDef_2664 O σ →
        ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, f (σ η) = AuxNs4692.aux_sym_378 a η * G η := by
      intro O σ hs
      refine AuxNs4692.complex_deriv_eq_lem_39 l.aux_sym_4003 a hs.1 (hf O σ hs) (fun η hη hl => ?_)
      refine aux_sym_8119 _ ⟨(hs.2.2 η hη).1, ?_⟩
      rw [(hs.2.2 η hη).2]
      exact sub_eq_zero.mp hl
    set S' : Set X := {y | y ∈ U.Ω ∧ U.aux_sym_198 a y ≠ 0} with hS'
    have h_step_45050 : S' ⊆ U.Ω := fun y hy => hy.1
    let g : X → ℂ := fun x => limUnder (𝓝[S'] x) (fun y => f y / U.aux_sym_198 a y)
    have hg : ∀ O σ, U.auxDef_2664 O σ → ∀ G, DifferentiableOn ℂ G O →
        (∀ η ∈ O, f (σ η) = AuxNs4692.aux_sym_378 a η * G η) → ∀ ξ ∈ O, g (σ ξ) = G ξ := by
      intro O σ hs G hG h_step_23409 ξ hξ
      have hx := hs.2.2 ξ hξ
      have : (𝓝[S'] (σ ξ)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        have aux_sym_446 := AuxNs4692.aux_lem_88 a hs.1 hξ
        have hc : ContinuousWithinAt σ {η ∈ O | AuxNs4692.aux_sym_378 a η ≠ 0} ξ :=
          (hs.2.1 ξ hξ).mono (sep_subset _ _)
        refine closure_mono ?_ (hc.mem_closure_image aux_sym_446)
        rintro _ ⟨η, ⟨h1, h2⟩, rfl⟩
        exact ⟨(hs.2.2 η h1).1, by rw [aux_sym_4336, (hs.2.2 η h1).2]; exact h2⟩
      apply Filter.Tendsto.limUnder_eq
      have aux_sym_2202 : Tendsto U.p (𝓝[U.Ω] (σ ξ)) (𝓝 ξ) := by
        have := hpc (σ ξ) hx.1
        rw [ContinuousWithinAt, hx.2] at this
        exact this
      have h_step_6257 : Tendsto (G ∘ U.p) (𝓝[U.Ω] (σ ξ)) (𝓝 (G ξ)) :=
        ((hG.continuousOn.continuousAt (hs.1.mem_nhds hξ)).tendsto).comp aux_sym_2202
      refine (h_step_6257.mono_left (nhdsWithin_mono _ h_step_45050)).congr' ?_
      have h1 : ∀ᶠ y in 𝓝[U.Ω] (σ ξ), σ (U.p y) = y := hloc O σ hs ξ hξ
      have h2 : ∀ᶠ y in 𝓝[U.Ω] (σ ξ), U.p y ∈ O := aux_sym_2202 (hs.1.mem_nhds hξ)
      filter_upwards [nhdsWithin_mono _ h_step_45050 h1, nhdsWithin_mono _ h_step_45050 h2, self_mem_nhdsWithin]
        with y hy1 hy2 h_step_40754
      have e := h_step_23409 _ hy2
      rw [hy1] at e
      have aux_sym_8036 : U.aux_sym_198 a y ≠ 0 := h_step_40754.2
      rw [Function.comp_apply, eq_div_iff aux_sym_8036, e, aux_sym_4336]
      ring
    refine ⟨g, fun O σ hs => ?_, fun x hx => ?_⟩
    · obtain ⟨G, hG, h_step_23409⟩ := h_step_28353 O σ hs
      exact hG.congr (fun ξ hξ => hg O σ hs G hG h_step_23409 ξ hξ)
    · obtain ⟨O, σ, hs, h1, h2⟩ := h_step_45126 x hx
      obtain ⟨G, hG, h_step_23409⟩ := h_step_28353 O σ hs
      have e1 := h_step_23409 _ h1
      have e2 := hg O σ hs G hG h_step_23409 _ h1
      rw [h2] at e1 e2
      rw [e1, e2, aux_sym_4336]
  · intro aux_sym_8119 aux_sym_2075 x0 hx0
    by_contra aux_sym_8036
    set V : aux_sym_2191 X (n + 1) := ⟨connectedComponentIn U.Ω x0, U.p, U.Δ⟩ with h_step_49860
    have hV : V.auxDef_10289 := hcomp x0 hx0
    obtain ⟨-, h_step_47761, -, -, -, -, h_step_35472, -⟩ := l.aux_sym_8886 (n + 1) X V hV.1
    have h_step_3844 : V.Ω ⊆ U.Ω := connectedComponentIn_subset _ _
    have h_step_19291 : x0 ∈ V.Ω := mem_connectedComponentIn hx0
    obtain ⟨ξ, h_step_20649, h_step_16057⟩ := AuxNs4692.aux_lem_593 U a aux_sym_8119
    have aux_sym_8921 : V.aux_sym_377 ≠ 0 := by
      rw [← h_step_47761 (U.p x0) (hU.2.1 x0 hx0)]
      exact ((Set.ncard_pos (hV.1.2.2.2 _)).mpr ⟨x0, h_step_19291, Set.mem_singleton _⟩).ne'
    obtain ⟨y, hyV, hyp⟩ : (V.aux_sym_124 ξ).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [h_step_47761 ξ h_step_16057]; exact aux_sym_8921)
    have hyp' : U.p y = ξ := hyp
    obtain ⟨O, σ, hs, h1, h2⟩ := h_step_45126 y (h_step_3844 hyV)
    rw [hyp'] at h1 h2
    have h_step_29701 : ∀ u : ℕ, ∃ G, DifferentiableOn ℂ G O ∧
        ∀ η ∈ O, (f ∘ σ) η = AuxNs4692.aux_sym_378 a η ^ u * G η := by
      intro u
      obtain ⟨g, hg, aux_sym_1561⟩ := aux_sym_2075 u
      refine ⟨g ∘ σ, hg O σ hs, fun η hη => ?_⟩
      have := aux_sym_1561 _ (hs.2.2 η hη).1
      rw [aux_sym_4336, (hs.2.2 η hη).2] at this
      exact this
    have aux_sym_6647 := AuxNs4692.nhds_lem_5 a hs.1 h_step_29701 h1 h_step_20649
    obtain ⟨r, hr, aux_sym_9763⟩ := Metric.eventually_nhds_iff_ball.mp (aux_sym_6647.and (hs.1.mem_nhds h1))
    have h_step_10905 : σ '' ball ξ r ⊆ V.Ω := by
      have hpre : IsPreconnected (σ '' ball ξ r) :=
        (convex_ball ξ r).isPreconnected.image σ (hs.2.1.mono (fun η hη => (aux_sym_9763 η hη).2))
      have h_step_11231 : σ '' ball ξ r ⊆ U.Ω := by
        rintro _ ⟨η, hη, rfl⟩
        exact (hs.2.2 η (aux_sym_9763 η hη).2).1
      have := hpre.subset_connectedComponentIn ⟨ξ, mem_ball_self hr, h2⟩ h_step_11231
      rwa [← connectedComponentIn_eq hyV] at this
    have hvol : 0 < volume (V.p '' {x ∈ V.Ω | f x = 0}) := by
      refine lt_of_lt_of_le (Metric.measure_ball_pos volume ξ hr) (measure_mono ?_)
      intro η hη
      exact ⟨σ η, ⟨h_step_10905 ⟨η, hη, rfl⟩, (aux_sym_9763 η hη).1⟩, (hs.2.2 η (aux_sym_9763 η hη).2).2⟩
    have h_step_33429 : V.aux_sym_8435 f := fun O' σ' hs' => hf O' σ'
      ⟨hs'.1, hs'.2.1, fun η hη => ⟨h_step_3844 (hs'.2.2 η hη).1, (hs'.2.2 η hη).2⟩⟩
    exact hvol.ne' (h_step_35472 isPreconnected_connectedComponentIn f h_step_33429 ⟨x0, h_step_19291, aux_sym_8036⟩).2

end aux_sym_5167.aux_sym_7962.AuxNs20
