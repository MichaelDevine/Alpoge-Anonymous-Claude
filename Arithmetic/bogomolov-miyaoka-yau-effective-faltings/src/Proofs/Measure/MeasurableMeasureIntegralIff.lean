import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.Measure.MeasureIntegralMvpoly7

noncomputable section

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs1459

variable {Y : Type} [TopologicalSpace Y] {g : ℕ}

theorem aux_iff_lem_1979 {F : aux_sym_2191 Y 1} {N : ℕ} {ξ : AuxStruct22 N} {y : Fin N → Y} :
    y ∈ (aux_decl_196 F N).aux_sym_124 ξ ↔ ∀ j, y j ∈ F.Ω ∧ F.p (y j) 0 = ξ j := by
  simp only [aux_sym_2191.aux_sym_124, aux_decl_196, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
    Set.mem_singleton_iff, funext_iff]
  exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

theorem aux_sym_5169 (ξ : AuxStruct22 1) : (fun _ : Fin 1 => ξ 0) = ξ :=
  funext fun i => by rw [Subsingleton.elim i 0]

theorem iff_of_complex_lem_71 {F : aux_sym_2191 Y 1} {t : ℂ} {x : Y} :
    x ∈ F.aux_sym_124 (fun _ => t) ↔ x ∈ F.Ω ∧ F.p x 0 = t := by
  simp only [aux_sym_2191.aux_sym_124, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, congrFun h2 0⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← aux_sym_5169 (F.p x), h2]⟩

theorem eventually_nhds_eq_lem_5 (l : AuxNs263) {F : aux_sym_2191 Y 1} (hF : F.mvpolyEvalDef_9) {x : Y} (hx : x ∈ F.Ω) :
    ∃ O τ, F.auxDef_2664 O τ ∧ F.p x ∈ O ∧ τ (F.p x) = x ∧
      ∀ᶠ x' in 𝓝[F.Ω] x, τ (F.p x') = x' := by
  obtain ⟨-, -, -, aux_sym_398, h_step_52819, -⟩ := l.aux_sym_8886 1 Y F hF
  obtain ⟨O, τ, hs, hO, hτ, -⟩ := (h_step_52819 0).1 (fun O σ _ => differentiableOn_const 0) x hx
  refine ⟨O, τ, hs, hO, hτ, ?_⟩
  have := aux_sym_398 O τ hs (F.p x) hO
  rwa [hτ] at this

theorem aux_mem_lem_1930 {F : aux_sym_2191 Y 1} {N : ℕ} {h_step_47882 : Set (AuxStruct22 1)} {τ : AuxStruct22 1 → Y}
    {O : Set (AuxStruct22 N)} {σ : AuxStruct22 N → Fin N → Y} (h₀ : F.auxDef_2664 h_step_47882 τ)
    (h : (aux_decl_196 F N).auxDef_2664 O σ) :
    (aux_decl_196 F (N + 1)).auxDef_2664 {ξ | (fun _ => ξ 0) ∈ h_step_47882 ∧ Fin.tail ξ ∈ O}
      (fun ξ => Fin.cons (τ fun _ => ξ 0) (σ (Fin.tail ξ))) := by
  have hc0 : Continuous fun ξ : AuxStruct22 (N + 1) => (fun _ : Fin 1 => ξ 0) :=
    continuous_pi fun _ => continuous_apply 0
  have hct : Continuous fun ξ : AuxStruct22 (N + 1) => Fin.tail ξ :=
    continuous_pi fun j => continuous_apply j.succ
  refine ⟨(h₀.1.preimage hc0).inter (h.1.preimage hct), ?_, ?_⟩
  · refine continuousOn_pi.2 fun j => ?_
    refine Fin.cases ?_ (fun k => ?_) j
    · have := h₀.2.1.comp hc0.continuousOn
        (s := {ξ : AuxStruct22 (N + 1) | (fun _ => ξ 0) ∈ h_step_47882 ∧ Fin.tail ξ ∈ O}) (fun ξ hξ => hξ.1)
      simpa [Function.comp_def] using this
    · simpa using (continuousOn_pi.1 (h.2.1.comp hct.continuousOn (fun ξ hξ => hξ.2))) k
  · intro ξ hξ
    have h0 := h₀.2.2 _ hξ.1
    have h1 := h.2.2 _ hξ.2
    simp only [aux_decl_196, Set.mem_ofPred_eq] at h1 ⊢
    refine ⟨fun j => Fin.cases h0.1 (fun k => h1.1 k) j,
      funext fun j => Fin.cases ?_ (fun k => ?_) j⟩
    · simp [h0.2]
    · simpa [Fin.tail] using congrFun h1.2 k


theorem aux_eq_lem_14225 (F : aux_sym_2191 Y 1) (x : Y) : (fun _ : Fin 1 => F.p x 0) = F.p x := aux_sym_5169 _

theorem continuous_lem_23 (l : AuxNs263) {F : aux_sym_2191 Y 1} (hF : F.mvpolyEvalDef_9) (N : ℕ) :
    ContinuousOn (aux_decl_196 F N).p (aux_decl_196 F N).Ω := by
  obtain ⟨hpc, -⟩ := l.aux_sym_8886 1 Y F hF
  refine continuousOn_pi.2 fun j => ?_
  exact (continuous_apply 0).comp_continuousOn
    (hpc.comp (continuous_apply j).continuousOn fun y hy => hy j)

theorem eventually_nhds_eq_lem_8 (l : AuxNs263) {F : aux_sym_2191 Y 1} (hF : F.mvpolyEvalDef_9) :
    ∀ (N : ℕ) (y : Fin N → Y), y ∈ (aux_decl_196 F N).Ω → ∃ O σ, (aux_decl_196 F N).auxDef_2664 O σ ∧
      (aux_decl_196 F N).p y ∈ O ∧ σ ((aux_decl_196 F N).p y) = y ∧
      ∀ᶠ y' in 𝓝[(aux_decl_196 F N).Ω] y, σ ((aux_decl_196 F N).p y') = y'
  | 0, y, _ => ⟨univ, fun _ => y, ⟨isOpen_univ, continuousOn_const,
      fun _ _ => ⟨fun j => j.elim0, Subsingleton.elim _ _⟩⟩, trivial, rfl,
      Eventually.of_forall fun _ => Subsingleton.elim _ _⟩
  | N + 1, y, hy => by
    obtain ⟨h_step_47882, τ, h₀, h_step_26703, hτ, h_step_52584⟩ := eventually_nhds_eq_lem_5 l hF (hy 0)
    obtain ⟨O, σ, h, hO, hσ, aux_sym_398⟩ := eventually_nhds_eq_lem_8 l hF N (Fin.tail y) (fun j => hy j.succ)
    have hp0 : ∀ y' : Fin (N + 1) → Y, (fun _ : Fin 1 => (aux_decl_196 F (N + 1)).p y' 0) = F.p (y' 0) :=
      fun y' => aux_eq_lem_14225 F (y' 0)
    have aux_sym_2202 : ∀ y' : Fin (N + 1) → Y, Fin.tail ((aux_decl_196 F (N + 1)).p y') =
      (aux_decl_196 F N).p (Fin.tail y') := fun _ => rfl
    refine ⟨_, _, aux_mem_lem_1930 h₀ h, ⟨by rw [hp0]; exact h_step_26703, by rw [aux_sym_2202]; exact hO⟩, ?_, ?_⟩
    · simp only [hp0, aux_sym_2202, hτ, hσ, Fin.cons_self_tail]
    · have t0 : Tendsto (fun y' : Fin (N + 1) → Y => y' 0) (𝓝[(aux_decl_196 F (N + 1)).Ω] y)
          (𝓝[F.Ω] (y 0)) :=
        (continuous_apply 0).continuousWithinAt.tendsto_nhdsWithin fun y' hy' => hy' 0
      have tt : Tendsto (fun y' : Fin (N + 1) → Y => Fin.tail y') (𝓝[(aux_decl_196 F (N + 1)).Ω] y)
          (𝓝[(aux_decl_196 F N).Ω] (Fin.tail y)) :=
        (continuous_pi fun j => continuous_apply j.succ).continuousWithinAt.tendsto_nhdsWithin
          fun y' hy' j => hy' j.succ
      filter_upwards [t0.eventually h_step_52584, tt.eventually aux_sym_398] with y' h1 h2
      simp only [hp0, aux_sym_2202, h1, h2, Fin.cons_self_tail]

theorem continuous_of_complex_lem_40 (l : AuxNs263) {F : aux_sym_2191 Y 1} (hF : F.mvpolyEvalDef_9) {N : ℕ}
    {G : (Fin N → Y) → ℂ} (hG : (aux_decl_196 F N).aux_sym_8435 G) : ContinuousOn G (aux_decl_196 F N).Ω := by
  intro y hy
  obtain ⟨O, σ, hs, hO, hσ, aux_sym_398⟩ := eventually_nhds_eq_lem_8 l hF N y hy
  have hc : ContinuousAt (G ∘ σ) ((aux_decl_196 F N).p y) :=
    (hG O σ hs).continuousOn.continuousAt (hs.1.mem_nhds hO)
  have := hc.comp_continuousWithinAt (continuous_lem_23 l hF N y hy)
  refine this.congr_of_eventuallyEq (aux_sym_398.mono fun y' h => ?_) ?_
  · simp [h]
  · simp [hσ]

theorem of_complex_lem_818 {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} {ι : Type}
    (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i, U.aux_sym_8435 (f i)) : U.aux_sym_8435 fun x => ∑ i ∈ s, f i x :=
  fun O σ h => by
    have : (fun x => ∑ i ∈ s, f i x) ∘ σ = fun ξ => ∑ i ∈ s, (f i ∘ σ) ξ := rfl
    rw [this]; exact DifferentiableOn.fun_sum fun i _ => hf i O σ h

theorem aux_sym_8660 {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} {f g : X → ℂ}
    (hf : U.aux_sym_8435 f) (hg : U.aux_sym_8435 g) : U.aux_sym_8435 fun x => f x * g x :=
  fun O σ h => (hf O σ h).mul (hg O σ h)

theorem of_complex_lem_225 {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} (c : ℂ) :
    U.aux_sym_8435 fun _ => c := fun _ _ _ => differentiableOn_const c

theorem aux_lem_11866 {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} {f g : X → ℂ}
    (hf : U.aux_sym_8435 f) (hg : U.aux_sym_8435 g) : U.aux_sym_8435 fun x => f x - g x :=
  fun O σ h => (hf O σ h).sub (hg O σ h)

theorem of_complex_lem_682 (l : AuxNs263) {F : aux_sym_2191 Y 1} (hF : F.mvpolyEvalDef_9) {N : ℕ}
    {G : (Fin (N + 1) → Y) → ℂ} (hG : (aux_decl_196 F (N + 1)).aux_sym_8435 G) {y' : Fin N → Y}
    (hy' : y' ∈ (aux_decl_196 F N).Ω) : F.aux_sym_8435 fun aux_sym_3129 => G (Fin.cons aux_sym_3129 y') := by
  intro h_step_47882 τ h₀
  obtain ⟨O, σ, h, hO, hσ, -⟩ := eventually_nhds_eq_lem_8 l hF N y' hy'
  have hd := hG _ _ (aux_mem_lem_1930 h₀ h)
  let L : AuxStruct22 1 → AuxStruct22 (N + 1) := fun ξ => Fin.cons (ξ 0) ((aux_decl_196 F N).p y')
  have hL : Differentiable ℂ L := by
    refine differentiable_pi.2 fun j => Fin.cases ?_ (fun k => ?_) j
    · simpa [L] using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 1 => ℂ) 0
    · simp [L]
  refine (hd.comp hL.differentiableOn fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · simp only [L, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons, aux_sym_5169]
    exact ⟨hξ, hO⟩
  · simp [L, aux_sym_5169, hσ]

theorem of_complex_lem_584 (l : AuxNs263) {F : aux_sym_2191 Y 1} (hF : F.mvpolyEvalDef_9) {N : ℕ}
    {G : (Fin (N + 1) → Y) → ℂ} (hG : (aux_decl_196 F (N + 1)).aux_sym_8435 G) {z : Y} (hz : z ∈ F.Ω) :
    (aux_decl_196 F N).aux_sym_8435 fun y' => G (Fin.cons z y') := by
  intro O σ h
  obtain ⟨h_step_47882, τ, h₀, h_step_26703, hτ, -⟩ := eventually_nhds_eq_lem_5 l hF hz
  have hd := hG _ _ (aux_mem_lem_1930 h₀ h)
  let L : AuxStruct22 N → AuxStruct22 (N + 1) := fun ξ => Fin.cons (F.p z 0) ξ
  have hL : Differentiable ℂ L := by
    refine differentiable_pi.2 fun j => Fin.cases ?_ (fun k => ?_) j
    · simp [L]
    · simpa [L] using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin N => ℂ) k
  refine (hd.comp hL.differentiableOn fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · simp only [L, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons, aux_eq_lem_14225]
    exact ⟨h_step_26703, hξ⟩
  · simp [L, aux_eq_lem_14225, hτ]


theorem aux_lem_28864 {F : aux_sym_2191 Y 1} (hF : F.mvpolyEvalDef_9) (N : ℕ) (ξ : AuxStruct22 N) :
    ((aux_decl_196 F N).aux_sym_124 ξ).Finite := by
  refine (Set.Finite.pi (t := fun j => F.aux_sym_124 (fun _ => ξ j)) fun j => hF.2.2.2 _).subset ?_
  intro y hy
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  intro j
  exact iff_of_complex_lem_71.2 (aux_iff_lem_1979.1 hy j)

theorem measurable_sum_of_continuous_lem_2 (l : AuxNs263) {F : aux_sym_2191 Y 1} (hF : F.mvpolyEvalDef_9) {f : Y → ℝ≥0∞}
    (hf : ContinuousOn f F.Ω) : Measurable fun ξ : AuxStruct22 1 => ∑' x : F.aux_sym_124 ξ, f x := by
  obtain ⟨⟨-, -, -, hμ⟩, -⟩ := l.mass 1 Y F hF
  let _ : MeasurableSpace F.Ω := borel F.Ω
  have _ : BorelSpace F.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, h⟩ := hμ
  exact (h f hf.domRestrict.measurable).1

theorem measurable_sum_of_continuous_lem_3 (l : AuxNs263) {F : aux_sym_2191 Y 1} (hF : F.mvpolyEvalDef_9) (N : ℕ)
    {g : (Fin N → Y) → ℝ≥0∞} (hg : ContinuousOn g (aux_decl_196 F N).Ω) :
    Measurable fun ξ : AuxStruct22 N => ∑' y : (aux_decl_196 F N).aux_sym_124 ξ, g y := by
  classical
  obtain ⟨-, -, hconv, -⟩ := l.aux_sym_8886 1 Y F hF
  set V : Set (AuxStruct22 N) := {ξ | ∀ j, MvPolynomial.eval (fun _ => ξ j) F.Δ ≠ 0} with h_step_49860
  have hD : IsOpen {η : AuxStruct22 1 | MvPolynomial.eval η F.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval F.Δ) continuous_const
  have hcj : ∀ j : Fin N, Continuous fun ξ : AuxStruct22 N => (fun _ : Fin 1 => ξ j) :=
    fun j => continuous_pi fun _ => continuous_apply j
  have hV : IsOpen V := by
    have : V = ⋂ j, (fun ξ : AuxStruct22 N => (fun _ : Fin 1 => ξ j)) ⁻¹'
        {η : AuxStruct22 1 | MvPolynomial.eval η F.Δ ≠ 0} := by
      ext ξ; simp [h_step_49860]
    rw [this]; exact isOpen_iInter_of_finite fun j => hD.preimage (hcj j)
  set Φ := fun ξ : AuxStruct22 N => ∑' y : (aux_decl_196 F N).aux_sym_124 ξ, g y
  have hoff : ∀ ξ ∉ V, Φ ξ = 0 := by
    intro ξ hξ
    simp only [h_step_49860, Set.mem_ofPred_eq, not_forall, not_not] at hξ
    obtain ⟨j, hj⟩ := hξ
    refine ENNReal.tsum_eq_zero.2 fun y => absurd hj ?_
    have := aux_iff_lem_1979.1 y.2 j
    rw [← this.2, aux_eq_lem_14225]
    exact hF.2.1 _ this.1
  have hon : ContinuousOn Φ V := by
    refine continuousOn_of_locally_continuousOn fun ξ hξ => ?_
    have hr : ∀ j, ∃ r > 0, ball (fun _ : Fin 1 => ξ j) r ⊆
        {η : AuxStruct22 1 | MvPolynomial.eval η F.Δ ≠ 0} :=
      fun j => Metric.isOpen_iff.1 hD _ (hξ j)
    choose r hr0 h_step_16192 using hr
    have hs : ∀ j, ∃ σ : Fin F.aux_sym_377 → AuxStruct22 1 → Y,
        (∀ i, F.auxDef_2664 (ball (fun _ => ξ j) (r j)) (σ i)) ∧
        ∀ η ∈ ball (fun _ : Fin 1 => ξ j) (r j), BijOn (fun i => σ i η) univ (F.aux_sym_124 η) :=
      fun j => hconv _ isOpen_ball (convex_ball _ _) fun η hη => h_step_16192 j hη
    choose σ hσ hbij using hs
    set t : Set (AuxStruct22 N) := {η | ∀ j, (fun _ : Fin 1 => η j) ∈ ball (fun _ : Fin 1 => ξ j) (r j)}
      with h_step_40009
    have ht : IsOpen t := by
      have : t = ⋂ j, (fun η : AuxStruct22 N => (fun _ : Fin 1 => η j)) ⁻¹'
          ball (fun _ : Fin 1 => ξ j) (r j) := by
        ext η; simp [h_step_40009]
      rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_ball.preimage (hcj j)
    have h_step_30006 : ξ ∈ t := fun j => mem_ball_self (hr0 j)
    refine ⟨t, ht, h_step_30006, ?_⟩
    have heq : ∀ η ∈ t, Φ η = ∑ K : Fin N → Fin F.aux_sym_377,
        g (fun j => σ j (K j) (fun _ => η j)) := by
      intro η hη
      have hmem : ∀ K : Fin N → Fin F.aux_sym_377,
          (fun j => σ j (K j) (fun _ => η j)) ∈ (aux_decl_196 F N).aux_sym_124 η := by
        intro K
        refine aux_iff_lem_1979.2 fun j => ?_
        exact iff_of_complex_lem_71.1 ((hbij j _ (hη j)).mapsTo (Set.mem_univ (K j)))
      let e : (Fin N → Fin F.aux_sym_377) → (aux_decl_196 F N).aux_sym_124 η := fun K => ⟨_, hmem K⟩
      have he : Function.Bijective e := by
        constructor
        · intro K K' hK
          funext j
          exact (hbij j _ (hη j)).injOn (Set.mem_univ _) (Set.mem_univ _)
            (congrFun (congrArg Subtype.val hK) j)
        · intro y
          have : ∀ j, ∃ k, σ j k (fun _ => η j) = y.1 j := by
            intro j
            obtain ⟨k, -, hk⟩ := (hbij j _ (hη j)).surjOn (iff_of_complex_lem_71.2 (aux_iff_lem_1979.1 y.2 j))
            exact ⟨k, hk⟩
          choose K hK using this
          exact ⟨K, Subtype.ext (funext hK)⟩
      show ∑' y : (aux_decl_196 F N).aux_sym_124 η, g y = _
      rw [← (Equiv.ofBijective e he).tsum_eq, tsum_fintype]
      rfl
    refine ContinuousOn.congr ?_ fun η hη => heq η hη.2
    refine (continuousOn_finsetSum _ fun K _ => ?_).mono Set.inter_subset_right
    refine hg.comp (continuousOn_pi.2 fun j => ?_) ?_
    · exact (hσ j (K j)).2.1.comp (hcj j).continuousOn (s := t) fun η hη => hη j
    · intro η hη j
      exact ((hσ j (K j)).2.2 _ (hη j)).1
  have : Φ = V.piecewise Φ 0 := by
    funext ξ
    by_cases h : ξ ∈ V
    · simp [Set.piecewise, h]
    · simp [Set.piecewise, h, hoff ξ h]
  show Measurable Φ
  rw [this]
  exact hon.measurable_piecewise continuousOn_const hV.measurableSet


theorem sum_of_complex_ennreal_lem_2 (F : aux_sym_2191 Y 1) (N : ℕ) (t : ℂ) (ξ : AuxStruct22 N)
    (g : (Fin (N + 1) → Y) → ℝ≥0∞) :
    ∑' y : (aux_decl_196 F (N + 1)).aux_sym_124 (Fin.cons t ξ), g y =
      ∑' y' : (aux_decl_196 F N).aux_sym_124 ξ, ∑' aux_sym_3129 : F.aux_sym_124 (fun _ => t), g (Fin.cons aux_sym_3129 y') := by
  let e : F.aux_sym_124 (fun _ => t) × (aux_decl_196 F N).aux_sym_124 ξ ≃ (aux_decl_196 F (N + 1)).aux_sym_124 (Fin.cons t ξ) :=
    { toFun := fun p => ⟨Fin.cons p.1.1 p.2.1, aux_iff_lem_1979.2 fun j => Fin.cases
        (by simpa using iff_of_complex_lem_71.1 p.1.2) (fun k => by simpa using aux_iff_lem_1979.1 p.2.2 k) j⟩
      invFun := fun y => (⟨y.1 0, iff_of_complex_lem_71.2 (by simpa using aux_iff_lem_1979.1 y.2 0)⟩,
        ⟨Fin.tail y.1, aux_iff_lem_1979.2 fun k => by simpa [Fin.tail] using aux_iff_lem_1979.1 y.2 k.succ⟩)
      left_inv := fun p => by ext <;> simp
      right_inv := fun y => by ext1; simp }
  rw [← e.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  rfl

theorem aux_decl_566 (l : AuxNs263) {F : aux_sym_2191 Y 1} (hF : F.mvpolyEvalDef_9) (N : ℕ)
    {g : (Fin (N + 1) → Y) → ℝ≥0∞} (hg : ContinuousOn g (aux_decl_196 F (N + 1)).Ω) :
    Measurable (fun ξ : AuxStruct22 N => ∑' y' : (aux_decl_196 F N).aux_sym_124 ξ,
      F.aux_sym_127 fun aux_sym_3129 => g (Fin.cons aux_sym_3129 y')) ∧
    (aux_decl_196 F (N + 1)).aux_sym_127 g =
      ∫⁻ ξ, ∑' y' : (aux_decl_196 F N).aux_sym_124 ξ, F.aux_sym_127 fun aux_sym_3129 => g (Fin.cons aux_sym_3129 y') := by
  have hΦ := measurable_sum_of_continuous_lem_3 l hF (N + 1) hg
  set Φ := fun ξ : AuxStruct22 (N + 1) => ∑' y : (aux_decl_196 F (N + 1)).aux_sym_124 ξ, g y with h_step_8332
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0
  have hmp : MeasurePreserving e.symm ((volume : Measure ℂ).prod (volume : Measure (AuxStruct22 N)))
      volume := (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0).symm
  have he : ∀ t aux_sym_444, e.symm (t, aux_sym_444) = Fin.cons t aux_sym_444 := fun t aux_sym_444 => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  have hfu := volume_preserving_funUnique (Fin 1) ℂ
  have aux_sym_7472 : ∀ aux_sym_444, ∫⁻ t, Φ (e.symm (t, aux_sym_444)) =
      ∑' y' : (aux_decl_196 F N).aux_sym_124 aux_sym_444, F.aux_sym_127 fun aux_sym_3129 => g (Fin.cons aux_sym_3129 y') := by
    intro aux_sym_444
    have : Countable ((aux_decl_196 F N).aux_sym_124 aux_sym_444) := (aux_lem_28864 hF N aux_sym_444).countable.to_subtype
    simp_rw [he, h_step_8332, sum_of_complex_ennreal_lem_2]
    have hmeas : ∀ y' : (aux_decl_196 F N).aux_sym_124 aux_sym_444,
        Measurable fun ξ : AuxStruct22 1 => ∑' aux_sym_3129 : F.aux_sym_124 ξ, g (Fin.cons aux_sym_3129 y'.1) := by
      intro y'
      have hcons : Continuous fun aux_sym_3129 : Y => (Fin.cons aux_sym_3129 y'.1 : Fin (N + 1) → Y) :=
        continuous_pi fun j =>
          Fin.cases (by simpa using continuous_id') (fun k => by simpa using continuous_const) j
      exact measurable_sum_of_continuous_lem_2 l hF (f := fun aux_sym_3129 => g (Fin.cons aux_sym_3129 y'.1)) (hg.comp hcons.continuousOn
        fun aux_sym_3129 hy0 => show ∀ j, _ ∈ F.Ω from fun j =>
          Fin.cases (by simpa using hy0) (fun k => by simpa using (aux_iff_lem_1979.1 y'.2 k).1) j)
    have hc : Measurable fun t : ℂ => (fun _ : Fin 1 => t) :=
      (continuous_pi fun _ => continuous_id).measurable
    rw [lintegral_tsum (f := fun (y' : (aux_decl_196 F N).aux_sym_124 aux_sym_444) (t : ℂ) =>
      ∑' aux_sym_3129 : F.aux_sym_124 (fun _ => t), g (Fin.cons aux_sym_3129 y'.1))
      fun y' => ((hmeas y').comp hc).aemeasurable]
    congr 1; funext y'
    unfold aux_sym_2191.aux_sym_127
    rw [← hfu.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding]
    congr 1; funext ξ
    rw [show (fun _ : Fin 1 => (MeasurableEquiv.funUnique (Fin 1) ℂ) ξ) = ξ from aux_sym_5169 ξ]
  refine ⟨?_, ?_⟩
  · have := (hΦ.comp e.symm.measurable).lintegral_prod_left' (μ := (volume : Measure ℂ))
    simpa only [Function.comp_def, aux_sym_7472] using this
  · have h1 : (aux_decl_196 F (N + 1)).aux_sym_127 g = ∫⁻ ξ, Φ ξ := rfl
    rw [h1, ← hmp.lintegral_comp_emb e.symm.measurableEmbedding Φ,
      lintegral_prod_symm' (fun z => Φ (e.symm z)) (hΦ.comp e.symm.measurable)]
    congr 1; funext aux_sym_444
    exact aux_sym_7472 aux_sym_444


theorem aux_lem_5270 (F : aux_sym_2191 Y 1) (f : (Fin 0 → Y) → ℝ≥0∞) :
    (aux_decl_196 F 0).aux_sym_127 f = f default := by
  have hs : ∀ ξ : AuxStruct22 0, (aux_decl_196 F 0).aux_sym_124 ξ = univ := fun ξ => by
    ext y; simp [aux_iff_lem_1979]
  unfold aux_sym_2191.aux_sym_127
  simp only [tsum_subtype, hs, Set.indicator_univ, tsum_fintype, Fintype.sum_unique]
  rw [lintegral_const]
  simp [volume_pi]

theorem aux_sym_10235 {X : Type} {n : ℕ} {U : aux_sym_2191 X n} {f f' : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, f x = f' x) : U.aux_sym_127 f = U.aux_sym_127 f' := by
  unfold aux_sym_2191.aux_sym_127
  congr 1; funext ξ; congr 1; funext x; exact h x.1 x.2.1

theorem aux_eq_lem_7042 {ι : Type} [Fintype ι] (c : ι → ℂ) :
    ENNReal.ofReal (aux_sym_1914 c) = ∑ i, ‖c i‖ₑ ^ 2 := by
  unfold aux_sym_1914
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  congr 1; funext i
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem matrix_complex_eq_lem_24 (c : Fin g → ℂ) :
    (star c ⬝ᵥ (1 : Matrix (Fin g) (Fin g) ℂ).mulVec c).re = aux_sym_1914 c := by
  rw [Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, aux_sym_1914]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

theorem norm_ennreal_eq_of_complex_lem_8 {F : aux_sym_2191 Y 1} {h : Fin g → Y → ℂ} (hb : matrixComplexNormDef_2 F h 1) (c : Fin g → ℂ) :
    F.aux_sym_127 (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = ENNReal.ofReal (aux_sym_1914 c) := by
  rw [hb.2.2.2 c, matrix_complex_eq_lem_24]

theorem continuous_norm_of_complex_lem_2 {X : Type} [TopologicalSpace X] {s : Set X} {f : X → ℂ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x => ‖f x‖ₑ ^ 2) s :=
  (ENNReal.continuous_pow 2).comp_continuousOn hf.enorm

theorem continuous_sum_of_complex_lem_2 {F : aux_sym_2191 Y 1} {h : Fin g → Y → ℂ} (hh : ∀ i, ContinuousOn (h i) F.Ω)
    (N : ℕ) (d : (Fin N → Fin g) → ℂ) :
    ContinuousOn (fun y : Fin N → Y => ∑ I, d I * ∏ j, h (I j) (y j)) (aux_decl_196 F N).Ω :=
  continuousOn_finsetSum _ fun I _ => continuousOn_const.mul (continuousOn_finsetProd _ fun j _ =>
    (hh (I j)).comp (continuous_apply j).continuousOn fun _ hy => hy j)

theorem sum_eq_lem_9 {M : Type} [AddCommMonoid M] {N : ℕ} (f : (Fin (N + 1) → Fin g) → M) :
    ∑ I, f I = ∑ i, ∑ I' : Fin N → Fin g, f (Fin.cons i I') := by
  rw [← (Fin.consEquiv fun _ => Fin g).sum_comp, Fintype.sum_prod_type]; rfl

theorem aux_decl_412 {N : ℕ} (h : Fin g → Y → ℂ) (d : (Fin (N + 1) → Fin g) → ℂ) (aux_sym_3129 : Y)
    (y' : Fin N → Y) :
    ∑ I, d I * ∏ j, h (I j) ((Fin.cons aux_sym_3129 y' : Fin (N + 1) → Y) j) =
      ∑ i, (∑ I' : Fin N → Fin g, d (Fin.cons i I') * ∏ j, h (I' j) (y' j)) * h i aux_sym_3129 := by
  rw [sum_eq_lem_9]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun I' _ => ?_
  rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring

theorem complex_continuous_eq_lem_9 (l : AuxNs263) {F : aux_sym_2191 Y 1} (hF : F.mvpolyEvalDef_9) {h : Fin g → Y → ℂ}
    (hb : matrixComplexNormDef_2 F h 1) : ∀ (N : ℕ) (d : (Fin N → Fin g) → ℂ),
    (aux_decl_196 F N).aux_sym_127 (fun y => ‖∑ I, d I * ∏ j, h (I j) (y j)‖ₑ ^ 2) = ENNReal.ofReal (aux_sym_1914 d)
  | 0, d => by
    rw [aux_lem_5270, aux_eq_lem_7042]
    simp
  | N + 1, d => by
    have hh : ∀ i, ContinuousOn (h i) F.Ω := fun i =>
      (l.aux_sym_8886 1 Y F hF).2.2.2.2.2.1 (h i) (hb.2.1 i)
    rw [(aux_decl_566 l hF N (continuous_norm_of_complex_lem_2 (continuous_sum_of_complex_lem_2 hh (N + 1) d))).2]
    set c : Fin g → (Fin N → Y) → ℂ := fun i y' =>
      ∑ I' : Fin N → Fin g, d (Fin.cons i I') * ∏ j, h (I' j) (y' j) with h_step_47321
    have aux_sym_7472 : ∀ y' : Fin N → Y,
        F.aux_sym_127 (fun aux_sym_3129 => ‖∑ I, d I * ∏ j, h (I j) ((Fin.cons aux_sym_3129 y' : Fin (N + 1) → Y) j)‖ₑ ^ 2)
          = ∑ i, ‖c i y'‖ₑ ^ 2 := by
      intro y'
      simp only [aux_decl_412]
      rw [← aux_eq_lem_7042, ← norm_ennreal_eq_of_complex_lem_8 hb]
    simp only [aux_sym_7472]
    have hswap : ∀ ξ : AuxStruct22 N, ∑' y' : (aux_decl_196 F N).aux_sym_124 ξ, ∑ i, ‖c i y'‖ₑ ^ 2 =
        ∑ i, ∑' y' : (aux_decl_196 F N).aux_sym_124 ξ, ‖c i y'‖ₑ ^ 2 := fun ξ =>
      Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    simp only [hswap]
    rw [lintegral_finsetSum _ fun i _ =>
      measurable_sum_of_continuous_lem_3 l hF N (continuous_norm_of_complex_lem_2 (continuous_sum_of_complex_lem_2 hh N fun I' => d (Fin.cons i I')))]
    have hi : ∀ i, ∫⁻ ξ, ∑' y' : (aux_decl_196 F N).aux_sym_124 ξ, ‖c i y'‖ₑ ^ 2 =
        ENNReal.ofReal (aux_sym_1914 fun I' => d (Fin.cons i I')) := fun i =>
      complex_continuous_eq_lem_9 l hF hb N fun I' => d (Fin.cons i I')
    refine (Finset.sum_congr rfl fun i _ => hi i).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (f := fun i => aux_sym_1914 fun I' => d (Fin.cons i I'))
      fun i _ => by unfold aux_sym_1914; positivity]
    congr 1
    unfold aux_sym_1914
    rw [sum_eq_lem_9]


theorem aux_lem_150 {F : aux_sym_2191 Y 1} {h : Fin g → Y → ℂ} (hb : matrixComplexNormDef_2 F h 1) (c : Fin g → ℂ)
    (hc : ∀ y ∈ F.Ω, ∑ i, c i * h i y = 0) : c = 0 := by
  have h0 : F.aux_sym_127 (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = 0 := by
    rw [aux_sym_10235 (f' := fun _ => 0) fun y hy => by simp [hc y hy]]
    simp [aux_sym_2191.aux_sym_127]
  rw [norm_ennreal_eq_of_complex_lem_8 hb, ENNReal.ofReal_eq_zero] at h0
  unfold aux_sym_1914 at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖c i‖)).1
    (le_antisymm h0 (Finset.sum_nonneg fun i _ => sq_nonneg _))
  funext i
  simpa using h1 i (Finset.mem_univ i)

theorem aux_decl_252 {F : aux_sym_2191 Y 1} {h : Fin g → Y → ℂ} (hb : matrixComplexNormDef_2 F h 1) :
    ∃ (k : ℕ) (z : Fin k → Y), (∀ m, z m ∈ F.Ω) ∧
      ∀ c : Fin g → ℂ, (∀ m, ∑ i, c i * h i (z m) = 0) → c = 0 := by
  classical
  let φ : F.Ω → (Fin g → ℂ) := fun y i => h i y
  obtain ⟨b, h_step_23559, h_step_26873, hli⟩ := exists_linearIndependent ℂ (Set.range φ)
  have : Finite b := hli.finite
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin b
  have hy : ∀ m : Fin k, ∃ y : F.Ω, φ y = (e.symm m).1 := fun m => h_step_23559 (e.symm m).2
  choose y hy using hy
  refine ⟨k, fun m => (y m).1, fun m => (y m).2, fun c hc => aux_lem_150 hb c fun x hx => ?_⟩
  have aux_sym_989 : ∀ v ∈ b, c ⬝ᵥ v = 0 := by
    intro v aux_sym_6589
    have h1 := hc (e ⟨v, aux_sym_6589⟩)
    have h2 := hy (e ⟨v, aux_sym_6589⟩)
    rw [Equiv.symm_apply_apply] at h2
    have h2' : φ (y (e ⟨v, aux_sym_6589⟩)) = v := h2
    rw [← h2']
    exact h1
  have aux_sym_2720 : ∀ v ∈ Submodule.span ℂ b, c ⬝ᵥ v = 0 := by
    intro v aux_sym_6589
    induction aux_sym_6589 using Submodule.span_induction with
    | mem x hx => exact aux_sym_989 x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
  have hφ : φ ⟨x, hx⟩ ∈ Submodule.span ℂ b := by
    rw [h_step_26873]; exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  exact aux_sym_2720 _ hφ

theorem complex_norm_lt_lem_2 (l : AuxNs263) {F : aux_sym_2191 Y 1} (hF : F.mvpolyEvalDef_9) {h : Fin g → Y → ℂ}
    (hb : matrixComplexNormDef_2 F h 1) : ∀ (N : ℕ) (G : (Fin N → Y) → ℂ), (aux_decl_196 F N).aux_sym_8435 G →
    (aux_decl_196 F N).aux_sym_127 (fun y => ‖G y‖ₑ ^ 2) < ⊤ →
    ∃ d : (Fin N → Fin g) → ℂ, ∀ y ∈ (aux_decl_196 F N).Ω, G y = ∑ I, d I * ∏ j, h (I j) (y j)
  | 0, G, _, _ => ⟨fun _ => G default, fun y _ => by simp [Subsingleton.elim y default]⟩
  | N + 1, G, hG, hm => by
    classical
    obtain ⟨k, z, hz, hzi⟩ := aux_decl_252 hb
    let E : (Fin g → ℂ) →ₗ[ℂ] (Fin k → ℂ) := Matrix.mulVecLin (Matrix.of fun m i => h i (z m))
    have h_step_54047 : ∀ c m, E c m = ∑ i, c i * h i (z m) := fun c m => by
      simp [E, Matrix.mulVec, dotProduct, mul_comm]
    have hE : LinearMap.ker E = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      exact hzi c fun m => by rw [← h_step_54047, hc]; rfl
    obtain ⟨L, hL⟩ := E.exists_leftInverse_of_injective hE
    let A : Fin g → Fin k → ℂ := fun i m => L (fun j => if m = j then 1 else 0) i
    have h_step_32148 : ∀ w i, L w i = ∑ m, A i m * w m := by
      intro w i
      rw [LinearMap.pi_apply_eq_sum_univ L w]
      simp [A, Finset.sum_apply, mul_comm]
    let c : Fin g → (Fin N → Y) → ℂ := fun i y' => ∑ m, A i m * G (Fin.cons (z m) y')
    have aux_sym_10160 : ∀ y', (fun i => c i y') = L (fun m => G (Fin.cons (z m) y')) :=
      fun y' => funext fun i => (h_step_32148 _ i).symm
    have h_step_33400 : ∀ i, (aux_decl_196 F N).aux_sym_8435 (c i) := fun i =>
      of_complex_lem_818 _ fun m => aux_sym_8660 (of_complex_lem_225 _) (of_complex_lem_584 l hF hG (hz m))
    have h_step_32086 : ContinuousOn (fun y => ‖G y‖ₑ ^ 2) (aux_decl_196 F (N + 1)).Ω :=
      continuous_norm_of_complex_lem_2 (continuous_of_complex_lem_40 l hF hG)
    obtain ⟨hmeas, h_step_38784⟩ := aux_decl_566 l hF N h_step_32086
    rw [h_step_38784] at hm
    have hae := ae_lt_top' hmeas.aemeasurable hm.ne
    have h_step_52168 : ∀ y' : Fin N → Y, y' ∈ (aux_decl_196 F N).Ω →
        F.aux_sym_127 (fun aux_sym_3129 => ‖G (Fin.cons aux_sym_3129 y')‖ₑ ^ 2) < ⊤ →
        ∀ aux_sym_3129 ∈ F.Ω, G (Fin.cons aux_sym_3129 y') = ∑ i, c i y' * h i aux_sym_3129 := by
      intro y' hy' hfin
      let f : Y → ℂ := fun aux_sym_3129 => if aux_sym_3129 ∈ F.Ω then G (Fin.cons aux_sym_3129 y') else 0
      have hf : f ∈ F.aux_decl_76 0 := by
        refine ⟨fun O τ hτ => ?_, fun aux_sym_3129 hy0 => by simp [f, hy0], ?_⟩
        · refine (of_complex_lem_682 l hF hG hy' O τ hτ).congr fun ξ hξ => ?_
          simp [f, (hτ.2.2 ξ hξ).1]
        · simp only [Pi.zero_apply, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
          refine lt_of_le_of_lt (le_of_eq ?_) hfin
          exact aux_sym_10235 fun x hx => by simp [f, hx]
      obtain ⟨c', hc'⟩ := hb.2.2.1 f hf
      have aux_sym_1515 : (fun m => G (Fin.cons (z m) y')) = E c' := by
        funext m
        have := hc' (z m) (hz m)
        simp only [f, hz m, ite_true] at this
        rw [this, h_step_54047]
      have hcc : (fun i => c i y') = c' := by
        rw [aux_sym_10160, aux_sym_1515, ← LinearMap.comp_apply, hL, LinearMap.id_apply]
      intro aux_sym_3129 hy0
      have := hc' aux_sym_3129 hy0
      simp only [f, hy0, ite_true] at this
      rw [this]
      exact Finset.sum_congr rfl fun i _ => by rw [← congrFun hcc i]
    have aux_sym_3246 : ∀ y' ∈ (aux_decl_196 F N).Ω, ∀ aux_sym_3129 ∈ F.Ω, G (Fin.cons aux_sym_3129 y') = ∑ i, c i y' * h i aux_sym_3129 := by
      intro y' hy' aux_sym_3129 hy0
      let D : (Fin N → Y) → ℂ := fun y' => G (Fin.cons aux_sym_3129 y') - ∑ i, c i y' * h i aux_sym_3129
      have hD : (aux_decl_196 F N).aux_sym_8435 D :=
        aux_lem_11866 (of_complex_lem_584 l hF hG hy0) (of_complex_lem_818 _ fun i => aux_sym_8660 (h_step_33400 i) (of_complex_lem_225 _))
      obtain ⟨O, σ, hs, hO, hσ, -⟩ := eventually_nhds_eq_lem_8 l hF N y' hy'
      have hcont : ContinuousOn (D ∘ σ) O := (hD O σ hs).continuousOn
      set S := {ξ : AuxStruct22 N | ∑' y' : (aux_decl_196 F N).aux_sym_124 ξ,
        F.aux_sym_127 (fun aux_sym_3129 => ‖G (Fin.cons aux_sym_3129 y')‖ₑ ^ 2) < ⊤} with h_step_38171
      have aux_sym_6647 : ∀ ξ ∈ O ∩ S, (D ∘ σ) ξ = 0 := by
        rintro ξ ⟨h_step_28739, hξ⟩
        have hmem : σ ξ ∈ (aux_decl_196 F N).aux_sym_124 ξ := ⟨(hs.2.2 ξ h_step_28739).1, (hs.2.2 ξ h_step_28739).2⟩
        have hfin : F.aux_sym_127 (fun aux_sym_3129 => ‖G (Fin.cons aux_sym_3129 (σ ξ))‖ₑ ^ 2) < ⊤ :=
          lt_of_le_of_lt (ENNReal.le_tsum (f := fun y' : (aux_decl_196 F N).aux_sym_124 ξ =>
            F.aux_sym_127 fun aux_sym_3129 => ‖G (Fin.cons aux_sym_3129 y'.1)‖ₑ ^ 2) ⟨σ ξ, hmem⟩) hξ
        simp [D, h_step_52168 (σ ξ) (hs.2.2 ξ h_step_28739).1 hfin aux_sym_3129 hy0]
      have h_step_39047 : Dense S := Measure.dense_of_ae hae
      have aux_sym_446 : (aux_decl_196 F N).p y' ∈ closure (O ∩ S) := h_step_39047.open_subset_closure_inter hs.1 hO
      have h1 := ((hcont _ hO).mono Set.inter_subset_left).mem_closure_image aux_sym_446
      have h2 : (D ∘ σ) '' (O ∩ S) ⊆ {0} := by
        rintro _ ⟨ξ, hξ, rfl⟩; exact aux_sym_6647 ξ hξ
      have h3 := closure_mono h2 h1
      rw [closure_singleton, Set.mem_singleton_iff, Function.comp_apply, hσ] at h3
      exact sub_eq_zero.1 h3
    have aux_sym_7610 : ∀ i, (aux_decl_196 F N).aux_sym_127 (fun y' => ‖c i y'‖ₑ ^ 2) < ⊤ := by
      intro i
      refine lt_of_le_of_lt ?_ hm
      show ∫⁻ ξ, ∑' y' : (aux_decl_196 F N).aux_sym_124 ξ, ‖c i y'‖ₑ ^ 2 ≤ _
      refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun y' => ?_
      have hy' : y'.1 ∈ (aux_decl_196 F N).Ω := fun j => (aux_iff_lem_1979.1 y'.2 j).1
      rw [aux_sym_10235 (f' := fun aux_sym_3129 => ‖∑ i, c i y'.1 * h i aux_sym_3129‖ₑ ^ 2)
        fun aux_sym_3129 hy0 => by rw [aux_sym_3246 _ hy' _ hy0], norm_ennreal_eq_of_complex_lem_8 hb, aux_eq_lem_7042]
      exact Finset.single_le_sum (f := fun i => ‖c i y'.1‖ₑ ^ 2) (fun _ _ => bot_le)
        (Finset.mem_univ i)
    choose aux_sym_4684 h_step_12493 using fun i => complex_norm_lt_lem_2 l hF hb N (c i) (h_step_33400 i) (aux_sym_7610 i)
    refine ⟨fun I => aux_sym_4684 (I 0) (Fin.tail I), fun y hy => ?_⟩
    have hy' : Fin.tail y ∈ (aux_decl_196 F N).Ω := fun j => hy j.succ
    rw [← Fin.cons_self_tail y, aux_sym_3246 _ hy' _ (hy 0), aux_decl_412]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_step_12493 i _ hy']
    simp

end AuxNs1459

theorem AuxNs1459 : auxDef_10995 := by
  intro l g N Y _ F h hF hb
  exact ⟨AuxNs1459.complex_continuous_eq_lem_9 l hF hb N,
    fun G hG hm => AuxNs1459.complex_norm_lt_lem_2 l hF hb N G hG hm⟩

end aux_sym_5167.aux_sym_7962.aux_sym_3661
