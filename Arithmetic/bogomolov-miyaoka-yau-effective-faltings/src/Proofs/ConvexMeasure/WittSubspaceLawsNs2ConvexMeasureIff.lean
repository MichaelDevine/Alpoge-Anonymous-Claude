import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq

noncomputable section

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs410

variable {Y : Type} [TopologicalSpace Y] {g : ℕ}

theorem convex_measure_iff_lem_338 {F : MatrixLinearNs626 Y 1} {N : ℕ} {ξ : Space2 N} {y : Fin N → Y} :
    y ∈ (power_2 F N).abs_le_lem_6 ξ ↔ ∀ j, y j ∈ F.Ω ∧ F.p (y j) 0 = ξ j := by
  simp only [MatrixLinearNs626.abs_le_lem_6, power_2, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
    Set.mem_singleton_iff, funext_iff]
  exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

theorem convex_measure_iff_lem_170 (ξ : Space2 1) : (fun _ : Fin 1 => ξ 0) = ξ :=
  funext fun i => by rw [Subsingleton.elim i 0]

theorem convex_measure_iff_lem_224 {F : MatrixLinearNs626 Y 1} {t : ℂ} {x : Y} :
    x ∈ F.abs_le_lem_6 (fun _ => t) ↔ x ∈ F.Ω ∧ F.p x 0 = t := by
  simp only [MatrixLinearNs626.abs_le_lem_6, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, congrFun h2 0⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← convex_measure_iff_lem_170 (F.p x), h2]⟩

theorem convex_measure_eventually_lem_56 (l : CoreArithmeticNs134) {F : MatrixLinearNs626 Y 1} (hF : F.IsMvpolyPolyAbsNeZeroPred2) {x : Y} (hx : x ∈ F.Ω) :
    ∃ O τ, F.IsDiffOnDiffMemPred O τ ∧ F.p x ∈ O ∧ τ (F.p x) = x ∧
      ∀ᶠ x' in 𝓝[F.Ω] x, τ (F.p x') = x' := by
  obtain ⟨-, -, -, matrix_linear_eq_of_mvpoly_poly_lem_12, h_step_hyp_59684, -⟩ := l.deriv_sum_eq_of_analytic_lem 1 Y F hF
  obtain ⟨O, τ, hs, hO, hτ, -⟩ := (h_step_hyp_59684 0).1 (fun O σ _ => differentiableOn_const 0) x hx
  refine ⟨O, τ, hs, hO, hτ, ?_⟩
  have := matrix_linear_eq_of_mvpoly_poly_lem_12 O τ hs (F.p x) hO
  rwa [hτ] at this

theorem abs_mem_lem_302 {F : MatrixLinearNs626 Y 1} {N : ℕ} {h_step_hyp_54108 : Set (Space2 1)} {τ : Space2 1 → Y}
    {O : Set (Space2 N)} {σ : Space2 N → Fin N → Y} (h₀ : F.IsDiffOnDiffMemPred h_step_hyp_54108 τ)
    (h : (power_2 F N).IsDiffOnDiffMemPred O σ) :
    (power_2 F (N + 1)).IsDiffOnDiffMemPred {ξ | (fun _ => ξ 0) ∈ h_step_hyp_54108 ∧ Fin.tail ξ ∈ O}
      (fun ξ => Fin.cons (τ fun _ => ξ 0) (σ (Fin.tail ξ))) := by
  have hc0 : Continuous fun ξ : Space2 (N + 1) => (fun _ : Fin 1 => ξ 0) :=
    continuous_pi fun _ => continuous_apply 0
  have hct : Continuous fun ξ : Space2 (N + 1) => Fin.tail ξ :=
    continuous_pi fun j => continuous_apply j.succ
  refine ⟨(h₀.1.preimage hc0).inter (h.1.preimage hct), ?_, ?_⟩
  · refine continuousOn_pi.2 fun j => ?_
    refine Fin.cases ?_ (fun k => ?_) j
    · have := h₀.2.1.comp hc0.continuousOn
        (s := {ξ : Space2 (N + 1) | (fun _ => ξ 0) ∈ h_step_hyp_54108 ∧ Fin.tail ξ ∈ O}) (fun ξ hξ => hξ.1)
      simpa [Function.comp_def] using this
    · simpa using (continuousOn_pi.1 (h.2.1.comp hct.continuousOn (fun ξ hξ => hξ.2))) k
  · intro ξ hξ
    have h0 := h₀.2.2 _ hξ.1
    have h1 := h.2.2 _ hξ.2
    simp only [power_2, Set.mem_ofPred_eq] at h1 ⊢
    refine ⟨fun j => Fin.cases h0.1 (fun k => h1.1 k) j,
      funext fun j => Fin.cases ?_ (fun k => ?_) j⟩
    · simp [h0.2]
    · simpa [Fin.tail] using congrFun h1.2 k


theorem cont_eq_lem_346 (F : MatrixLinearNs626 Y 1) (x : Y) : (fun _ : Fin 1 => F.p x 0) = F.p x := convex_measure_iff_lem_170 _

theorem cont_prop_lem_6 (l : CoreArithmeticNs134) {F : MatrixLinearNs626 Y 1} (hF : F.IsMvpolyPolyAbsNeZeroPred2) (N : ℕ) :
    ContinuousOn (power_2 F N).p (power_2 F N).Ω := by
  obtain ⟨hpc, -⟩ := l.deriv_sum_eq_of_analytic_lem 1 Y F hF
  refine continuousOn_pi.2 fun j => ?_
  exact (continuous_apply 0).comp_continuousOn
    (hpc.comp (continuous_apply j).continuousOn fun y hy => hy j)

theorem abs_eventually_lem_32 (l : CoreArithmeticNs134) {F : MatrixLinearNs626 Y 1} (hF : F.IsMvpolyPolyAbsNeZeroPred2) :
    ∀ (N : ℕ) (y : Fin N → Y), y ∈ (power_2 F N).Ω → ∃ O σ, (power_2 F N).IsDiffOnDiffMemPred O σ ∧
      (power_2 F N).p y ∈ O ∧ σ ((power_2 F N).p y) = y ∧
      ∀ᶠ y' in 𝓝[(power_2 F N).Ω] y, σ ((power_2 F N).p y') = y'
  | 0, y, _ => ⟨univ, fun _ => y, ⟨isOpen_univ, continuousOn_const,
      fun _ _ => ⟨fun j => j.elim0, Subsingleton.elim _ _⟩⟩, trivial, rfl,
      Eventually.of_forall fun _ => Subsingleton.elim _ _⟩
  | N + 1, y, hy => by
    obtain ⟨h_step_hyp_54108, τ, h₀, h_le_hyp_7466, hτ, h_step_hyp_59432⟩ := convex_measure_eventually_lem_56 l hF (hy 0)
    obtain ⟨O, σ, h, hO, hσ, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := abs_eventually_lem_32 l hF N (Fin.tail y) (fun j => hy j.succ)
    have hp0 : ∀ y' : Fin (N + 1) → Y, (fun _ : Fin 1 => (power_2 F (N + 1)).p y' 0) = F.p (y' 0) :=
      fun y' => cont_eq_lem_346 F (y' 0)
    have matrix_linear_exists_lem_288 : ∀ y' : Fin (N + 1) → Y, Fin.tail ((power_2 F (N + 1)).p y') =
      (power_2 F N).p (Fin.tail y') := fun _ => rfl
    refine ⟨_, _, abs_mem_lem_302 h₀ h, ⟨by rw [hp0]; exact h_le_hyp_7466, by rw [matrix_linear_exists_lem_288]; exact hO⟩, ?_, ?_⟩
    · simp only [hp0, matrix_linear_exists_lem_288, hτ, hσ, Fin.cons_self_tail]
    · have t0 : Tendsto (fun y' : Fin (N + 1) → Y => y' 0) (𝓝[(power_2 F (N + 1)).Ω] y)
          (𝓝[F.Ω] (y 0)) :=
        (continuous_apply 0).continuousWithinAt.tendsto_nhdsWithin fun y' hy' => hy' 0
      have tt : Tendsto (fun y' : Fin (N + 1) → Y => Fin.tail y') (𝓝[(power_2 F (N + 1)).Ω] y)
          (𝓝[(power_2 F N).Ω] (Fin.tail y)) :=
        (continuous_pi fun j => continuous_apply j.succ).continuousWithinAt.tendsto_nhdsWithin
          fun y' hy' j => hy' j.succ
      filter_upwards [t0.eventually h_step_hyp_59432, tt.eventually matrix_linear_eq_of_mvpoly_poly_lem_12] with y' h1 h2
      simp only [hp0, matrix_linear_exists_lem_288, h1, h2, Fin.cons_self_tail]

theorem cont_prop_lem_90 (l : CoreArithmeticNs134) {F : MatrixLinearNs626 Y 1} (hF : F.IsMvpolyPolyAbsNeZeroPred2) {N : ℕ}
    {G : (Fin N → Y) → ℂ} (hG : (power_2 F N).ComplexAnalyticNs154 G) : ContinuousOn G (power_2 F N).Ω := by
  intro y hy
  obtain ⟨O, σ, hs, hO, hσ, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := abs_eventually_lem_32 l hF N y hy
  have hc : ContinuousAt (G ∘ σ) ((power_2 F N).p y) :=
    (hG O σ hs).continuousOn.continuousAt (hs.1.mem_nhds hO)
  have := hc.comp_continuousWithinAt (cont_prop_lem_6 l hF N y hy)
  refine this.congr_of_eventuallyEq (matrix_linear_eq_of_mvpoly_poly_lem_12.mono fun y' h => ?_) ?_
  · simp [h]
  · simp [hσ]

theorem sum_eq_of_matrix_lem_268 {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} {ι : Type}
    (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i, U.ComplexAnalyticNs154 (f i)) : U.ComplexAnalyticNs154 fun x => ∑ i ∈ s, f i x :=
  fun O σ h => by
    have : (fun x => ∑ i ∈ s, f i x) ∘ σ = fun ξ => ∑ i ∈ s, (f i ∘ σ) ξ := rfl
    rw [this]; exact DifferentiableOn.fun_sum fun i _ => hf i O σ h

theorem schemes_curves_prop_of_matrix_lem_10 {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} {f g : X → ℂ}
    (hf : U.ComplexAnalyticNs154 f) (hg : U.ComplexAnalyticNs154 g) : U.ComplexAnalyticNs154 fun x => f x * g x :=
  fun O σ h => (hf O σ h).mul (hg O σ h)

theorem convex_measure_eq_lem_2010 {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} (c : ℂ) :
    U.ComplexAnalyticNs154 fun _ => c := fun _ _ _ => differentiableOn_const c

theorem convex_measure_eq_lem_2720 {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} {f g : X → ℂ}
    (hf : U.ComplexAnalyticNs154 f) (hg : U.ComplexAnalyticNs154 g) : U.ComplexAnalyticNs154 fun x => f x - g x :=
  fun O σ h => (hf O σ h).sub (hg O σ h)

theorem convex_measure_eq_lem_5524 (l : CoreArithmeticNs134) {F : MatrixLinearNs626 Y 1} (hF : F.IsMvpolyPolyAbsNeZeroPred2) {N : ℕ}
    {G : (Fin (N + 1) → Y) → ℂ} (hG : (power_2 F (N + 1)).ComplexAnalyticNs154 G) {y' : Fin N → Y}
    (hy' : y' ∈ (power_2 F N).Ω) : F.ComplexAnalyticNs154 fun sumDef_200 => G (Fin.cons sumDef_200 y') := by
  intro h_step_hyp_54108 τ h₀
  obtain ⟨O, σ, h, hO, hσ, -⟩ := abs_eventually_lem_32 l hF N y' hy'
  have hd := hG _ _ (abs_mem_lem_302 h₀ h)
  let L : Space2 1 → Space2 (N + 1) := fun ξ => Fin.cons (ξ 0) ((power_2 F N).p y')
  have hL : Differentiable ℂ L := by
    refine differentiable_pi.2 fun j => Fin.cases ?_ (fun k => ?_) j
    · simpa [L] using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 1 => ℂ) 0
    · simp [L]
  refine (hd.comp hL.differentiableOn fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · simp only [L, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons, convex_measure_iff_lem_170]
    exact ⟨hξ, hO⟩
  · simp [L, convex_measure_iff_lem_170, hσ]

theorem convex_measure_eq_lem_4744 (l : CoreArithmeticNs134) {F : MatrixLinearNs626 Y 1} (hF : F.IsMvpolyPolyAbsNeZeroPred2) {N : ℕ}
    {G : (Fin (N + 1) → Y) → ℂ} (hG : (power_2 F (N + 1)).ComplexAnalyticNs154 G) {z : Y} (hz : z ∈ F.Ω) :
    (power_2 F N).ComplexAnalyticNs154 fun y' => G (Fin.cons z y') := by
  intro O σ h
  obtain ⟨h_step_hyp_54108, τ, h₀, h_le_hyp_7466, hτ, -⟩ := convex_measure_eventually_lem_56 l hF hz
  have hd := hG _ _ (abs_mem_lem_302 h₀ h)
  let L : Space2 N → Space2 (N + 1) := fun ξ => Fin.cons (F.p z 0) ξ
  have hL : Differentiable ℂ L := by
    refine differentiable_pi.2 fun j => Fin.cases ?_ (fun k => ?_) j
    · simp [L]
    · simpa [L] using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin N => ℂ) k
  refine (hd.comp hL.differentiableOn fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · simp only [L, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons, cont_eq_lem_346]
    exact ⟨h_le_hyp_7466, hξ⟩
  · simp [L, cont_eq_lem_346, hτ]


theorem convex_measure_finite_lem_14 {F : MatrixLinearNs626 Y 1} (hF : F.IsMvpolyPolyAbsNeZeroPred2) (N : ℕ) (ξ : Space2 N) :
    ((power_2 F N).abs_le_lem_6 ξ).Finite := by
  refine (Set.Finite.pi (t := fun j => F.abs_le_lem_6 (fun _ => ξ j)) fun j => hF.2.2.2 _).subset ?_
  intro y hy
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  intro j
  exact convex_measure_iff_lem_224.2 (convex_measure_iff_lem_338.1 hy j)

theorem convex_measure_prop_of_cont_measurable_lem_2 (l : CoreArithmeticNs134) {F : MatrixLinearNs626 Y 1} (hF : F.IsMvpolyPolyAbsNeZeroPred2) {f : Y → ℝ≥0∞}
    (hf : ContinuousOn f F.Ω) : Measurable fun ξ : Space2 1 => ∑' x : F.abs_le_lem_6 ξ, f x := by
  obtain ⟨⟨-, -, -, hμ⟩, -⟩ := l.mass 1 Y F hF
  let _ : MeasurableSpace F.Ω := borel F.Ω
  have _ : BorelSpace F.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, h⟩ := hμ
  exact (h f hf.domRestrict.measurable).1

theorem convex_measure_prop_of_cont_measurable_lem_4 (l : CoreArithmeticNs134) {F : MatrixLinearNs626 Y 1} (hF : F.IsMvpolyPolyAbsNeZeroPred2) (N : ℕ)
    {g : (Fin N → Y) → ℝ≥0∞} (hg : ContinuousOn g (power_2 F N).Ω) :
    Measurable fun ξ : Space2 N => ∑' y : (power_2 F N).abs_le_lem_6 ξ, g y := by
  classical
  obtain ⟨-, -, hconv, -⟩ := l.deriv_sum_eq_of_analytic_lem 1 Y F hF
  set V : Set (Space2 N) := {ξ | ∀ j, MvPolynomial.eval (fun _ => ξ j) F.Δ ≠ 0} with h_step_hyp_56340
  have hD : IsOpen {η : Space2 1 | MvPolynomial.eval η F.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval F.Δ) continuous_const
  have hcj : ∀ j : Fin N, Continuous fun ξ : Space2 N => (fun _ : Fin 1 => ξ j) :=
    fun j => continuous_pi fun _ => continuous_apply j
  have hV : IsOpen V := by
    have : V = ⋂ j, (fun ξ : Space2 N => (fun _ : Fin 1 => ξ j)) ⁻¹'
        {η : Space2 1 | MvPolynomial.eval η F.Δ ≠ 0} := by
      ext ξ; simp [h_step_hyp_56340]
    rw [this]; exact isOpen_iInter_of_finite fun j => hD.preimage (hcj j)
  set Φ := fun ξ : Space2 N => ∑' y : (power_2 F N).abs_le_lem_6 ξ, g y
  have hoff : ∀ ξ ∉ V, Φ ξ = 0 := by
    intro ξ hξ
    simp only [h_step_hyp_56340, Set.mem_ofPred_eq, not_forall, not_not] at hξ
    obtain ⟨j, hj⟩ := hξ
    refine ENNReal.tsum_eq_zero.2 fun y => absurd hj ?_
    have := convex_measure_iff_lem_338.1 y.2 j
    rw [← this.2, cont_eq_lem_346]
    exact hF.2.1 _ this.1
  have hon : ContinuousOn Φ V := by
    refine continuousOn_of_locally_continuousOn fun ξ hξ => ?_
    have hr : ∀ j, ∃ r > 0, ball (fun _ : Fin 1 => ξ j) r ⊆
        {η : Space2 1 | MvPolynomial.eval η F.Δ ≠ 0} :=
      fun j => Metric.isOpen_iff.1 hD _ (hξ j)
    choose r hr0 h_finrank_le_hyp_54 using hr
    have hs : ∀ j, ∃ σ : Fin F.deg_ne_lem → Space2 1 → Y,
        (∀ i, F.IsDiffOnDiffMemPred (ball (fun _ => ξ j) (r j)) (σ i)) ∧
        ∀ η ∈ ball (fun _ : Fin 1 => ξ j) (r j), BijOn (fun i => σ i η) univ (F.abs_le_lem_6 η) :=
      fun j => hconv _ isOpen_ball (convex_ball _ _) fun η hη => h_finrank_le_hyp_54 j hη
    choose σ hσ hbij using hs
    set t : Set (Space2 N) := {η | ∀ j, (fun _ : Fin 1 => η j) ∈ ball (fun _ : Fin 1 => ξ j) (r j)}
      with h_step_hyp_45322
    have ht : IsOpen t := by
      have : t = ⋂ j, (fun η : Space2 N => (fun _ : Fin 1 => η j)) ⁻¹'
          ball (fun _ : Fin 1 => ξ j) (r j) := by
        ext η; simp [h_step_hyp_45322]
      rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_ball.preimage (hcj j)
    have h_mem_hyp_2308 : ξ ∈ t := fun j => mem_ball_self (hr0 j)
    refine ⟨t, ht, h_mem_hyp_2308, ?_⟩
    have heq : ∀ η ∈ t, Φ η = ∑ K : Fin N → Fin F.deg_ne_lem,
        g (fun j => σ j (K j) (fun _ => η j)) := by
      intro η hη
      have hmem : ∀ K : Fin N → Fin F.deg_ne_lem,
          (fun j => σ j (K j) (fun _ => η j)) ∈ (power_2 F N).abs_le_lem_6 η := by
        intro K
        refine convex_measure_iff_lem_338.2 fun j => ?_
        exact convex_measure_iff_lem_224.1 ((hbij j _ (hη j)).mapsTo (Set.mem_univ (K j)))
      let e : (Fin N → Fin F.deg_ne_lem) → (power_2 F N).abs_le_lem_6 η := fun K => ⟨_, hmem K⟩
      have he : Function.Bijective e := by
        constructor
        · intro K K' hK
          funext j
          exact (hbij j _ (hη j)).injOn (Set.mem_univ _) (Set.mem_univ _)
            (congrFun (congrArg Subtype.val hK) j)
        · intro y
          have : ∀ j, ∃ k, σ j k (fun _ => η j) = y.1 j := by
            intro j
            obtain ⟨k, -, hk⟩ := (hbij j _ (hη j)).surjOn (convex_measure_iff_lem_224.2 (convex_measure_iff_lem_338.1 y.2 j))
            exact ⟨k, hk⟩
          choose K hK using this
          exact ⟨K, Subtype.ext (funext hK)⟩
      show ∑' y : (power_2 F N).abs_le_lem_6 η, g y = _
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


theorem convex_measure_eq_of_sum_lem_10 (F : MatrixLinearNs626 Y 1) (N : ℕ) (t : ℂ) (ξ : Space2 N)
    (g : (Fin (N + 1) → Y) → ℝ≥0∞) :
    ∑' y : (power_2 F (N + 1)).abs_le_lem_6 (Fin.cons t ξ), g y =
      ∑' y' : (power_2 F N).abs_le_lem_6 ξ, ∑' sumDef_200 : F.abs_le_lem_6 (fun _ => t), g (Fin.cons sumDef_200 y') := by
  let e : F.abs_le_lem_6 (fun _ => t) × (power_2 F N).abs_le_lem_6 ξ ≃ (power_2 F (N + 1)).abs_le_lem_6 (Fin.cons t ξ) :=
    { toFun := fun p => ⟨Fin.cons p.1.1 p.2.1, convex_measure_iff_lem_338.2 fun j => Fin.cases
        (by simpa using convex_measure_iff_lem_224.1 p.1.2) (fun k => by simpa using convex_measure_iff_lem_338.1 p.2.2 k) j⟩
      invFun := fun y => (⟨y.1 0, convex_measure_iff_lem_224.2 (by simpa using convex_measure_iff_lem_338.1 y.2 0)⟩,
        ⟨Fin.tail y.1, convex_measure_iff_lem_338.2 fun k => by simpa [Fin.tail] using convex_measure_iff_lem_338.1 y.2 k.succ⟩)
      left_inv := fun p => by ext <;> simp
      right_inv := fun y => by ext1; simp }
  rw [← e.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  rfl

theorem matrixNormDef (l : CoreArithmeticNs134) {F : MatrixLinearNs626 Y 1} (hF : F.IsMvpolyPolyAbsNeZeroPred2) (N : ℕ)
    {g : (Fin (N + 1) → Y) → ℝ≥0∞} (hg : ContinuousOn g (power_2 F (N + 1)).Ω) :
    Measurable (fun ξ : Space2 N => ∑' y' : (power_2 F N).abs_le_lem_6 ξ,
      F.mass_2 fun sumDef_200 => g (Fin.cons sumDef_200 y')) ∧
    (power_2 F (N + 1)).mass_2 g =
      ∫⁻ ξ, ∑' y' : (power_2 F N).abs_le_lem_6 ξ, F.mass_2 fun sumDef_200 => g (Fin.cons sumDef_200 y') := by
  have hΦ := convex_measure_prop_of_cont_measurable_lem_4 l hF (N + 1) hg
  set Φ := fun ξ : Space2 (N + 1) => ∑' y : (power_2 F (N + 1)).abs_le_lem_6 ξ, g y with h_step_hyp_9482
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0
  have hmp : MeasurePreserving e.symm ((volume : Measure ℂ).prod (volume : Measure (Space2 N)))
      volume := (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0).symm
  have he : ∀ t val_fld_48, e.symm (t, val_fld_48) = Fin.cons t val_fld_48 := fun t val_fld_48 => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  have hfu := volume_preserving_funUnique (Fin 1) ℂ
  have core_arithmetic_prop_lem_2620 : ∀ val_fld_48, ∫⁻ t, Φ (e.symm (t, val_fld_48)) =
      ∑' y' : (power_2 F N).abs_le_lem_6 val_fld_48, F.mass_2 fun sumDef_200 => g (Fin.cons sumDef_200 y') := by
    intro val_fld_48
    have : Countable ((power_2 F N).abs_le_lem_6 val_fld_48) := (convex_measure_finite_lem_14 hF N val_fld_48).countable.to_subtype
    simp_rw [he, h_step_hyp_9482, convex_measure_eq_of_sum_lem_10]
    have hmeas : ∀ y' : (power_2 F N).abs_le_lem_6 val_fld_48,
        Measurable fun ξ : Space2 1 => ∑' sumDef_200 : F.abs_le_lem_6 ξ, g (Fin.cons sumDef_200 y'.1) := by
      intro y'
      have hcons : Continuous fun sumDef_200 : Y => (Fin.cons sumDef_200 y'.1 : Fin (N + 1) → Y) :=
        continuous_pi fun j =>
          Fin.cases (by simpa using continuous_id') (fun k => by simpa using continuous_const) j
      exact convex_measure_prop_of_cont_measurable_lem_2 l hF (f := fun sumDef_200 => g (Fin.cons sumDef_200 y'.1)) (hg.comp hcons.continuousOn
        fun sumDef_200 hy0 => show ∀ j, _ ∈ F.Ω from fun j =>
          Fin.cases (by simpa using hy0) (fun k => by simpa using (convex_measure_iff_lem_338.1 y'.2 k).1) j)
    have hc : Measurable fun t : ℂ => (fun _ : Fin 1 => t) :=
      (continuous_pi fun _ => continuous_id).measurable
    rw [lintegral_tsum (f := fun (y' : (power_2 F N).abs_le_lem_6 val_fld_48) (t : ℂ) =>
      ∑' sumDef_200 : F.abs_le_lem_6 (fun _ => t), g (Fin.cons sumDef_200 y'.1))
      fun y' => ((hmeas y').comp hc).aemeasurable]
    congr 1; funext y'
    unfold MatrixLinearNs626.mass_2
    rw [← hfu.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding]
    congr 1; funext ξ
    rw [show (fun _ : Fin 1 => (MeasurableEquiv.funUnique (Fin 1) ℂ) ξ) = ξ from convex_measure_iff_lem_170 ξ]
  refine ⟨?_, ?_⟩
  · have := (hΦ.comp e.symm.measurable).lintegral_prod_left' (μ := (volume : Measure ℂ))
    simpa only [Function.comp_def, core_arithmetic_prop_lem_2620] using this
  · have h1 : (power_2 F (N + 1)).mass_2 g = ∫⁻ ξ, Φ ξ := rfl
    rw [h1, ← hmp.lintegral_comp_emb e.symm.measurableEmbedding Φ,
      lintegral_prod_symm' (fun z => Φ (e.symm z)) (hΦ.comp e.symm.measurable)]
    congr 1; funext val_fld_48
    exact core_arithmetic_prop_lem_2620 val_fld_48


theorem convex_measure_eq_lem_1254 (F : MatrixLinearNs626 Y 1) (f : (Fin 0 → Y) → ℝ≥0∞) :
    (power_2 F 0).mass_2 f = f default := by
  have hs : ∀ ξ : Space2 0, (power_2 F 0).abs_le_lem_6 ξ = univ := fun ξ => by
    ext y; simp [convex_measure_iff_lem_338]
  unfold MatrixLinearNs626.mass_2
  simp only [tsum_subtype, hs, Set.indicator_univ, tsum_fintype, Fintype.sum_unique]
  rw [lintegral_const]
  simp [volume_pi]

theorem core_arithmetic_eq_lem_23912 {X : Type} {n : ℕ} {U : MatrixLinearNs626 X n} {f f' : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, f x = f' x) : U.mass_2 f = U.mass_2 f' := by
  unfold MatrixLinearNs626.mass_2
  congr 1; funext ξ; congr 1; funext x; exact h x.1 x.2.1

theorem tensor_liouville_eq_lem_412 {ι : Type} [Fintype ι] (c : ι → ℂ) :
    ENNReal.ofReal (matrixNormSumDef c) = ∑ i, ‖c i‖ₑ ^ 2 := by
  unfold matrixNormSumDef
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  congr 1; funext i
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem matrix_eq_lem_1386 (c : Fin g → ℂ) :
    (star c ⬝ᵥ (1 : Matrix (Fin g) (Fin g) ℂ).mulVec c).re = matrixNormSumDef c := by
  rw [Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, matrixNormSumDef]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

theorem norm_sum_eq_lem_22 {F : MatrixLinearNs626 Y 1} {h : Fin g → Y → ℂ} (hb : IsNormSumMatrixExistsPred F h 1) (c : Fin g → ℂ) :
    F.mass_2 (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = ENNReal.ofReal (matrixNormSumDef c) := by
  rw [hb.2.2.2 c, matrix_eq_lem_1386]

theorem cont_norm_eq_lem_8 {X : Type} [TopologicalSpace X] {s : Set X} {f : X → ℂ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x => ‖f x‖ₑ ^ 2) s :=
  (ENNReal.continuous_pow 2).comp_continuousOn hf.enorm

theorem cont_sum_prod_eq_lem {F : MatrixLinearNs626 Y 1} {h : Fin g → Y → ℂ} (hh : ∀ i, ContinuousOn (h i) F.Ω)
    (N : ℕ) (d : (Fin N → Fin g) → ℂ) :
    ContinuousOn (fun y : Fin N → Y => ∑ I, d I * ∏ j, h (I j) (y j)) (power_2 F N).Ω :=
  continuousOn_finsetSum _ fun I _ => continuousOn_const.mul (continuousOn_finsetProd _ fun j _ =>
    (hh (I j)).comp (continuous_apply j).continuousOn fun _ hy => hy j)

theorem sum_eq_lem_48 {M : Type} [AddCommMonoid M] {N : ℕ} (f : (Fin (N + 1) → Fin g) → M) :
    ∑ I, f I = ∑ i, ∑ I' : Fin N → Fin g, f (Fin.cons i I') := by
  rw [← (Fin.consEquiv fun _ => Fin g).sum_comp, Fintype.sum_prod_type]; rfl

theorem sum_exists_lem_8 {N : ℕ} (h : Fin g → Y → ℂ) (d : (Fin (N + 1) → Fin g) → ℂ) (sumDef_200 : Y)
    (y' : Fin N → Y) :
    ∑ I, d I * ∏ j, h (I j) ((Fin.cons sumDef_200 y' : Fin (N + 1) → Y) j) =
      ∑ i, (∑ I' : Fin N → Fin g, d (Fin.cons i I') * ∏ j, h (I' j) (y' j)) * h i sumDef_200 := by
  rw [sum_eq_lem_48]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun I' _ => ?_
  rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring

theorem cont_prop_of_norm_abs_lem (l : CoreArithmeticNs134) {F : MatrixLinearNs626 Y 1} (hF : F.IsMvpolyPolyAbsNeZeroPred2) {h : Fin g → Y → ℂ}
    (hb : IsNormSumMatrixExistsPred F h 1) : ∀ (N : ℕ) (d : (Fin N → Fin g) → ℂ),
    (power_2 F N).mass_2 (fun y => ‖∑ I, d I * ∏ j, h (I j) (y j)‖ₑ ^ 2) = ENNReal.ofReal (matrixNormSumDef d)
  | 0, d => by
    rw [convex_measure_eq_lem_1254, tensor_liouville_eq_lem_412]
    simp
  | N + 1, d => by
    have hh : ∀ i, ContinuousOn (h i) F.Ω := fun i =>
      (l.deriv_sum_eq_of_analytic_lem 1 Y F hF).2.2.2.2.2.1 (h i) (hb.2.1 i)
    rw [(matrixNormDef l hF N (cont_norm_eq_lem_8 (cont_sum_prod_eq_lem hh (N + 1) d))).2]
    set c : Fin g → (Fin N → Y) → ℂ := fun i y' =>
      ∑ I' : Fin N → Fin g, d (Fin.cons i I') * ∏ j, h (I' j) (y' j) with h_step_hyp_53444
    have core_arithmetic_prop_lem_2620 : ∀ y' : Fin N → Y,
        F.mass_2 (fun sumDef_200 => ‖∑ I, d I * ∏ j, h (I j) ((Fin.cons sumDef_200 y' : Fin (N + 1) → Y) j)‖ₑ ^ 2)
          = ∑ i, ‖c i y'‖ₑ ^ 2 := by
      intro y'
      simp only [sum_exists_lem_8]
      rw [← tensor_liouville_eq_lem_412, ← norm_sum_eq_lem_22 hb]
    simp only [core_arithmetic_prop_lem_2620]
    have hswap : ∀ ξ : Space2 N, ∑' y' : (power_2 F N).abs_le_lem_6 ξ, ∑ i, ‖c i y'‖ₑ ^ 2 =
        ∑ i, ∑' y' : (power_2 F N).abs_le_lem_6 ξ, ‖c i y'‖ₑ ^ 2 := fun ξ =>
      Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    simp only [hswap]
    rw [lintegral_finsetSum _ fun i _ =>
      convex_measure_prop_of_cont_measurable_lem_4 l hF N (cont_norm_eq_lem_8 (cont_sum_prod_eq_lem hh N fun I' => d (Fin.cons i I')))]
    have hi : ∀ i, ∫⁻ ξ, ∑' y' : (power_2 F N).abs_le_lem_6 ξ, ‖c i y'‖ₑ ^ 2 =
        ENNReal.ofReal (matrixNormSumDef fun I' => d (Fin.cons i I')) := fun i =>
      cont_prop_of_norm_abs_lem l hF hb N fun I' => d (Fin.cons i I')
    refine (Finset.sum_congr rfl fun i _ => hi i).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (f := fun i => matrixNormSumDef fun I' => d (Fin.cons i I'))
      fun i _ => by unfold matrixNormSumDef; positivity]
    congr 1
    unfold matrixNormSumDef
    rw [sum_eq_lem_48]


theorem mvpoly_poly_val_le_lem {F : MatrixLinearNs626 Y 1} {h : Fin g → Y → ℂ} (hb : IsNormSumMatrixExistsPred F h 1) (c : Fin g → ℂ)
    (hc : ∀ y ∈ F.Ω, ∑ i, c i * h i y = 0) : c = 0 := by
  have h0 : F.mass_2 (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = 0 := by
    rw [core_arithmetic_eq_lem_23912 (f' := fun _ => 0) fun y hy => by simp [hc y hy]]
    simp [MatrixLinearNs626.mass_2]
  rw [norm_sum_eq_lem_22 hb, ENNReal.ofReal_eq_zero] at h0
  unfold matrixNormSumDef at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖c i‖)).1
    (le_antisymm h0 (Finset.sum_nonneg fun i _ => sq_nonneg _))
  funext i
  simpa using h1 i (Finset.mem_univ i)

theorem points_2 {F : MatrixLinearNs626 Y 1} {h : Fin g → Y → ℂ} (hb : IsNormSumMatrixExistsPred F h 1) :
    ∃ (k : ℕ) (z : Fin k → Y), (∀ m, z m ∈ F.Ω) ∧
      ∀ c : Fin g → ℂ, (∀ m, ∑ i, c i * h i (z m) = 0) → c = 0 := by
  classical
  let φ : F.Ω → (Fin g → ℂ) := fun y i => h i y
  obtain ⟨b, h_le_hyp_6578, h_mem_hyp_2074, hli⟩ := exists_linearIndependent ℂ (Set.range φ)
  have : Finite b := hli.finite
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin b
  have hy : ∀ m : Fin k, ∃ y : F.Ω, φ y = (e.symm m).1 := fun m => h_le_hyp_6578 (e.symm m).2
  choose y hy using hy
  refine ⟨k, fun m => (y m).1, fun m => (y m).2, fun c hc => mvpoly_poly_val_le_lem hb c fun x hx => ?_⟩
  have polynomial_rings_eq_lem_496 : ∀ v ∈ b, c ⬝ᵥ v = 0 := by
    intro v core_arithmetic_eq_lem_15176
    have h1 := hc (e ⟨v, core_arithmetic_eq_lem_15176⟩)
    have h2 := hy (e ⟨v, core_arithmetic_eq_lem_15176⟩)
    rw [Equiv.symm_apply_apply] at h2
    have h2' : φ (y (e ⟨v, core_arithmetic_eq_lem_15176⟩)) = v := h2
    rw [← h2']
    exact h1
  have mvpoly_poly_submodule_exists_lem_6 : ∀ v ∈ Submodule.span ℂ b, c ⬝ᵥ v = 0 := by
    intro v core_arithmetic_eq_lem_15176
    induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
    | mem x hx => exact polynomial_rings_eq_lem_496 x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
  have hφ : φ ⟨x, hx⟩ ∈ Submodule.span ℂ b := by
    rw [h_mem_hyp_2074]; exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  exact mvpoly_poly_submodule_exists_lem_6 _ hφ

theorem abs_sum_mem_of_norm_lem_2 (l : CoreArithmeticNs134) {F : MatrixLinearNs626 Y 1} (hF : F.IsMvpolyPolyAbsNeZeroPred2) {h : Fin g → Y → ℂ}
    (hb : IsNormSumMatrixExistsPred F h 1) : ∀ (N : ℕ) (G : (Fin N → Y) → ℂ), (power_2 F N).ComplexAnalyticNs154 G →
    (power_2 F N).mass_2 (fun y => ‖G y‖ₑ ^ 2) < ⊤ →
    ∃ d : (Fin N → Fin g) → ℂ, ∀ y ∈ (power_2 F N).Ω, G y = ∑ I, d I * ∏ j, h (I j) (y j)
  | 0, G, _, _ => ⟨fun _ => G default, fun y _ => by simp [Subsingleton.elim y default]⟩
  | N + 1, G, hG, hm => by
    classical
    obtain ⟨k, z, hz, hzi⟩ := points_2 hb
    let E : (Fin g → ℂ) →ₗ[ℂ] (Fin k → ℂ) := Matrix.mulVecLin (Matrix.of fun m i => h i (z m))
    have h_step_hyp_61088 : ∀ c m, E c m = ∑ i, c i * h i (z m) := fun c m => by
      simp [E, Matrix.mulVec, dotProduct, mul_comm]
    have hE : LinearMap.ker E = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      exact hzi c fun m => by rw [← h_step_hyp_61088, hc]; rfl
    obtain ⟨L, hL⟩ := E.exists_leftInverse_of_injective hE
    let A : Fin g → Fin k → ℂ := fun i m => L (fun j => if m = j then 1 else 0) i
    have h_step_hyp_36432 : ∀ w i, L w i = ∑ m, A i m * w m := by
      intro w i
      rw [LinearMap.pi_apply_eq_sum_univ L w]
      simp [A, Finset.sum_apply, mul_comm]
    let c : Fin g → (Fin N → Y) → ℂ := fun i y' => ∑ m, A i m * G (Fin.cons (z m) y')
    have prop_fld_2202 : ∀ y', (fun i => c i y') = L (fun m => G (Fin.cons (z m) y')) :=
      fun y' => funext fun i => (h_step_hyp_36432 _ i).symm
    have h_step_hyp_37822 : ∀ i, (power_2 F N).ComplexAnalyticNs154 (c i) := fun i =>
      sum_eq_of_matrix_lem_268 _ fun m => schemes_curves_prop_of_matrix_lem_10 (convex_measure_eq_lem_2010 _) (convex_measure_eq_lem_4744 l hF hG (hz m))
    have h_cont_hyp_150 : ContinuousOn (fun y => ‖G y‖ₑ ^ 2) (power_2 F (N + 1)).Ω :=
      cont_norm_eq_lem_8 (cont_prop_lem_90 l hF hG)
    obtain ⟨hmeas, h_step_hyp_43902⟩ := matrixNormDef l hF N h_cont_hyp_150
    rw [h_step_hyp_43902] at hm
    have hae := ae_lt_top' hmeas.aemeasurable hm.ne
    have h_step_hyp_58940 : ∀ y' : Fin N → Y, y' ∈ (power_2 F N).Ω →
        F.mass_2 (fun sumDef_200 => ‖G (Fin.cons sumDef_200 y')‖ₑ ^ 2) < ⊤ →
        ∀ sumDef_200 ∈ F.Ω, G (Fin.cons sumDef_200 y') = ∑ i, c i y' * h i sumDef_200 := by
      intro y' hy' hfin
      let f : Y → ℂ := fun sumDef_200 => if sumDef_200 ∈ F.Ω then G (Fin.cons sumDef_200 y') else 0
      have hf : f ∈ F.matrix_linear_eventually_lem_2 0 := by
        refine ⟨fun O τ hτ => ?_, fun sumDef_200 hy0 => by simp [f, hy0], ?_⟩
        · refine (convex_measure_eq_lem_5524 l hF hG hy' O τ hτ).congr fun ξ hξ => ?_
          simp [f, (hτ.2.2 ξ hξ).1]
        · simp only [Pi.zero_apply, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
          refine lt_of_le_of_lt (le_of_eq ?_) hfin
          exact core_arithmetic_eq_lem_23912 fun x hx => by simp [f, hx]
      obtain ⟨c', hc'⟩ := hb.2.2.1 f hf
      have zmodDef_48 : (fun m => G (Fin.cons (z m) y')) = E c' := by
        funext m
        have := hc' (z m) (hz m)
        simp only [f, hz m, ite_true] at this
        rw [this, h_step_hyp_61088]
      have hcc : (fun i => c i y') = c' := by
        rw [prop_fld_2202, zmodDef_48, ← LinearMap.comp_apply, hL, LinearMap.id_apply]
      intro sumDef_200 hy0
      have := hc' sumDef_200 hy0
      simp only [f, hy0, ite_true] at this
      rw [this]
      exact Finset.sum_congr rfl fun i _ => by rw [← congrFun hcc i]
    have core_arithmetic_eq_lem_7230 : ∀ y' ∈ (power_2 F N).Ω, ∀ sumDef_200 ∈ F.Ω, G (Fin.cons sumDef_200 y') = ∑ i, c i y' * h i sumDef_200 := by
      intro y' hy' sumDef_200 hy0
      let D : (Fin N → Y) → ℂ := fun y' => G (Fin.cons sumDef_200 y') - ∑ i, c i y' * h i sumDef_200
      have hD : (power_2 F N).ComplexAnalyticNs154 D :=
        convex_measure_eq_lem_2720 (convex_measure_eq_lem_4744 l hF hG hy0) (sum_eq_of_matrix_lem_268 _ fun i => schemes_curves_prop_of_matrix_lem_10 (h_step_hyp_37822 i) (convex_measure_eq_lem_2010 _))
      obtain ⟨O, σ, hs, hO, hσ, -⟩ := abs_eventually_lem_32 l hF N y' hy'
      have hcont : ContinuousOn (D ∘ σ) O := (hD O σ hs).continuousOn
      set S := {ξ : Space2 N | ∑' y' : (power_2 F N).abs_le_lem_6 ξ,
        F.mass_2 (fun sumDef_200 => ‖G (Fin.cons sumDef_200 y')‖ₑ ^ 2) < ⊤} with h_step_hyp_43226
      have witt_subspace_eq_zero_lem_174 : ∀ ξ ∈ O ∩ S, (D ∘ σ) ξ = 0 := by
        rintro ξ ⟨h_mem_hyp_2202, hξ⟩
        have hmem : σ ξ ∈ (power_2 F N).abs_le_lem_6 ξ := ⟨(hs.2.2 ξ h_mem_hyp_2202).1, (hs.2.2 ξ h_mem_hyp_2202).2⟩
        have hfin : F.mass_2 (fun sumDef_200 => ‖G (Fin.cons sumDef_200 (σ ξ))‖ₑ ^ 2) < ⊤ :=
          lt_of_le_of_lt (ENNReal.le_tsum (f := fun y' : (power_2 F N).abs_le_lem_6 ξ =>
            F.mass_2 fun sumDef_200 => ‖G (Fin.cons sumDef_200 y'.1)‖ₑ ^ 2) ⟨σ ξ, hmem⟩) hξ
        simp [D, h_step_hyp_58940 (σ ξ) (hs.2.2 ξ h_mem_hyp_2202).1 hfin sumDef_200 hy0]
      have h_cont_eq_hyp : Dense S := Measure.dense_of_ae hae
      have polynomial_rings_eq_lem_148 : (power_2 F N).p y' ∈ closure (O ∩ S) := h_cont_eq_hyp.open_subset_closure_inter hs.1 hO
      have h1 := ((hcont _ hO).mono Set.inter_subset_left).mem_closure_image polynomial_rings_eq_lem_148
      have h2 : (D ∘ σ) '' (O ∩ S) ⊆ {0} := by
        rintro _ ⟨ξ, hξ, rfl⟩; exact witt_subspace_eq_zero_lem_174 ξ hξ
      have h3 := closure_mono h2 h1
      rw [closure_singleton, Set.mem_singleton_iff, Function.comp_apply, hσ] at h3
      exact sub_eq_zero.1 h3
    have abs_eq_lem_1044 : ∀ i, (power_2 F N).mass_2 (fun y' => ‖c i y'‖ₑ ^ 2) < ⊤ := by
      intro i
      refine lt_of_le_of_lt ?_ hm
      show ∫⁻ ξ, ∑' y' : (power_2 F N).abs_le_lem_6 ξ, ‖c i y'‖ₑ ^ 2 ≤ _
      refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun y' => ?_
      have hy' : y'.1 ∈ (power_2 F N).Ω := fun j => (convex_measure_iff_lem_338.1 y'.2 j).1
      rw [core_arithmetic_eq_lem_23912 (f' := fun sumDef_200 => ‖∑ i, c i y'.1 * h i sumDef_200‖ₑ ^ 2)
        fun sumDef_200 hy0 => by rw [core_arithmetic_eq_lem_7230 _ hy' _ hy0], norm_sum_eq_lem_22 hb, tensor_liouville_eq_lem_412]
      exact Finset.single_le_sum (f := fun i => ‖c i y'.1‖ₑ ^ 2) (fun _ _ => bot_le)
        (Finset.mem_univ i)
    choose mvpoly_poly_det_exists_lem_2 h_diff_on_diff_hyp_6 using fun i => abs_sum_mem_of_norm_lem_2 l hF hb N (c i) (h_step_hyp_37822 i) (abs_eq_lem_1044 i)
    refine ⟨fun I => mvpoly_poly_det_exists_lem_2 (I 0) (Fin.tail I), fun y hy => ?_⟩
    have hy' : Fin.tail y ∈ (power_2 F N).Ω := fun j => hy j.succ
    rw [← Fin.cons_self_tail y, core_arithmetic_eq_lem_7230 _ hy' _ (hy 0), sum_exists_lem_8]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_diff_on_diff_hyp_6 i _ hy']
    simp

end ConvexMeasureNs410

theorem ConvexMeasureNs410 : IsLinearRecurrenceEqPred184 := by
  intro l g N Y _ F h hF hb
  exact ⟨ConvexMeasureNs410.cont_prop_of_norm_abs_lem l hF hb N,
    fun G hG hm => ConvexMeasureNs410.abs_sum_mem_of_norm_lem_2 l hF hb N G hG hm⟩

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
