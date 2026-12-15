import Proofs.MatrixLinear.Count2MvpolyPolySubmodule

noncomputable section

namespace Arithmetic2.MilnorWood.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space2 matrixNormSumDef)

namespace MatrixLinearNs2582

theorem matrix_linear_prop_lem_2442 {F G : ℂ → ℂ} {a : ℤ} (hF : IsNormEventuallyPred F a) (hG : IsNormEventuallyPred G a) :
    IsNormEventuallyPred (F + G) a := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  refine ⟨c + d, ?_⟩
  filter_upwards [hc, hd] with s h1 h2
  calc ‖(F + G) s‖ ≤ ‖F s‖ + ‖G s‖ := norm_add_le _ _
    _ ≤ c * ‖s‖ ^ a + d * ‖s‖ ^ a := add_le_add h1 h2
    _ = (c + d) * ‖s‖ ^ a := by ring

theorem matrix_linear_eq_lem_4236 {F : ℂ → ℂ} {a : ℤ} (c : ℂ) (hF : IsNormEventuallyPred F a) : IsNormEventuallyPred (c • F) a := by
  obtain ⟨d, hd⟩ := hF
  refine ⟨‖c‖ * d, ?_⟩
  filter_upwards [hd] with s h
  rw [Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem norm_eventually_lem_2 (a : ℤ) : IsNormEventuallyPred 0 a := ⟨0, Filter.Eventually.of_forall fun s => by simp⟩

theorem norm_eventually_lem_8 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ≤ 1 := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)]
    with s hs
  simpa using hs

theorem matrix_linear_eq_lem_12138 {F : ℂ → ℂ} {a b : ℤ} (hF : IsNormEventuallyPred F a) (h : b ≤ a) : IsNormEventuallyPred F b := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨max c 0, ?_⟩
  filter_upwards [hc, norm_eventually_lem_8, self_mem_nhdsWithin] with s hs hs1 hs0
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
  calc ‖F s‖ ≤ c * ‖s‖ ^ a := hs
    _ ≤ max c 0 * ‖s‖ ^ a :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hpos.le _)
    _ ≤ max c 0 * ‖s‖ ^ b :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ hpos hs1 h) (le_max_right _ _)

theorem matrix_linear_prop_lem_1712 {F G : ℂ → ℂ} {a : ℤ} (hF : IsNormEventuallyPred F a)
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), F s = G s) : IsNormEventuallyPred G a := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨c, by filter_upwards [hc, h] with s h1 h2; rwa [← h2]⟩

theorem matrix_linear_eq_lem_4098 {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} {f g : X → ℂ}
    (hf : U.ComplexAnalyticNs154 f) (hg : U.ComplexAnalyticNs154 g) : U.ComplexAnalyticNs154 (f + g) :=
  fun O σ h => (hf O σ h).add (hg O σ h)

theorem matrix_linear_prop_lem_1250 {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} {f : X → ℂ} (c : ℂ)
    (hf : U.ComplexAnalyticNs154 f) : U.ComplexAnalyticNs154 (c • f) :=
  fun O σ h => (hf O σ h).const_smul c

theorem mvpoly_poly_ideal_eq_lem_126 {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} : U.ComplexAnalyticNs154 0 :=
  fun _ _ _ => differentiableOn_const 0

def matrixLinearDef_1202 {X : Type} [TopologicalSpace X] (C : MatrixLinearNs626 X 1) {k : ℕ} (β : Fin k → Option ℂ)
    (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (ν : Fin k → ℤ) (m : ℤ) : Submodule ℂ (X → ℂ) where
  carrier := matrixLinearDef_1330 C β e σ ν m
  add_mem' := fun {f g} hf hg => ⟨matrix_linear_eq_lem_4098 hf.1 hg.1, fun x hx => by simp [hf.2.1 x hx, hg.2.1 x hx],
    fun i => matrix_linear_prop_lem_2442 (hf.2.2 i) (hg.2.2 i)⟩
  zero_mem' := ⟨mvpoly_poly_ideal_eq_lem_126, fun _ _ => rfl, fun _ => norm_eventually_lem_2 _⟩
  smul_mem' := fun c f hf => ⟨matrix_linear_prop_lem_1250 c hf.1, fun x hx => by simp [hf.2.1 x hx],
    fun i => matrix_linear_eq_lem_4236 c (hf.2.2 i)⟩

theorem matrix_linear_iff_lem_118 {X : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {ν : Fin k → ℤ} {m : ℤ} {f : X → ℂ} :
    f ∈ matrixLinearDef_1202 C β e σ ν m ↔ f ∈ matrixLinearDef_1330 C β e σ ν m := Iff.rfl

theorem mono_prop_lem_20 {X : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {ν : Fin k → ℤ} : Monotone (matrixLinearDef_1202 C β e σ ν) := by
  intro m m' h f hf
  refine ⟨hf.1, hf.2.1, fun i => matrix_linear_eq_lem_12138 (hf.2.2 i) ?_⟩
  cases β i with
  | none => simp only [Option.elim]; nlinarith [(Int.natCast_nonneg (e i))]
  | some _ => simp [Option.elim]

section CoreArithmeticNs1034
variable {X : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1} {k : ℕ} {β : Fin k → Option ℂ}
  {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ} {ν : Fin k → ℤ}

theorem matrix_linear_eventually_lem_44 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) : IsNormAbsNeZeroPred2 e r ∈ 𝓝[≠] (0 : ℂ) := by
  have h1 : {s : ℂ | ‖s‖ ^ e < r} ∈ 𝓝 (0 : ℂ) := by
    apply IsOpen.mem_nhds
    · exact isOpen_lt (continuous_norm.pow e) continuous_const
    · simp [zero_pow he.ne', hr]
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with s h1 h2
  exact ⟨h2, h1⟩

theorem matrix_linear_eventually_lem_64 (hE : C.IsConvexMeasurePropPred2 β e σ r) (i : Fin k) : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
    s ≠ 0 ∧ σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = convexMeasureDef_864 (β i) (e i) s := by
  filter_upwards [matrix_linear_eventually_lem_44 (hE.2.2.1 i).1 hE.1] with s hs
  exact ⟨hs.1, (hE.2.2.1 i).2.2.2 s hs⟩

theorem matrix_linear_prop_lem_420 {F G : ℂ → ℂ} {a b : ℤ} (hF : IsNormEventuallyPred F a) (hG : IsNormEventuallyPred G b) :
    IsNormEventuallyPred (F * G) (a + b) := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  refine ⟨c * d, ?_⟩
  filter_upwards [hc, hd, self_mem_nhdsWithin] with s h1 h2 hs
  have hs' : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs
  rw [Pi.mul_apply, norm_mul, zpow_add₀ hs']
  calc ‖F s‖ * ‖G s‖ ≤ (c * ‖s‖ ^ a) * (d * ‖s‖ ^ b) :=
        mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = c * d * (‖s‖ ^ a * ‖s‖ ^ b) := by ring

theorem matrix_linear_eq_lem_9528 (n : ℤ) : IsNormEventuallyPred (fun s : ℂ => s ^ n) n :=
  ⟨1, Filter.Eventually.of_forall fun s => by simp [norm_zpow]⟩

theorem matrix_linear_eq_lem_13220 (hE : C.IsConvexMeasurePropPred2 β e σ r) (i : Fin k) :
    IsNormEventuallyPred ((fun x => C.p x 0) ∘ σ i) (-(β i).elim (e i : ℤ) fun _ => 0) := by
  cases hb : β i with
  | none =>
    refine matrix_linear_prop_lem_1712 (matrix_linear_eq_lem_9528 (-(e i : ℤ))) ?_
    filter_upwards [matrix_linear_eventually_lem_64 hE i] with s hs
    simp [hs.2.2, convexMeasureDef_864, hb, zpow_neg]
  | some b =>
    refine ⟨‖b‖ + 1, ?_⟩
    filter_upwards [matrix_linear_eventually_lem_64 hE i, norm_eventually_lem_8] with s hs h1
    simp only [Option.elim, neg_zero, zpow_zero, mul_one, Function.comp_apply, hs.2.2, convexMeasureDef_864,
      hb]
    calc ‖b + s ^ e i‖ ≤ ‖b‖ + ‖s‖ ^ e i := by rw [← norm_pow]; exact norm_add_le _ _
      _ ≤ ‖b‖ + 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) h1

theorem matrix_linear_mem_lem_1154 {f : X → ℂ} (hf : C.ComplexAnalyticNs154 f) : C.ComplexAnalyticNs154 ((fun x => C.p x 0) * f) := by
  intro O σ' hs
  refine ((differentiable_apply (0 : Fin 1)).differentiableOn.mul (hf O σ' hs)).congr ?_
  intro ξ hξ
  simp [(hs.2.2 ξ hξ).2]

theorem matrix_linear_mem_lem_606 (hE : C.IsConvexMeasurePropPred2 β e σ r) {f : X → ℂ} {m : ℤ} (hf : f ∈ matrixLinearDef_1202 C β e σ ν m) :
    (fun x => C.p x 0) * f ∈ matrixLinearDef_1202 C β e σ ν (m + 1) := by
  refine ⟨matrix_linear_mem_lem_1154 hf.1, fun x hx => by simp [hf.2.1 x hx], fun i => ?_⟩
  have h := matrix_linear_prop_lem_420 (matrix_linear_eq_lem_13220 hE i) (hf.2.2 i)
  cases hb : β i with
  | none =>
    simp only [hb, Option.elim] at h ⊢
    rw [show ν i - (m + 1) * (e i : ℤ) = -(e i : ℤ) + (ν i - m * e i) by ring]
    exact h
  | some b =>
    simp only [hb, Option.elim] at h ⊢
    rw [show ν i - 0 = -0 + (ν i - 0) by ring]
    exact h

theorem matrix_linear_eq_lem_13200 (hE : C.IsConvexMeasurePropPred2 β e σ r) (i : Fin k) (hb : β i = none) :
    IsNormEventuallyPred (fun s => (C.p (σ i s) 0)⁻¹) (e i : ℤ) := by
  refine matrix_linear_prop_lem_1712 (matrix_linear_eq_lem_9528 (e i : ℤ)) ?_
  filter_upwards [matrix_linear_eventually_lem_64 hE i] with s hs
  simp [hs.2.2, convexMeasureDef_864, hb]

theorem matrix_linear_mem_lem_744 (hE : C.IsConvexMeasurePropPred2 β e σ r) {f : X → ℂ} {m m' : ℤ} (hf : f ∈ matrixLinearDef_1202 C β e σ ν m')
    (h : (fun x => C.p x 0) * f ∈ matrixLinearDef_1202 C β e σ ν (m + 1)) : f ∈ matrixLinearDef_1202 C β e σ ν m := by
  refine ⟨hf.1, hf.2.1, fun i => ?_⟩
  cases hb : β i with
  | none =>
    have h1 := matrix_linear_prop_lem_420 (matrix_linear_eq_lem_13200 hE i hb) (h.2.2 i)
    simp only [hb, Option.elim] at h1 ⊢
    rw [show ν i - m * (e i : ℤ) = (e i : ℤ) + (ν i - (m + 1) * e i) by ring]
    refine matrix_linear_prop_lem_1712 h1 ?_
    filter_upwards [matrix_linear_eventually_lem_64 hE i] with s hs
    have h0 : C.p (σ i s) 0 ≠ 0 := by
      rw [hs.2.2, hb]; simp [convexMeasureDef_864, hs.1]
    simp only [Pi.mul_apply, Function.comp_apply]
    field_simp
  | some b =>
    have h1 := hf.2.2 i
    simp only [hb, Option.elim] at h1 ⊢
    exact h1

theorem matrix_linear_ne_lem_106 {e₀ : ℕ} {r₀ : ℝ} (he : 0 < e₀) (hr : 0 < r₀) :
    IsNormAbsNeZeroPred2 e₀ r₀ ∈ 𝓝[≠] (0 : ℂ) := by
  have h1 : {s : ℂ | ‖s‖ ^ e₀ < r₀} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt (continuous_norm.pow e₀) continuous_const).mem_nhds
      (by simp [zero_pow he.ne', hr])
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with s hs hs0
  exact ⟨hs0, hs⟩

theorem mvpoly_poly_exists_of_tendsto_lem (hE : C.IsConvexMeasurePropPred2 β e σ r) {G : X → ℂ}
    (hlim : ∀ i, Tendsto (G ∘ σ i) (𝓝[≠] 0) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ρ : ℝ, 0 < ρ ∧ ∀ x ∈ C.Ω, (R < ‖C.p x 0‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < ρ) → ‖G x‖ ≤ ε := by
  obtain ⟨hr, hroots, h_mem_hyp_1056, hcover⟩ := hE
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ i, ‖G (σ i s)‖ ≤ ε :=
    Filter.eventually_all.2 fun i => ((hlim i).eventually
      (Metric.closedBall_mem_nhds (0 : ℂ) hε)).mono fun s hs => by simpa using hs
  obtain ⟨δ, hδ, h_mem_hyp_26⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 matrix_linear_eq_of_mvpoly_poly_lem_12)
  set δ' := min δ 1 with h_step_hyp_61952
  have val_fld_4130 : 0 < δ' := lt_min hδ one_pos
  have h_le_hyp_926 : δ' ≤ 1 := min_le_right _ _
  set E := ∑ i, e i with h_step_hyp_46612
  set q := δ' ^ E with h_step_hyp_4582
  have hq : 0 < q := pow_pos val_fld_4130 _
  refine ⟨max q⁻¹ r⁻¹, min q r, lt_min hq hr, fun x hx h_diff_on_diff_eventually_hyp => ?_⟩
  have h_eq_hyp_2532 : r⁻¹ < ‖C.p x 0‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < r := by
    rcases h_diff_on_diff_eventually_hyp with h | ⟨b, hb, h⟩
    · exact Or.inl (lt_of_le_of_lt (le_max_right _ _) h)
    · exact Or.inr ⟨b, hb, lt_of_lt_of_le h (min_le_right _ _)⟩
  obtain ⟨⟨i, s⟩, ⟨hs, hsx⟩, -⟩ := hcover x hx h_eq_hyp_2532
  simp only at hs hsx
  obtain ⟨he, hβ, -, hσ⟩ := h_mem_hyp_1056 i
  have hps := (hσ s hs).2
  rw [hsx] at hps
  have h_lt_hyp_1232 : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
  suffices hsq : ‖s‖ ^ e i < q by
    have hlt : ‖s‖ < δ' := by
      by_contra IsSumExistsPred28
      rw [not_lt] at IsSumExistsPred28
      have : q ≤ ‖s‖ ^ e i := by
        calc q = δ' ^ E := rfl
          _ ≤ δ' ^ e i := pow_le_pow_of_le_one val_fld_4130.le h_le_hyp_926
              (Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i))
          _ ≤ ‖s‖ ^ e i := pow_le_pow_left₀ val_fld_4130.le IsSumExistsPred28 _
      exact absurd hsq (not_lt.2 this)
    have := h_mem_hyp_26 (show dist s 0 < δ by simpa using lt_of_lt_of_le hlt (min_le_left _ _)) hs.1
    rw [← hsx]
    exact this i
  cases matrix_linear_eq_lem_7622 : β i with
  | none =>
    rw [matrix_linear_eq_lem_7622] at hps
    simp only [convexMeasureDef_864, Option.elim] at hps
    have hnorm : ‖C.p x 0‖ = (‖s‖ ^ e i)⁻¹ := by rw [hps, norm_inv, norm_pow]
    rcases h_diff_on_diff_eventually_hyp with h | ⟨b, hb, h⟩
    · have : q⁻¹ < (‖s‖ ^ e i)⁻¹ := lt_of_le_of_lt (le_max_left _ _) (hnorm ▸ h)
      exact (inv_lt_inv₀ hq h_lt_hyp_1232).1 this
    · exfalso
      have hb' := (hroots b hb).1
      have h1 : ‖C.p x 0‖ ≤ ‖b‖ + ‖C.p x 0 - b‖ := by
        have := norm_add_le b (C.p x 0 - b)
        simpa using this
      have h2 : r⁻¹ < ‖C.p x 0‖ := by
        rw [hnorm]
        exact (inv_lt_inv₀ hr h_lt_hyp_1232).2 hs.2
      have h3 : ‖C.p x 0 - b‖ < r := lt_of_lt_of_le h (min_le_right _ _)
      linarith
  | some b' =>
    rw [matrix_linear_eq_lem_7622] at hps
    simp only [convexMeasureDef_864, Option.elim] at hps
    have h_eq_hyp_4482 := hβ b' matrix_linear_eq_lem_7622
    have hsr : ‖s‖ ^ e i < r := hs.2
    rcases h_diff_on_diff_eventually_hyp with h | ⟨b, hb, h⟩
    · exfalso
      have h1 : ‖C.p x 0‖ ≤ ‖b'‖ + ‖s‖ ^ e i := by
        rw [hps, ← norm_pow]
        exact norm_add_le _ _
      have h2 := (hroots b' h_eq_hyp_4482).1
      have h3 : r⁻¹ ≤ max q⁻¹ r⁻¹ := le_max_right _ _
      linarith
    · by_cases h_ne_zero_hyp_1932 : b' = b
      · subst h_ne_zero_hyp_1932
        have : C.p x 0 - b' = s ^ e i := by rw [hps]; ring
        rw [this, norm_pow] at h
        exact lt_of_lt_of_le h (min_le_left _ _)
      · exfalso
        have h1 := (hroots b hb).2 b' h_eq_hyp_4482 h_ne_zero_hyp_1932
        have h2 : ‖b' - b‖ ≤ ‖C.p x 0 - b‖ + ‖C.p x 0 - b'‖ := by
          calc ‖b' - b‖ = ‖(C.p x 0 - b) - (C.p x 0 - b')‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        have h3 : ‖C.p x 0 - b'‖ = ‖s‖ ^ e i := by rw [hps]; simp [norm_pow]
        have h4 : ‖C.p x 0 - b‖ < r := lt_of_lt_of_le h (min_le_right _ _)
        linarith

theorem diff_sum_mem_of_mvpoly_poly_lem (L : CoreArithmeticNs134) (hC : C.IsMvpolyPolyAbsNeZeroPred2) {G : X → ℂ} (hG : C.ComplexAnalyticNs154 G) (t : ℂ)
    (ht : MvPolynomial.eval (fun _ => t) C.Δ ≠ 0) :
    DifferentiableAt ℂ (fun t : ℂ => ∑ᶠ x ∈ C.abs_le_lem_6 (fun _ => t), G x) t := by
  obtain ⟨-, -, h_step_hyp_21932, -⟩ := L.deriv_sum_eq_of_analytic_lem 1 X C hC
  have hopen : IsOpen {ξ : Space2 1 | MvPolynomial.eval ξ C.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (fun _ => t) ht
  obtain ⟨τ, hτ, hbij⟩ := h_step_hyp_21932 (Metric.ball (fun _ => t) ε) Metric.isOpen_ball
    (convex_ball _ _) (fun ξ hξ => hball hξ)
  have h_eq_hyp_2418 : Continuous fun t' : ℂ => (fun _ : Fin 1 => t') := continuous_pi fun _ => continuous_id
  have h_step_hyp_47996 : ∀ᶠ t' in 𝓝 t, (fun _ : Fin 1 => t') ∈ Metric.ball (fun _ : Fin 1 => t) ε :=
    h_eq_hyp_2418.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  have heq : (fun t' : ℂ => ∑ j, G (τ j (fun _ => t'))) =ᶠ[𝓝 t]
      fun t' => ∑ᶠ x ∈ C.abs_le_lem_6 (fun _ => t'), G x := by
    filter_upwards [h_step_hyp_47996] with t' ht'
    rw [← finsum_mem_eq_of_bijOn (fun j => τ j (fun _ => t')) (hbij _ ht') (fun j _ => rfl),
      finsum_mem_univ, finsum_eq_sum_of_fintype]
  have h_diff_hyp_28 : DifferentiableAt ℂ (fun t' : ℂ => (fun _ : Fin 1 => t')) t :=
    differentiableAt_pi.2 fun _ => differentiableAt_id
  have hsum : DifferentiableAt ℂ (fun t' : ℂ => ∑ j, G (τ j (fun _ => t'))) t := by
    have h := DifferentiableAt.sum (𝕜 := ℂ) (u := Finset.univ)
      (A := fun (j : Fin C.deg_ne_lem) (t' : ℂ) => G (τ j (fun _ => t'))) (x := t) ?_
    · convert h using 1
      ext t'
      simp [Finset.sum_apply]
    intro j _
    have hd : DifferentiableAt ℂ (G ∘ τ j) (fun _ => t) :=
      (hG _ _ (hτ j)).differentiableAt (Metric.ball_mem_nhds _ hε)
    exact (DifferentiableAt.comp (g := G ∘ τ j) t hd h_diff_hyp_28 :
      DifferentiableAt ℂ ((G ∘ τ j) ∘ fun t' : ℂ => (fun _ : Fin 1 => t')) t)
  exact hsum.congr_of_eventuallyEq heq.symm

theorem sum_eq_zero_of_mvpoly_poly_lem_24 (L : CoreArithmeticNs134) (hC : C.IsMvpolyPolyAbsNeZeroPred2) (hE : C.IsConvexMeasurePropPred2 β e σ r) {G : X → ℂ}
    (hG : C.ComplexAnalyticNs154 G) (hlim : ∀ i, Tendsto (G ∘ σ i) (𝓝[≠] 0) (𝓝 0)) (t : ℂ)
    (ht : MvPolynomial.eval (fun _ => t) C.Δ ≠ 0) :
    ∑ᶠ x ∈ C.abs_le_lem_6 (fun _ => t), G x = 0 := by
  classical
  set SchemesCurvesNs116 : ℂ → ℂ := fun t => ∑ᶠ x ∈ C.abs_le_lem_6 (fun _ => t), G x with h_le_hyp_5486
  set T' : ℂ → ℂ := fun t => if MvPolynomial.eval (fun _ => t) C.Δ = 0 then 0 else SchemesCurvesNs116 t with hT'
  obtain ⟨-, hcard, -⟩ := L.deriv_sum_eq_of_analytic_lem 1 X C hC
  have h_step_hyp_47216 : ∀ ε > 0, ∃ R ρ : ℝ, 0 < ρ ∧ ∀ t, (R < ‖t‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖t - b‖ < ρ) → ‖T' t‖ ≤ C.deg_ne_lem * ε := by
    intro ε hε
    obtain ⟨R, ρ, hρ, h⟩ := mvpoly_poly_exists_of_tendsto_lem hE hlim hε
    refine ⟨R, ρ, hρ, fun t ht => ?_⟩
    simp only [hT']
    split_ifs with h0
    · simp only [norm_zero]; positivity
    · have hfin := hC.2.2.2 (fun _ => t)
      simp only [h_le_hyp_5486]
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
      calc ‖∑ x ∈ hfin.toFinset, G x‖ ≤ ∑ x ∈ hfin.toFinset, ‖G x‖ := norm_sum_le _ _
        _ ≤ ∑ x ∈ hfin.toFinset, ε := Finset.sum_le_sum fun x hx => by
            rw [Set.Finite.mem_toFinset] at hx
            have hxp : C.p x = fun _ => t := hx.2
            apply h x hx.1
            simp only [hxp]
            exact ht
        _ = C.deg_ne_lem * ε := by
            rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin, hcard _ h0]
  have hopen : IsOpen {t : ℂ | MvPolynomial.eval (fun _ => t) C.Δ ≠ 0} :=
    isOpen_ne_fun ((MvPolynomial.continuous_eval _).comp (continuous_pi fun _ => continuous_id))
      continuous_const
  have h_mvpoly_poly_hyp_102 : ∀ t, MvPolynomial.eval (fun _ => t) C.Δ ≠ 0 → DifferentiableAt ℂ T' t := by
    intro t ht
    refine (diff_sum_mem_of_mvpoly_poly_lem L hC hG t ht).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ht] with t' ht'
    simp [hT', ht', h_le_hyp_5486]
  have h_eq_hyp_7502 : ∀ ε > (0 : ℝ), (C.deg_ne_lem : ℝ) * (ε / (C.deg_ne_lem + 1)) < ε := by
    intro ε hε
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have h_mvpoly_poly_hyp_36 : ∀ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ContinuousAt T' b := by
    intro b hb
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨R, ρ, hρ, h⟩ := h_step_hyp_47216 (ε / (C.deg_ne_lem + 1)) (by positivity)
    refine ⟨ρ, hρ, fun t ht => ?_⟩
    have polynomial_rings_eq_lem_496 : T' b = 0 := by simp [hT', hb]
    rw [polynomial_rings_eq_lem_496, dist_zero_right]
    exact lt_of_le_of_lt (h t (Or.inr ⟨b, hb, by rwa [dist_eq_norm] at ht⟩)) (h_eq_hyp_7502 ε hε)
  have hdiff : Differentiable ℂ T' := by
    intro t
    by_cases ht : MvPolynomial.eval (fun _ => t) C.Δ = 0
    · have hr := hE.1
      have hball : Metric.ball t r ∈ 𝓝 t := Metric.ball_mem_nhds _ hr
      have hon : DifferentiableOn ℂ T' (Metric.ball t r \ {t}) := by
        intro t' ht'
        apply DifferentiableAt.differentiableWithinAt
        apply h_mvpoly_poly_hyp_102
        intro h0
        have h1 := (hE.2.1 t ht).2 t' h0 (by simpa using ht'.2)
        have h2 : ‖t' - t‖ < r := by simpa [dist_eq_norm] using ht'.1
        linarith
      exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hball).1
        ⟨hon, h_mvpoly_poly_hyp_36 t ht⟩).differentiableAt hball
    · exact h_mvpoly_poly_hyp_102 t ht
  have h_tendsto_hyp_6 : Tendsto T' (cocompact ℂ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, ρ, hρ, h⟩ := h_step_hyp_47216 (ε / (C.deg_ne_lem + 1)) (by positivity)
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with t ht
    rw [dist_zero_right]
    exact lt_of_le_of_lt (h t (Or.inl ht)) (h_eq_hyp_7502 ε hε)
  have h0 := hdiff.apply_eq_of_tendsto_cocompact t h_tendsto_hyp_6
  simpa [hT', ht, h_le_hyp_5486] using h0

theorem mvpoly_poly_tot_deg_le_lem_188 (P : MvPolynomial (Fin 1) ℂ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℂ, 1 ≤ ‖t‖ →
    ‖MvPolynomial.eval (fun _ => t) P‖ ≤ A * ‖t‖ ^ P.totalDegree := by
  refine ⟨∑ d ∈ P.support, ‖P.coeff d‖,
    Finset.sum_nonneg fun _ _ => norm_nonneg _, fun t ht => ?_⟩
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Finset.prod_pow_eq_pow_sum, norm_pow]
  exact pow_le_pow_right₀ ht (MvPolynomial.le_totalDegree hd)

theorem mvpoly_poly_eq_lem_1686 (P : MvPolynomial (Fin 1) ℂ) :
    Differentiable ℂ fun ξ : Space2 1 => MvPolynomial.eval ξ P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact fun ξ => (hp ξ).add (hq ξ)
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact fun ξ => (hp ξ).mul (differentiable_apply n ξ)

theorem mvpoly_poly_norm_eventually_lem (P : MvPolynomial (Fin 1) ℂ) (b : ℂ)
    (hb : MvPolynomial.eval (fun _ => b) P = 0) :
    ∃ A > 0, ∀ᶠ u in 𝓝 (0 : ℂ), ‖MvPolynomial.eval (fun _ => b + u) P‖ ≤ A * ‖u‖ := by
  have hd : Differentiable ℂ fun u : ℂ => MvPolynomial.eval (fun _ : Fin 1 => b + u) P :=
    (mvpoly_poly_eq_lem_1686 P).comp
      (differentiable_pi.2 fun _ => (differentiable_const b).add differentiable_id)
  obtain ⟨A, hA, hO⟩ := ((hd 0).hasFDerivAt.isBigO_sub).exists_pos
  refine ⟨A, hA, ?_⟩
  filter_upwards [hO.bound] with u hu
  simpa [hb] using hu

theorem tendsto_ne_of_norm_lem {F : ℂ → ℂ} {K : ℝ} {a : ℤ} (ha : 1 ≤ a)
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖F s‖ ≤ K * ‖s‖ ^ a) : Tendsto F (𝓝[≠] 0) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun s : ℂ => |K| * ‖s‖) ?_ ?_
  · filter_upwards [h, norm_eventually_lem_8, self_mem_nhdsWithin] with s hs hs1 hs0
    have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
    calc ‖F s‖ ≤ K * ‖s‖ ^ a := hs
      _ ≤ |K| * ‖s‖ ^ a := mul_le_mul_of_nonneg_right (le_abs_self K) (zpow_nonneg hpos.le _)
      _ ≤ |K| * ‖s‖ ^ (1 : ℤ) := mul_le_mul_of_nonneg_left
          (zpow_le_zpow_right_of_le_one₀ hpos hs1 ha) (abs_nonneg K)
      _ = |K| * ‖s‖ := by rw [zpow_one]
  · have : Tendsto (fun s : ℂ => |K| * ‖s‖) (𝓝 0) (𝓝 (|K| * ‖(0 : ℂ)‖)) :=
      (continuous_const.mul continuous_norm).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds

theorem mvpoly_poly_norm_eventually_lem_6 (hE : C.IsConvexMeasurePropPred2 β e σ r) {f h : X → ℂ} {K : ℝ} {c N : ℕ} {m : ℤ}
    (hf : f ∈ matrixLinearDef_1202 C β e σ ν m) (hh : ∀ x ∈ C.Ω, ‖h x‖ ≤ 1 + K * (1 + ‖C.p x 0‖ ^ 2) ^ c)
    (i : Fin k) (b : ℂ) (matrix_linear_eq_lem_7622 : β i = some b) :
    ∃ K', ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      ‖f (σ i s) * (MvPolynomial.eval (C.p (σ i s)) C.Δ) ^ N * h (σ i s)‖ ≤
        K' * ‖s‖ ^ (ν i + N) := by
  obtain ⟨hr, -, h_mem_hyp_1056, -⟩ := hE
  obtain ⟨he, hβ, -, hσ⟩ := h_mem_hyp_1056 i
  have h_mvpoly_poly_hyp_88 := hβ b matrix_linear_eq_lem_7622
  obtain ⟨c₁, hc₁⟩ := hf.2.2 i
  rw [matrix_linear_eq_lem_7622] at hc₁
  obtain ⟨A, hA, h_step_hyp_28428⟩ := mvpoly_poly_norm_eventually_lem C.Δ b h_mvpoly_poly_hyp_88
  have htend : Tendsto (fun s : ℂ => s ^ e i) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℂ => s ^ e i) (𝓝 0) (𝓝 (0 ^ e i)) := (continuous_pow _).tendsto 0
    rw [zero_pow he.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  set H := 1 + |K| * (1 + (‖b‖ + 1) ^ 2) ^ c with hH
  refine ⟨max c₁ 0 * A ^ N * H, ?_⟩
  filter_upwards [hc₁, htend.eventually h_step_hyp_28428, matrix_linear_ne_lem_106 he hr, norm_eventually_lem_8,
    self_mem_nhdsWithin] with s hs1 det_eq_lem_132 h_le_hyp_13608 h_le_hyp_1842 hs0
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
  obtain ⟨h_step_hyp_61992, hp⟩ := hσ s h_le_hyp_13608
  rw [matrix_linear_eq_lem_7622] at hp
  simp only [convexMeasureDef_864, Option.elim] at hp
  have hpx : C.p (σ i s) = fun _ => b + s ^ e i :=
    funext fun j => by rw [Fin.fin_one_eq_zero j, hp]
  have hfb : ‖f (σ i s)‖ ≤ max c₁ 0 * ‖s‖ ^ ν i := by
    simp only [Option.elim, sub_zero, Function.comp] at hs1
    exact hs1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hpos.le _))
  have h_step_hyp_30862 : ‖MvPolynomial.eval (C.p (σ i s)) C.Δ‖ ≤ A * ‖s‖ := by
    rw [hpx]
    calc _ ≤ A * ‖s ^ e i‖ := det_eq_lem_132
      _ ≤ A * ‖s‖ := by
        rw [norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hpos.le h_le_hyp_1842 he.ne') hA.le
  have h_step_hyp_32836 : ‖h (σ i s)‖ ≤ H := by
    refine (hh _ h_step_hyp_61992).trans ?_
    rw [hp]
    have h1 : ‖b + s ^ e i‖ ≤ ‖b‖ + 1 := by
      calc ‖b + s ^ e i‖ ≤ ‖b‖ + ‖s ^ e i‖ := norm_add_le _ _
        _ ≤ ‖b‖ + 1 := by rw [norm_pow]; gcongr; exact pow_le_one₀ hpos.le h_le_hyp_1842
    have h2 : (1 + ‖b + s ^ e i‖ ^ 2) ^ c ≤ (1 + (‖b‖ + 1) ^ 2) ^ c := by gcongr
    have h3 : K * (1 + ‖b + s ^ e i‖ ^ 2) ^ c ≤ |K| * (1 + (‖b‖ + 1) ^ 2) ^ c :=
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg K))
    linarith
  rw [norm_mul, norm_mul, norm_pow, zpow_add₀ hpos.ne', zpow_natCast]
  calc ‖f (σ i s)‖ * ‖MvPolynomial.eval (C.p (σ i s)) C.Δ‖ ^ N * ‖h (σ i s)‖
      ≤ (max c₁ 0 * ‖s‖ ^ ν i) * (A * ‖s‖) ^ N * H := by gcongr
    _ = max c₁ 0 * A ^ N * H * (‖s‖ ^ ν i * ‖s‖ ^ N) := by ring

theorem matrix_linear_eq_lem_9194 (u : ℝ) (hu : 0 < u) (a : ℤ) (e₀ n : ℕ) :
    u ^ a * ((u ^ e₀)⁻¹) ^ n = u ^ (a - e₀ * n) := by
  rw [inv_pow, ← pow_mul, ← zpow_natCast u (e₀ * n), ← zpow_neg, ← zpow_add₀ hu.ne']
  congr 1

theorem mvpoly_poly_eventually_of_norm_lem (hE : C.IsConvexMeasurePropPred2 β e σ r) {f h : X → ℂ} {K : ℝ} {c N : ℕ} {m : ℤ}
    (hf : f ∈ matrixLinearDef_1202 C β e σ ν m) (hh : ∀ x ∈ C.Ω, ‖h x‖ ≤ 1 + K * (1 + ‖C.p x 0‖ ^ 2) ^ c)
    (i : Fin k) (matrix_linear_eq_lem_7622 : β i = none) :
    ∃ K', ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      ‖f (σ i s) * (MvPolynomial.eval (C.p (σ i s)) C.Δ) ^ N * h (σ i s)‖ ≤
        K' * ‖s‖ ^ (ν i - m * e i - e i * (C.Δ.totalDegree * N + 2 * c)) := by
  obtain ⟨hr, -, h_mem_hyp_1056, -⟩ := hE
  obtain ⟨he, -, -, hσ⟩ := h_mem_hyp_1056 i
  obtain ⟨c₁, hc₁⟩ := hf.2.2 i
  rw [matrix_linear_eq_lem_7622] at hc₁
  obtain ⟨A, hA, h_log_hyp_526⟩ := mvpoly_poly_tot_deg_le_lem_188 C.Δ
  set D := C.Δ.totalDegree with hD
  refine ⟨max c₁ 0 * A ^ N * (1 + |K| * 2 ^ c), ?_⟩
  filter_upwards [hc₁, matrix_linear_ne_lem_106 he hr, norm_eventually_lem_8, self_mem_nhdsWithin]
    with s hs1 h_le_hyp_13608 h_le_hyp_1842 hs0
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
  obtain ⟨h_step_hyp_61992, hp⟩ := hσ s h_le_hyp_13608
  rw [matrix_linear_eq_lem_7622] at hp
  simp only [convexMeasureDef_864, Option.elim] at hp
  have hpx : C.p (σ i s) = fun _ => (s ^ e i)⁻¹ :=
    funext fun j => by rw [Fin.fin_one_eq_zero j, hp]
  set MatrixLinearNs1736 := (‖s‖ ^ e i)⁻¹ with h_eq_hyp_5220
  have h_norm_hyp_152 : ‖(s ^ e i)⁻¹‖ = MatrixLinearNs1736 := by rw [norm_inv, norm_pow]
  have h_le_hyp_12046 : 1 ≤ MatrixLinearNs1736 := one_le_inv₀ (pow_pos hpos _) |>.2 (pow_le_one₀ hpos.le h_le_hyp_1842)
  have hfb : ‖f (σ i s)‖ ≤ max c₁ 0 * ‖s‖ ^ (ν i - m * e i) := by
    simp only [Option.elim, Function.comp] at hs1
    exact hs1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hpos.le _))
  have h_step_hyp_30862 : ‖MvPolynomial.eval (C.p (σ i s)) C.Δ‖ ≤ A * MatrixLinearNs1736 ^ D := by
    rw [hpx, ← h_norm_hyp_152]
    exact h_log_hyp_526 _ (h_norm_hyp_152 ▸ h_le_hyp_12046)
  have h_step_hyp_32836 : ‖h (σ i s)‖ ≤ (1 + |K| * 2 ^ c) * MatrixLinearNs1736 ^ (2 * c) := by
    refine (hh _ h_step_hyp_61992).trans ?_
    rw [hp, h_norm_hyp_152]
    have h1 : (1 + MatrixLinearNs1736 ^ 2) ^ c ≤ 2 ^ c * MatrixLinearNs1736 ^ (2 * c) := by
      rw [pow_mul, ← mul_pow]
      gcongr
      nlinarith
    have h2 : 1 ≤ MatrixLinearNs1736 ^ (2 * c) := one_le_pow₀ h_le_hyp_12046
    have h3 : K * (1 + MatrixLinearNs1736 ^ 2) ^ c ≤ |K| * (2 ^ c * MatrixLinearNs1736 ^ (2 * c)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg K))
    nlinarith
  rw [norm_mul, norm_mul, norm_pow]
  calc ‖f (σ i s)‖ * ‖MvPolynomial.eval (C.p (σ i s)) C.Δ‖ ^ N * ‖h (σ i s)‖
      ≤ (max c₁ 0 * ‖s‖ ^ (ν i - m * e i)) * (A * MatrixLinearNs1736 ^ D) ^ N *
          ((1 + |K| * 2 ^ c) * MatrixLinearNs1736 ^ (2 * c)) := by gcongr
    _ = max c₁ 0 * A ^ N * (1 + |K| * 2 ^ c) *
          (‖s‖ ^ (ν i - m * e i) * MatrixLinearNs1736 ^ (D * N + 2 * c)) := by ring
    _ = _ := by
      rw [h_eq_hyp_5220, matrix_linear_eq_lem_9194 _ hpos]
      push_cast
      ring_nf

theorem matrix_linear_exists_lem_1468 (L : CoreArithmeticNs134) (S : CombinatoricsGraphNs22) (hC : C.IsMvpolyPolyAbsNeZeroPred2) (hE : C.IsConvexMeasurePropPred2 β e σ r) :
    ∃ m, matrixLinearDef_1202 C β e σ ν m = ⊥ := by
  classical
  obtain ⟨c, hc⟩ := S 1 X C hC
  set D := C.Δ.totalDegree with hD
  set h_step_hyp_43374 : ℕ := ∑ i, (ν i).natAbs with h_sum_hyp_278
  set N : ℕ := h_step_hyp_43374 + 1 with hN
  refine ⟨-((2 * c + D * N + h_step_hyp_43374 + 1 : ℕ) : ℤ), ?_⟩
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  funext x₀
  by_cases hx₀ : x₀ ∈ C.Ω
  swap
  · exact hf.2.1 x₀ hx₀
  obtain ⟨h, ⟨h_step_hyp_59684, -, K, hK⟩, h1, h0⟩ := hc x₀ hx₀
  have h_ne_zero_hyp_754 : ∀ x ∈ C.Ω, ‖h x‖ ≤ 1 + K * (1 + ‖C.p x 0‖ ^ 2) ^ c := by
    intro x hx
    have := hK x hx
    have hα : Real.exp (((c : ℝ) • C.α) x) = (1 + ‖C.p x 0‖ ^ 2) ^ c := by
      simp only [Pi.smul_apply, smul_eq_mul, MatrixLinearNs626.α, Hyperbolic.matrixNormSumDef, Fin.sum_univ_one]
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [hα] at this
    nlinarith [sq_nonneg (‖h x‖ - 1), norm_nonneg (h x)]
  set G : X → ℂ := fun x => f x * (MvPolynomial.eval (C.p x) C.Δ) ^ N * h x with hG
  have absDef_164 := L.matrix_linear_prop_of_norm_lem_16 1 X C hC
  have h_step_hyp_43120 : C.ComplexAnalyticNs154 G := by
    have h_eq_hyp_6942 : C.ComplexAnalyticNs154 fun x => MvPolynomial.eval (C.p x) C.Δ := (absDef_164.1 C.Δ).1
    intro O τ hτ
    exact ((hf.1 O τ hτ).mul ((h_eq_hyp_6942 O τ hτ).pow N)).mul (h_step_hyp_59684 O τ hτ)
  have h_tendsto_hyp_64 : ∀ i, Tendsto (G ∘ σ i) (𝓝[≠] 0) (𝓝 0) := by
    intro i
    have hsle : (ν i).natAbs ≤ h_step_hyp_43374 :=
      Finset.single_le_sum (f := fun i => (ν i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have hν : -((ν i).natAbs : ℤ) ≤ ν i := by
      rw [Int.natCast_natAbs]
      exact neg_abs_le _
    have h_le_hyp_1664 : ((ν i).natAbs : ℤ) ≤ h_step_hyp_43374 := by exact_mod_cast hsle
    have he : 1 ≤ (e i : ℤ) := by exact_mod_cast (hE.2.2.1 i).1
    cases matrix_linear_eq_lem_7622 : β i with
    | none =>
      obtain ⟨K', hK'⟩ := mvpoly_poly_eventually_of_norm_lem (N := N) hE hf h_ne_zero_hyp_754 i matrix_linear_eq_lem_7622
      refine tendsto_ne_of_norm_lem ?_ hK'
      have mvpoly_poly_tot_deg_le_lem_206 : ((h_step_hyp_43374 : ℤ) + 1) ≤ ((h_step_hyp_43374 : ℤ) + 1) * e i := by nlinarith
      have : ν i - (-((2 * c + D * N + h_step_hyp_43374 + 1 : ℕ) : ℤ)) * e i - e i * (D * N + 2 * c) =
          ν i + ((h_step_hyp_43374 : ℤ) + 1) * e i := by push_cast; ring
      rw [this]
      linarith
    | some b =>
      obtain ⟨K', hK'⟩ := mvpoly_poly_norm_eventually_lem_6 (N := N) hE hf h_ne_zero_hyp_754 i b matrix_linear_eq_lem_7622
      refine tendsto_ne_of_norm_lem ?_ hK'
      linarith
  have h_eq_hyp_7752 : (fun _ : Fin 1 => C.p x₀ 0) = C.p x₀ :=
    funext fun j => by rw [Fin.fin_one_eq_zero j]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : MvPolynomial.eval (fun _ => C.p x₀ 0) C.Δ ≠ 0 := by
    rw [h_eq_hyp_7752]; exact hC.2.1 x₀ hx₀
  have matrix_linear_mem_lem_1702 := sum_eq_zero_of_mvpoly_poly_lem_24 L hC hE h_step_hyp_43120 h_tendsto_hyp_64 (C.p x₀ 0) witt_subspace_prop_of_mvpoly_poly_lem_138
  rw [h_eq_hyp_7752] at matrix_linear_mem_lem_1702
  have hfin := hC.2.2.2 (C.p x₀)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at matrix_linear_mem_lem_1702
  have hmem : x₀ ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hx₀, rfl⟩
  rw [Finset.sum_eq_single x₀ (fun x hx coeff_ne_zero_of_val_lem => by
    rw [Set.Finite.mem_toFinset] at hx
    simp [hG, h0 x hx coeff_ne_zero_of_val_lem]) (fun h => absurd hmem h)] at matrix_linear_mem_lem_1702
  simp only [hG, h1, mul_one] at matrix_linear_mem_lem_1702
  have coeff_ne_zero_of_val_lem : (MvPolynomial.eval (C.p x₀) C.Δ) ^ N ≠ 0 := pow_ne_zero _ (hC.2.1 x₀ hx₀)
  simpa [coeff_ne_zero_of_val_lem] using matrix_linear_mem_lem_1702

theorem matrix_linear_mem_of_norm_lem_14 {ρ : ℝ} {n : ℕ} (hn : 0 < n) {z : ℂ} (h_step_hyp_21172 : z ≠ 0) (hz : ‖z‖ < min 1 ρ) :
    z ∈ IsNormAbsNeZeroPred2 n ρ :=
  ⟨h_step_hyp_21172, (pow_le_of_le_one (norm_nonneg _) (hz.le.trans (min_le_left _ _)) hn.ne').trans_lt
    (hz.trans_le (min_le_right _ _))⟩

theorem matrix_linear_subset_lem_90 (hE : C.IsConvexMeasurePropPred2 β e σ r) (i : Fin k) :
    sphere (0 : ℂ) (min (1 / 2) (r / 2)) ⊆ IsNormAbsNeZeroPred2 (e i) r := by
  have hr := hE.1
  have he := (hE.2.2.1 i).1
  intro z hz
  have hz' : ‖z‖ = min (1 / 2) (r / 2) := by simpa using hz
  have hpos : 0 < min (1 / 2 : ℝ) (r / 2) := lt_min (by norm_num) (by linarith)
  refine matrix_linear_mem_of_norm_lem_14 he (by rintro rfl; simp at hz'; linarith) ?_
  rw [hz']
  exact lt_min ((min_le_left _ _).trans_lt (by norm_num))
    ((min_le_right _ _).trans_lt (by linarith))

theorem cont_eq_lem_364 (L : CoreArithmeticNs134) (hC : C.IsMvpolyPolyAbsNeZeroPred2) (hE : C.IsConvexMeasurePropPred2 β e σ r) {f : X → ℂ} (hf : C.ComplexAnalyticNs154 f)
    (i : Fin k) (μ : ℤ) (j : ℕ) :
    ContinuousOn (fun z : ℂ => (z - 0)⁻¹ ^ j • (z - 0)⁻¹ • (z ^ (-μ) * f (σ i z)))
      (sphere 0 (min (1 / 2) (r / 2))) := by
  have hsub := matrix_linear_subset_lem_90 hE i
  have coeff_ne_zero_of_val_lem : ∀ z ∈ sphere (0 : ℂ) (min (1 / 2) (r / 2)), z ≠ 0 := fun z hz => (hsub hz).1
  have h1 : ContinuousOn (fun z : ℂ => (z - 0)⁻¹) (sphere 0 (min (1 / 2) (r / 2))) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => by simpa using coeff_ne_zero_of_val_lem z hz)
  have h2 : ContinuousOn (fun z : ℂ => z ^ (-μ)) (sphere 0 (min (1 / 2) (r / 2))) :=
    continuousOn_id.zpow₀ _ (fun z hz => Or.inl (coeff_ne_zero_of_val_lem z hz))
  have h3 : ContinuousOn (f ∘ σ i) (sphere 0 (min (1 / 2) (r / 2))) :=
    ((L.val_fld_3106 X C k β e σ r hC hE).1 f i hf).continuousOn.mono hsub
  exact (h1.pow j).smul (h1.smul (h2.mul h3))

theorem matrix_linear_prop_lem_1868 (L : CoreArithmeticNs134) (hC : C.IsMvpolyPolyAbsNeZeroPred2) (hE : C.IsConvexMeasurePropPred2 β e σ r) {f : X → ℂ} (hf : C.ComplexAnalyticNs154 f)
    (i : Fin k) (μ : ℤ) (hμ : IsNormEventuallyPred (f ∘ σ i) μ)
    (h0 : ∀ j < e i, (∮ z in C(0, min (1 / 2) (r / 2)),
      (z - 0)⁻¹ ^ j • (z - 0)⁻¹ • (z ^ (-μ) * f (σ i z))) = 0) :
    IsNormEventuallyPred (f ∘ σ i) (μ + e i) := by
  have hr := hE.1
  have he := (hE.2.2.1 i).1
  have h_lt_hyp_894 : 0 < min (1 / 2 : ℝ) (r / 2) := lt_min (by norm_num) (by linarith)
  have h_le_hyp_13792 : min (1 / 2 : ℝ) (r / 2) < min 1 r :=
    lt_min ((min_le_left _ _).trans_lt (by norm_num)) ((min_le_right _ _).trans_lt (by linarith))
  have h_step_hyp_14068 : 0 < min 1 r := h_lt_hyp_894.trans h_le_hyp_13792
  have hdiff := (L.val_fld_3106 X C k β e σ r hC hE).1 f i hf
  set g : ℂ → ℂ := fun z => z ^ (-μ) * f (σ i z) with hg
  have hsub : ball (0 : ℂ) (min 1 r) \ {0} ⊆ IsNormAbsNeZeroPred2 (e i) r := fun z hz =>
    matrix_linear_mem_of_norm_lem_14 he hz.2 (mem_ball_zero_iff.1 hz.1)
  have hgd : DifferentiableOn ℂ g (ball 0 (min 1 r) \ {0}) := by
    intro z hz
    exact ((differentiableAt_zpow.2 (Or.inl hz.2)).differentiableWithinAt).mul
      ((hdiff z (hsub hz)).mono hsub)
  obtain ⟨c, hc⟩ := hμ
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖g s‖ ≤ c := by
    filter_upwards [hc, self_mem_nhdsWithin] with s hs hs0
    have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
    calc ‖g s‖ = ‖s‖ ^ (-μ) * ‖f (σ i s)‖ := by simp [hg, norm_zpow]
      _ ≤ ‖s‖ ^ (-μ) * (c * ‖s‖ ^ μ) := mul_le_mul_of_nonneg_left hs (zpow_nonneg hpos.le _)
      _ = c := by
        rw [zpow_neg, mul_comm c, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hpos.ne'), one_mul]
  obtain ⟨δ, hδ, h_le_hyp_232⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 supp_coeff_le_of_mvpoly_poly_lem_80)
  set δ' := min δ (min 1 r)
  have prop_fld_1140 : 0 < δ' := lt_min hδ h_step_hyp_14068
  have schemes_curves_eq_lem_3492 := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds (0 : ℂ) prop_fld_1140)
    (hgd.mono (sdiff_subset_sdiff_left (ball_subset_ball (min_le_right _ _))))
    ⟨c, by
      rintro _ ⟨z, hz, rfl⟩
      exact h_le_hyp_232 (by
        rw [dist_zero_right]
        exact (mem_ball_zero_iff.1 hz.1).trans_le (min_le_left _ _)) hz.2⟩
  set G := Function.update g 0 (limUnder (𝓝[{(0 : ℂ)}ᶜ] 0) g) with hG
  have h_le_hyp_724 : ∀ z, z ≠ 0 → G z = g z := fun z hz => Function.update_of_ne hz _ _
  have h_eq_hyp_7670 : DifferentiableOn ℂ G (closedBall 0 (min (1 / 2) (r / 2))) := by
    intro z hz
    have h_mem_hyp_2100 : z ∈ ball (0 : ℂ) (min 1 r) :=
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt h_le_hyp_13792)
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases h_step_hyp_21172 : z = 0
    · subst h_step_hyp_21172
      exact schemes_curves_eq_lem_3492.differentiableAt (ball_mem_nhds _ prop_fld_1140)
    · have hopen : IsOpen (ball (0 : ℂ) (min 1 r) \ {0}) := isOpen_ball.sdiff isClosed_singleton
      have hat := hgd.differentiableAt (hopen.mem_nhds ⟨h_mem_hyp_2100, h_step_hyp_21172⟩)
      refine hat.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds h_step_hyp_21172] with y hy
      exact h_le_hyp_724 y hy
  have hps := h_eq_hyp_7670.hasFPowerSeriesOnBall (R := ⟨min (1 / 2) (r / 2), h_lt_hyp_894.le⟩) h_lt_hyp_894
  have h_step_hyp_40776 : ∀ n < e i, cauchyPowerSeries G 0 (min (1 / 2) (r / 2)) n = 0 := by
    intro n hn
    have hI : (∮ z in C(0, min (1 / 2) (r / 2)), (z - 0)⁻¹ ^ n • (z - 0)⁻¹ • G z) = 0 := by
      refine (circleIntegral.integral_congr h_lt_hyp_894.le fun z hz => ?_).trans (h0 n hn)
      have h_step_hyp_21172 : z ≠ 0 := by
        rintro rfl
        simp at hz
        linarith
      simp only [h_le_hyp_724 z h_step_hyp_21172, hg]
    simp only [cauchyPowerSeries, hI, smul_zero]
    ext
    simp
  have h_step_hyp_26890 : HasFPowerSeriesAt G (cauchyPowerSeries G 0 (min (1 / 2) (r / 2))) 0 :=
    hps.hasFPowerSeriesAt
  have core_arithmetic_le_lem_6836 : ∀ y, (cauchyPowerSeries G 0 (min (1 / 2) (r / 2))).partialSum (e i) y = 0 := by
    intro y
    simp only [FormalMultilinearSeries.partialSum]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [h_step_hyp_40776 n (Finset.mem_range.1 hn)]
    rfl
  obtain ⟨K, hK⟩ := (h_step_hyp_26890.isBigO_sub_partialSum_pow (e i)).bound
  refine ⟨K, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin] with s hs hs0
  have h_ne_zero_hyp_1960 : s ≠ 0 := hs0
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 h_ne_zero_hyp_1960
  simp only [core_arithmetic_le_lem_6836, sub_zero, zero_add, norm_pow, norm_norm] at hs
  rw [h_le_hyp_724 s h_ne_zero_hyp_1960] at hs
  have matrix_eq_lem_1888 : f (σ i s) = s ^ μ * g s := by
    simp only [hg]
    rw [← mul_assoc, ← zpow_add₀ h_ne_zero_hyp_1960, add_neg_cancel, zpow_zero, one_mul]
  calc ‖(f ∘ σ i) s‖ = ‖s‖ ^ μ * ‖g s‖ := by
        rw [Function.comp_apply, matrix_eq_lem_1888, norm_mul, norm_zpow]
    _ ≤ ‖s‖ ^ μ * (K * ‖s‖ ^ e i) := mul_le_mul_of_nonneg_left hs (zpow_nonneg hpos.le _)
    _ = K * ‖s‖ ^ (μ + e i) := by
        rw [zpow_add₀ hpos.ne', zpow_natCast]
        ring

theorem matrix_linear_eq_zero_lem_218 (L : CoreArithmeticNs134) (hC : C.IsMvpolyPolyAbsNeZeroPred2) (hE : C.IsConvexMeasurePropPred2 β e σ r) (m : ℤ) :
    ∃ MatrixLinearNs2280 : matrixLinearDef_1202 C β e σ ν (m + 1) →ₗ[ℂ] ((Σ i : {i : Fin k // β i = none}, Fin (e i.1)) → ℂ),
      ∀ f, MatrixLinearNs2280 f = 0 → (f : X → ℂ) ∈ matrixLinearDef_1202 C β e σ ν m := by
  have h_lt_hyp_894 : (0 : ℝ) ≤ min (1 / 2) (r / 2) := le_min (by norm_num) (by linarith [hE.1])
  let μ : Fin k → ℤ := fun i => ν i - (m + 1) * e i
  have hint : ∀ f : X → ℂ, C.ComplexAnalyticNs154 f → ∀ i j, CircleIntegrable
      (fun z : ℂ => (z - 0)⁻¹ ^ j • (z - 0)⁻¹ • (z ^ (-μ i) * f (σ i z))) 0 (min (1 / 2) (r / 2)) :=
    fun f hf i j => (cont_eq_lem_364 L hC hE hf i _ j).circleIntegrable h_lt_hyp_894
  refine ⟨{ toFun := fun f q => ∮ z in C(0, min (1 / 2) (r / 2)),
              (z - 0)⁻¹ ^ (q.2 : ℕ) • (z - 0)⁻¹ • (z ^ (-μ q.1.1) * (f : X → ℂ) (σ q.1.1 z))
            map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro f g
    funext q
    simp only [Submodule.coe_add, Pi.add_apply, mul_add, smul_add]
    exact circleIntegral.integral_add (hint _ f.2.1 _ _) (hint _ g.2.1 _ _)
  · intro c f
    funext q
    show _ = c • (∮ z in C(0, min (1 / 2) (r / 2)), (z - 0)⁻¹ ^ (q.2 : ℕ) • (z - 0)⁻¹ •
      (z ^ (-μ q.1.1) * (f : X → ℂ) (σ q.1.1 z)))
    rw [← circleIntegral.integral_smul]
    congr 1
    funext z
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · intro f hf
    have hf' : (f : X → ℂ) ∈ matrixLinearDef_1330 C β e σ ν (m + 1) := f.2
    refine ⟨hf'.1, hf'.2.1, fun i => ?_⟩
    have hfi := hf'.2.2 i
    cases hi : β i with
    | some b => simpa [hi] using hfi
    | none =>
      rw [hi] at hfi
      have := matrix_linear_prop_lem_1868 L hC hE hf'.1 i (μ i) (by simpa using hfi)
        (fun j hj => congrFun hf ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
      simp only [Option.elim]
      convert this using 2
      simp only [μ]
      ring

theorem card_eq_lem_644 (L : CoreArithmeticNs134) (hC : C.IsMvpolyPolyAbsNeZeroPred2) (hE : C.IsConvexMeasurePropPred2 β e σ r) :
    Fintype.card (Σ i : {i : Fin k // β i = none}, Fin (e i.1)) = C.deg_ne_lem := by
  classical
  have h := (L.val_fld_3106 X C k β e σ r hC hE).2.2.2.2.2.1 none (fun c hc => by simp at hc)
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← h]
  exact (Finset.sum_subtype _ (by simp) _).symm

theorem mvpoly_poly_diff_eq_lem_6 (b : ℂ) (Q : MvPolynomial (Fin 1) ℂ) :
    Differentiable ℂ (fun u : ℂ => MvPolynomial.eval (fun _ => b + u) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul ((differentiable_const b).add differentiable_id)

theorem mvpoly_poly_norm_eventually_lem_8 (b : ℂ) (Q : MvPolynomial (Fin 1) ℂ)
    (hb : MvPolynomial.eval (fun _ => b) Q = 0) (e : ℕ) (he : 0 < e) :
    ∃ A > 0, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖MvPolynomial.eval (fun _ => b + s ^ e) Q‖ ≤ A * ‖s‖ := by
  obtain ⟨A, hA, h_eq_hyp_822⟩ := ((mvpoly_poly_diff_eq_lem_6 b Q).differentiableAt (x := 0)).isBigO_sub.exists_pos
  have ht : Tendsto (fun s : ℂ => s ^ e) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℂ => s ^ e) (𝓝 0) (𝓝 (0 ^ e)) := (continuous_pow e).tendsto 0
    rw [zero_pow he.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := (h_eq_hyp_822.comp_tendsto ht).bound
  refine ⟨A, hA, ?_⟩
  filter_upwards [h2, norm_eventually_lem_8] with s hs hs1
  simp only [Function.comp, add_zero, hb, sub_zero] at hs
  calc ‖MvPolynomial.eval (fun _ => b + s ^ e) Q‖ ≤ A * ‖s ^ e‖ := hs
    _ ≤ A * ‖s‖ := by
      gcongr
      rw [norm_pow]
      exact pow_le_of_le_one (norm_nonneg _) hs1 he.ne'

theorem matrix_linear_eq_lem_4952 {F : ℂ → ℂ} (hF : MeromorphicAt F 0) : ∃ n : ℕ, IsNormEventuallyPred F (-(n : ℤ)) := by
  obtain ⟨n, hn⟩ := hF
  obtain ⟨B, hB⟩ : ∃ B, ∀ᶠ s in 𝓝 (0 : ℂ), ‖(s - 0) ^ n • F s‖ ≤ B :=
    ⟨_, (hn.continuousAt.norm.eventually (eventually_lt_nhds (lt_add_one _))).mono
      fun s hs => hs.le⟩
  refine ⟨n, B, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hB, self_mem_nhdsWithin] with s hs hs0
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
  rw [sub_zero, norm_smul, norm_pow] at hs
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos n)]
  linarith [mul_comm (‖s‖ ^ n) ‖F s‖]

theorem matrix_linear_eventually_lem_114 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ IsNormAbsNeZeroPred2 e r := by
  have hc : Tendsto (fun s : ℂ => ‖s‖ ^ e) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ ^ e)) :=
    ((continuous_norm.pow e).tendsto 0)
  rw [norm_zero, zero_pow he.ne'] at hc
  filter_upwards [nhdsWithin_le_nhds (hc.eventually (eventually_lt_nhds hr)), self_mem_nhdsWithin]
    with s hs hs0
  exact ⟨hs0, hs⟩

theorem matrix_linear_exists_lem_510 (L : CoreArithmeticNs134) (S : CombinatoricsGraphNs22) (hC : C.IsMvpolyPolyAbsNeZeroPred2) (hE : C.IsConvexMeasurePropPred2 β e σ r)
    (x₀ : X) (hx₀ : x₀ ∈ C.Ω) : ∃ m g, g ∈ matrixLinearDef_1202 C β e σ ν m ∧ g x₀ = 1 ∧
      ∀ x ∈ C.abs_le_lem_6 (C.p x₀), x ≠ x₀ → g x = 0 := by
  classical
  obtain ⟨c, hc⟩ := S 1 X C hC
  obtain ⟨h, hh, h_step_hyp_42354, h_ne_zero_hyp_1840⟩ := hc x₀ hx₀
  obtain ⟨hQ, h_eq_hyp_6194, -, -, -, -, hα, -⟩ := L.matrix_linear_prop_of_norm_lem_16 1 X C hC
  have h_eq_hyp_1204 : C.ConvexMeasureAlgebraNs ((c : ℝ) • C.α) := Submodule.smul_mem _ _ (Submodule.subset_span hα)
  have h_step_hyp_9368 : C.MatrixLinearNs1264 h := ((L.val_fld_2340 1 X C hC).2 _ h_eq_hyp_1204).2.2.1 h (Or.inr hh)
  set D : X → ℂ := fun x => MvPolynomial.eval (C.p x) C.Δ with hD
  set N : ℕ := ∑ i, (ν i).toNat with hN
  have h_le_hyp_4020 : ∀ i, ν i ≤ N := by
    intro i
    refine (Int.self_le_toNat _).trans ?_
    rw [hN]
    push_cast
    exact Finset.single_le_sum (f := fun i => ((ν i).toNat : ℤ)) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  set F : X → ℂ := fun x => D x ^ N * h x with hF
  have h_step_hyp_21022 : C.MatrixLinearNs1264 F := by
    have h2 := (h_eq_hyp_6194 _ _ (hQ (C.Δ ^ N)) h_step_hyp_9368).2
    convert h2 using 1
    ext x
    simp [F, D, map_pow]
  have hD0 : D x₀ ≠ 0 := hC.2.1 x₀ hx₀
  have h_mem_hyp_1056 := L.val_fld_3106 X C k β e σ r hC hE
  have h_step_hyp_1584 : ∀ i, MeromorphicAt (F ∘ σ i) 0 := (h_mem_hyp_1056.2.1 F h_step_hyp_21022.1).1 h_step_hyp_21022
  choose n hn using fun i => matrix_linear_eq_lem_4952 (h_step_hyp_1584 i)
  refine ⟨∑ i, (((ν i).toNat + n i : ℕ) : ℤ), (D x₀ ^ N)⁻¹ • F,
    ⟨matrix_linear_prop_lem_1250 _ h_step_hyp_21022.1, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    simp [F, hh.2.1 x hx]
  · intro i
    show IsNormEventuallyPred ((D x₀ ^ N)⁻¹ • (F ∘ σ i)) _
    refine matrix_linear_eq_lem_4236 _ ?_
    obtain ⟨he, hβ, -, hσ⟩ := hE.2.2.1 i
    cases hb : β i with
    | none =>
      simp only [Option.elim]
      refine matrix_linear_eq_lem_12138 (hn i) ?_
      set M : ℤ := ∑ j, (((ν j).toNat + n j : ℕ) : ℤ) with h_step_hyp_22732
      have hm : (((ν i).toNat + n i : ℕ) : ℤ) ≤ M :=
        Finset.single_le_sum (f := fun j => (((ν j).toNat + n j : ℕ) : ℤ))
          (fun _ _ => by positivity) (Finset.mem_univ i)
      have hm0 : (0 : ℤ) ≤ M := Finset.sum_nonneg fun _ _ => by positivity
      have he1 : (1 : ℤ) ≤ e i := by exact_mod_cast he
      have hν := Int.self_le_toNat (ν i)
      have hcast : (((ν i).toNat + n i : ℕ) : ℤ) = ((ν i).toNat : ℤ) + (n i : ℤ) := by
        push_cast; ring
      have mvpoly_poly_tot_deg_le_lem_206 := mul_le_mul_of_nonneg_left he1 hm0
      linarith
    | some b =>
      simp only [Option.elim, sub_zero]
      refine matrix_linear_eq_lem_12138 ?_ (h_le_hyp_4020 i)
      have h_mvpoly_poly_hyp_88 : MvPolynomial.eval (fun _ => b) C.Δ = 0 := hβ b hb
      obtain ⟨A, hA, h_log_hyp_526⟩ := mvpoly_poly_norm_eventually_lem_8 b C.Δ h_mvpoly_poly_hyp_88 (e i) he
      obtain ⟨K, hK⟩ := hh.2.2
      set B : ℝ := max K 0 * Real.exp (c * Real.log (1 + (‖b‖ + 1) ^ 2)) with hB
      refine ⟨A ^ N * (1 + B), ?_⟩
      filter_upwards [h_log_hyp_526, matrix_linear_eventually_lem_114 he hE.1, norm_eventually_lem_8] with s hs1 det_eq_lem_132 h_le_hyp_13608
      obtain ⟨h_step_hyp_61992, hp⟩ := hσ s det_eq_lem_132
      rw [hb] at hp
      have hp' : C.p (σ i s) = fun _ => b + s ^ e i := by
        funext j
        rw [Subsingleton.elim j 0, hp]
        rfl
      have hDs : D (σ i s) = MvPolynomial.eval (fun _ => b + s ^ e i) C.Δ := by
        simp only [D, hp']
      have hnorm : ‖C.p (σ i s) 0‖ ≤ ‖b‖ + 1 := by
        rw [hp']
        calc ‖b + s ^ e i‖ ≤ ‖b‖ + ‖s ^ e i‖ := norm_add_le _ _
          _ ≤ ‖b‖ + 1 := by
            gcongr
            rw [norm_pow]
            exact pow_le_one₀ (norm_nonneg _) h_le_hyp_13608
      have h_step_hyp_12204 : C.α (σ i s) ≤ Real.log (1 + (‖b‖ + 1) ^ 2) := by
        simp only [MatrixLinearNs626.α, Hyperbolic.matrixNormSumDef, Fin.sum_univ_one]
        apply Real.log_le_log (by positivity)
        gcongr
      have h_log_height_hyp : ‖h (σ i s)‖ ^ 2 ≤ B := by
        refine (hK _ h_step_hyp_61992).trans ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        calc K * Real.exp (c * C.α (σ i s)) ≤ max K 0 * Real.exp (c * C.α (σ i s)) := by
              gcongr; exact le_max_left _ _
          _ ≤ B := by
              rw [hB]
              gcongr
      have h_step_hyp_26740 : ‖h (σ i s)‖ ≤ 1 + B := by
        nlinarith [norm_nonneg (h (σ i s)), sq_nonneg (‖h (σ i s)‖ - 1)]
      simp only [Function.comp, F, norm_mul, norm_pow, zpow_natCast]
      rw [hDs]
      calc ‖MvPolynomial.eval (fun _ => b + s ^ e i) C.Δ‖ ^ N * ‖h (σ i s)‖
          ≤ (A * ‖s‖) ^ N * (1 + B) := by
            gcongr
          _ = A ^ N * (1 + B) * ‖s‖ ^ N := by ring
  · simp [F, h_step_hyp_42354, hD0]
  · intro x hx coeff_ne_zero_of_val_lem
    simp [F, h_ne_zero_hyp_1840 x hx coeff_ne_zero_of_val_lem]

theorem matrix_linear_ne_lem_58 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    IsNormAbsNeZeroPred2 e r ∈ 𝓝[≠] (0 : ℂ) := by
  have hc : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r := by
    have h0 : ‖(0 : ℂ)‖ ^ e < r := by simpa [zero_pow he.ne'] using hr
    exact (continuous_norm.pow e).continuousAt.eventually_lt continuousAt_const h0
  filter_upwards [nhdsWithin_le_nhds hc, self_mem_nhdsWithin] with s h1 h2
  exact ⟨h2, h1⟩

theorem matrix_linear_prop_of_norm_lem_4 {F G : ℂ → ℂ} {a b : ℤ} (K : ℝ) (hF : IsNormEventuallyPred F a)
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖G s‖ ≤ K * ‖F s‖ * ‖s‖ ^ (b - a)) : IsNormEventuallyPred G b := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨max K 0 * c, ?_⟩
  filter_upwards [hc, h, self_mem_nhdsWithin] with s h1 h2 h3
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 h3
  have hz : 0 ≤ ‖s‖ ^ (b - a) := zpow_nonneg hpos.le _
  calc ‖G s‖ ≤ K * ‖F s‖ * ‖s‖ ^ (b - a) := h2
    _ ≤ max K 0 * ‖F s‖ * ‖s‖ ^ (b - a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (norm_nonneg _)) hz
    _ ≤ max K 0 * (c * ‖s‖ ^ a) * ‖s‖ ^ (b - a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (le_max_right _ _)) hz
    _ = max K 0 * c * (‖s‖ ^ a * ‖s‖ ^ (b - a)) := by ring
    _ = max K 0 * c * ‖s‖ ^ b := by rw [← zpow_add₀ hpos.ne']; congr 2; ring

theorem matrix_linear_exists_of_mvpoly_poly_lem_16 (hC : C.IsMvpolyPolyAbsNeZeroPred2) (hE : C.IsConvexMeasurePropPred2 β e σ r) {z : ℂ}
    (hz : MvPolynomial.eval (fun _ => z) C.Δ = 0) {f : X → ℂ} {m : ℤ} (hf : f ∈ matrixLinearDef_1202 C β e σ ν m)
    (h : ∀ i, β i = some z → IsNormEventuallyPred (f ∘ σ i) (ν i + e i)) :
    ∃ g ∈ matrixLinearDef_1202 C β e σ ν m, ∀ x, f x = (C.p x 0 - z) * g x := by
  have coeff_ne_zero_of_val_lem : ∀ x ∈ C.Ω, C.p x 0 - z ≠ 0 := by
    intro x hx h0
    apply hC.2.1 x hx
    have : C.p x = fun _ => z := by
      funext j; rw [Subsingleton.elim j 0]; exact sub_eq_zero.1 h0
    rw [this]; exact hz
  refine ⟨fun x => f x / (C.p x 0 - z), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro O τ hτ
    have h0 : Differentiable ℂ (fun ξ : Space2 1 => ξ 0) := by
      have := differentiable_pi.1 (differentiable_id (𝕜 := ℂ) (E := Space2 1)) 0
      simpa using this
    have matrixLinearDef_1242 : DifferentiableOn ℂ (fun ξ : Space2 1 => ξ 0 - z) O :=
      (h0.sub_const z).differentiableOn
    have hd : DifferentiableOn ℂ (fun ξ : Space2 1 => f (τ ξ) * (ξ 0 - z)⁻¹) O := by
      refine (hf.1 O τ hτ).mul (matrixLinearDef_1242.inv ?_)
      intro ξ hξ
      obtain ⟨h1, h2⟩ := hτ.2.2 ξ hξ
      have := coeff_ne_zero_of_val_lem _ h1
      rwa [h2] at this
    refine hd.congr fun ξ hξ => ?_
    obtain ⟨-, h2⟩ := hτ.2.2 ξ hξ
    simp only [Function.comp, h2, div_eq_mul_inv]
  · intro x hx; simp [hf.2.1 x hx]
  · intro i
    obtain ⟨he, -, -, hσ⟩ := hE.2.2.1 i
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = convexMeasureDef_864 (β i) (e i) s :=
      Filter.mem_of_superset (matrix_linear_ne_lem_58 he hE.1) fun s hs => hσ s hs
    have hfi := hf.2.2 i
    cases hb : β i with
    | none =>
      rw [hb] at hfi matrix_linear_eq_of_mvpoly_poly_lem_12
      simp only [Option.elim] at hfi ⊢
      have hδ : (0 : ℝ) < 1 / (‖z‖ + 1) := by positivity
      refine matrix_linear_prop_of_norm_lem_4 1 hfi ?_
      filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, norm_eventually_lem_8, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with s h1 h2 h3 h4
      simp only [sub_self, zpow_zero, mul_one, one_mul, Function.comp, h1.2, convexMeasureDef_864,
        Option.elim]
      have hs0 : 0 < ‖s‖ := norm_pos_iff.2 h3
      have h_eq_hyp_1048 : ‖s‖ < 1 / (‖z‖ + 1) := by simpa using h4
      have hle : ‖s‖ ^ e i ≤ 1 / (‖z‖ + 1) :=
        (pow_le_of_le_one hs0.le h2 he.ne').trans h_eq_hyp_1048.le
      have hinv := one_div_le_one_div_of_le (pow_pos hs0 (e i)) hle
      simp only [one_div, inv_inv] at hinv
      have hden : 1 ≤ ‖(s ^ e i)⁻¹ - z‖ := by
        have := norm_sub_norm_le (s ^ e i)⁻¹ z
        rw [norm_inv, norm_pow] at this
        linarith
      rw [norm_div]
      exact div_le_self (norm_nonneg _) hden
    | some b =>
      rw [hb] at hfi matrix_linear_eq_of_mvpoly_poly_lem_12
      simp only [Option.elim, sub_zero] at hfi ⊢
      by_cases hbz : b = z
      · subst hbz
        refine matrix_linear_prop_of_norm_lem_4 1 (h i hb) ?_
        filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, self_mem_nhdsWithin] with s h1 h3
        have hs0 : 0 < ‖s‖ := norm_pos_iff.2 h3
        have hq : ν i - (ν i + (e i : ℤ)) = -(e i : ℤ) := by ring
        simp only [Function.comp, h1.2, convexMeasureDef_864, Option.elim, add_sub_cancel_left, hq,
          zpow_neg, zpow_natCast, norm_div, norm_pow, one_mul]
        rw [div_eq_mul_inv]
      · have h_lt_hyp_2252 : 0 < ‖b - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hbz)
        have hδ : (0 : ℝ) < ‖b - z‖ / 2 := by positivity
        refine matrix_linear_prop_of_norm_lem_4 (2 / ‖b - z‖) hfi ?_
        filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, norm_eventually_lem_8, self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with s h1 h2 h3 h4
        simp only [sub_self, zpow_zero, mul_one, Function.comp, h1.2, convexMeasureDef_864, Option.elim]
        have hs0 : 0 < ‖s‖ := norm_pos_iff.2 h3
        have h_eq_hyp_1048 : ‖s‖ < ‖b - z‖ / 2 := by simpa using h4
        have hle : ‖s ^ e i‖ ≤ ‖s‖ := by
          rw [norm_pow]; exact pow_le_of_le_one hs0.le h2 he.ne'
        have hden : ‖b - z‖ / 2 ≤ ‖b + s ^ e i - z‖ := by
          have := norm_sub_norm_le (b - z) (-(s ^ e i))
          rw [norm_neg, sub_neg_eq_add] at this
          have heq : b - z + s ^ e i = b + s ^ e i - z := by ring
          rw [heq] at this
          linarith
        rw [norm_div, div_le_iff₀ (hδ.trans_le hden)]
        calc ‖f (σ i s)‖ = 2 / ‖b - z‖ * ‖f (σ i s)‖ * (‖b - z‖ / 2) := by
              field_simp
          _ ≤ 2 / ‖b - z‖ * ‖f (σ i s)‖ * ‖b + s ^ e i - z‖ := by gcongr
  · intro x
    by_cases hx : x ∈ C.Ω
    · simp only
      rw [mul_div_cancel₀ _ (coeff_ne_zero_of_val_lem x hx)]
    · simp [hf.2.1 x hx]

theorem matrix_linear_mem_lem_826 (hE : C.IsConvexMeasurePropPred2 β e σ r) {f : X → ℂ} {W : ℤ} (hf : f ∈ matrixLinearDef_1202 C β e σ ν W)
    (h : ∀ i, β i = none → IsNormEventuallyPred (fun s => s ^ (W * e i) * f (σ i s)) (ν i + e i)) :
    f ∈ matrixLinearDef_1202 C β e σ ν (W - 1) := by
  refine ⟨hf.1, hf.2.1, fun i => ?_⟩
  cases hb : β i with
  | none =>
    have h1 := matrix_linear_prop_lem_420 (matrix_linear_eq_lem_9528 (-(W * e i))) (h i hb)
    simp only [Option.elim]
    rw [show ν i - (W - 1) * (e i : ℤ) = -(W * e i) + (ν i + e i) by ring]
    refine matrix_linear_prop_lem_1712 h1 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Pi.mul_apply, Function.comp_apply, zpow_neg]
    rw [← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hs), one_mul]
  | some b =>
    have h1 := hf.2.2 i
    simp only [hb, Option.elim] at h1 ⊢
    exact h1

theorem sum_eventually_lem_18 (hE : C.IsConvexMeasurePropPred2 β e σ r) {IsCoreArithmeticLePred110 : ℕ} (c : Fin IsCoreArithmeticLePred110 → ℂ) (b : Fin IsCoreArithmeticLePred110 → X → ℂ)
    (w : Fin IsCoreArithmeticLePred110 → ℤ) (W : ℤ) (hW : ∀ a, c a ≠ 0 → w a ≤ W) (i : Fin k) (hi : β i = none) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), (∑ a, c a • fun s => s ^ (w a * e i) * b a (σ i s)) s =
      s ^ (W * e i) * (∑ a, c a • ((fun x => C.p x 0) ^ (W - w a).toNat * b a)) (σ i s) := by
  filter_upwards [matrix_linear_eventually_lem_64 hE i] with s hs
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.pow_apply, hs.2.2,
    hi, convexMeasureDef_864, Option.elim, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hca : c a = 0
  · simp [hca]
  have hj : (((W - w a).toNat : ℕ) : ℤ) = W - w a := Int.toNat_of_nonneg (sub_nonneg.2 (hW a hca))
  have key : s ^ (W * (e i : ℤ)) * ((s ^ e i)⁻¹) ^ (W - w a).toNat = s ^ (w a * (e i : ℤ)) := by
    rw [inv_pow, ← pow_mul, ← zpow_natCast s (e i * (W - w a).toNat), ← zpow_neg,
      ← zpow_add₀ hs.1]
    congr 1
    push_cast
    rw [hj]
    ring
  rw [← key]
  ring

theorem mvpoly_poly_submodule_ne_zero_lem_2 (hC : C.IsMvpolyPolyAbsNeZeroPred2) : ∃ ξ : Space2 1, MvPolynomial.eval ξ C.Δ ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hC.1 (MvPolynomial.funext fun x => by simp [h x])

def submoduleDef_90 (C : MatrixLinearNs626 X 1) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X)
    (ν : Fin k → ℤ) : Submodule ℂ (X → ℂ) := ⨆ m : ℤ, matrixLinearDef_1202 C β e σ ν m

theorem submodule_iff_lem_22 {f : X → ℂ} : f ∈ submoduleDef_90 C β e σ ν ↔ ∃ m, f ∈ matrixLinearDef_1202 C β e σ ν m :=
  Submodule.mem_iSup_of_directed _ mono_prop_lem_20.directed_le

theorem matrix_linear_le_lem_1170 (m : ℤ) : matrixLinearDef_1202 C β e σ ν m ≤ submoduleDef_90 C β e σ ν := le_iSup (matrixLinearDef_1202 C β e σ ν) m

def Top (hE : C.IsConvexMeasurePropPred2 β e σ r) : Module.End ℂ (submoduleDef_90 C β e σ ν) where
  toFun f := ⟨(fun x => C.p x 0) * (f : X → ℂ), by
    obtain ⟨m, hm⟩ := submodule_iff_lem_22.1 f.2
    exact submodule_iff_lem_22.2 ⟨m + 1, matrix_linear_mem_lem_606 hE hm⟩⟩
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp; ring

theorem matrix_linear_eq_lem_10938 (hE : C.IsConvexMeasurePropPred2 β e σ r) (n : ℕ) (f : submoduleDef_90 C β e σ ν) :
    (((Top hE ^ n) f : submoduleDef_90 C β e σ ν) : X → ℂ) = (fun x => C.p x 0 ^ n) * (f : X → ℂ) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    ext x
    have h1 := congrFun ih x
    simp only [Pi.mul_apply] at h1
    change C.p x 0 * _ = _
    rw [h1]; simp only [Pi.mul_apply]; ring

theorem poly_eq_lem_34 (hE : C.IsConvexMeasurePropPred2 β e σ r) (P : Polynomial ℂ) (f : submoduleDef_90 C β e σ ν) :
    ((Polynomial.aeval (Top hE) P f : submoduleDef_90 C β e σ ν) : X → ℂ) =
      (fun x => P.eval (C.p x 0)) * (f : X → ℂ) := by
  ext x
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Submodule.coe_sum,
    Finset.sum_apply, Pi.mul_apply, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, matrix_linear_eq_lem_10938, Pi.mul_apply, smul_eq_mul]
  ring

end CoreArithmeticNs1034

section WittSubspaceNs1056
variable {M : Type} [AddCommGroup M] [Module ℂ M] (T : Module.End ℂ M) {IsCoreArithmeticLePred110 : ℕ} (b : Fin IsCoreArithmeticLePred110 → M)
  (w : Fin IsCoreArithmeticLePred110 → ℤ)

theorem matrix_linear_eq_zero_of_poly_lin_indep_lem (hli : LinearIndependent ℂ (fun z : Fin IsCoreArithmeticLePred110 × ℕ => (T ^ z.2) (b z.1)))
    (Q : Fin IsCoreArithmeticLePred110 → Polynomial ℂ) (h : ∑ a, Polynomial.aeval T (Q a) (b a) = 0) : ∀ a, Q a = 0 := by
  classical
  set N := Finset.univ.sup (fun a => (Q a).natDegree) + 1 with hN
  have IsPolyCoeffNatDegLePred6 : ∀ a, (Q a).natDegree < N := fun a =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun a => (Q a).natDegree) (Finset.mem_univ a))
  have matrix_linear_eq_lem_5150 : ∀ a, Polynomial.aeval T (Q a) (b a) =
      ∑ j ∈ Finset.range N, (Q a).coeff j • (T ^ j) (b a) := by
    intro a
    rw [Polynomial.aeval_eq_sum_range' (IsPolyCoeffNatDegLePred6 a), LinearMap.sum_apply]
    rfl
  have h' : ∑ z ∈ Finset.univ ×ˢ Finset.range N,
      (Q z.1).coeff z.2 • (T ^ z.2) (b z.1) = 0 := by
    rw [Finset.sum_product, ← h]
    exact Finset.sum_congr rfl fun a _ => (matrix_linear_eq_lem_5150 a).symm
  have hz := linearIndependent_iff'.1 hli _ (fun z => (Q z.1).coeff z.2) h'
  intro a
  ext j
  rw [Polynomial.coeff_zero]
  by_cases hj : j < N
  · exact hz (a, j) (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (IsPolyCoeffNatDegLePred6 a) (not_lt.1 hj))

theorem poly_coeff_eq_zero_of_submodule_abs_lem (F : ℤ → Submodule ℂ M)
    (h_mem_hyp_2074 : ∀ m, F m = Submodule.span ℂ
      {f | ∃ (i : Fin IsCoreArithmeticLePred110) (j : ℕ), w i + j ≤ m ∧ f = (T ^ j) (b i)})
    (m : ℤ) (g : M) (hg : g ∈ F m) : ∃ P : Fin IsCoreArithmeticLePred110 → Polynomial ℂ,
      g = ∑ a, Polynomial.aeval T (P a) (b a) ∧ ∀ a (j : ℕ), m < w a + j → (P a).coeff j = 0 := by
  classical
  rw [h_mem_hyp_2074 m] at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, hij, rfl⟩ := hx
    refine ⟨Pi.single i (Polynomial.X ^ j), ?_, ?_⟩
    · rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp
    · intro a j' hj'
      by_cases ha : a = i
      · subst ha
        simp only [Pi.single_eq_same, Polynomial.coeff_X_pow]
        rw [ite_eq_right_iff]
        rintro rfl
        omega
      · simp [ha]
  | zero => exact ⟨0, by simp, fun _ _ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, hP'⟩ := hx
    obtain ⟨P', hQ, hQ'⟩ := hy
    refine ⟨P + P', ?_, fun a j hj => ?_⟩
    · rw [hP, hQ, ← Finset.sum_add_distrib]
      simp [map_add, LinearMap.add_apply]
    · simp [hP' a j hj, hQ' a j hj]
  | smul c x _ hx =>
    obtain ⟨P, hP, hP'⟩ := hx
    refine ⟨c • P, ?_, fun a j hj => ?_⟩
    · rw [hP, Finset.smul_sum]
      simp [map_smul, LinearMap.smul_apply]
    · simp [hP' a j hj]

theorem finrank_submodule_exists_of_lin_indep_lem (hli : LinearIndependent ℂ (fun z : Fin IsCoreArithmeticLePred110 × ℕ => (T ^ z.2) (b z.1)))
    (m : ℤ) (hm : ∀ a, w a ≤ m + 1) :
    (Module.finrank ℂ (Submodule.span ℂ
      {f | ∃ (i : Fin IsCoreArithmeticLePred110) (j : ℕ), w i + j ≤ m ∧ f = (T ^ j) (b i)}) : ℤ) = ∑ a, (m - w a + 1) := by
  classical
  set B := ∑ a, (m - w a + 1).toNat
  set s : Finset (Fin IsCoreArithmeticLePred110 × ℕ) :=
    (Finset.univ ×ˢ Finset.range B).filter (fun z => w z.1 + z.2 ≤ m) with hs
  have hB : ∀ i, (m - w i + 1).toNat ≤ B := fun i =>
    Finset.single_le_sum (f := fun a => (m - w a + 1).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have h_closed_hyp_32 : {f | ∃ (i : Fin IsCoreArithmeticLePred110) (j : ℕ), w i + j ≤ m ∧ f = (T ^ j) (b i)} =
      Set.range (fun z : s => (T ^ z.1.2) (b z.1.1)) := by
    ext f
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      have h1 := hB i
      refine ⟨⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_range.2 (by omega)⟩, hij⟩⟩, rfl⟩
    · rintro ⟨⟨⟨i, j⟩, hz⟩, rfl⟩
      exact ⟨i, j, (Finset.mem_filter.1 hz).2, rfl⟩
  have h_lin_indep_hyp_58 : LinearIndependent ℂ (fun z : s => (T ^ z.1.2) (b z.1.1)) :=
    hli.comp (fun z : s => z.1) Subtype.val_injective
  have matrix_eq_lem_2288 : ∀ a, (Finset.range B).filter (fun j : ℕ => w a + j ≤ m) =
      Finset.range (m - w a + 1).toNat := by
    intro a
    have h1 := hB a
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hcard : s.card = ∑ a, (m - w a + 1).toNat := by
    rw [hs, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_boole, matrix_eq_lem_2288 a, Finset.card_range]
    simp
  rw [h_closed_hyp_32, finrank_span_eq_card h_lin_indep_hyp_58, Fintype.card_coe, hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := hm a
  omega

omit T b w in
theorem finrank_card_le_of_submodule_mono_lem (F : ℤ → Submodule ℂ M) (hF : Monotone F) (m₀ : ℤ) (h0 : F m₀ = ⊥)
    (ι : Type) [Fintype ι] (hL : ∀ m, ∃ L : F (m + 1) →ₗ[ℂ] (ι → ℂ), ∀ f, L f = 0 → (f : M) ∈ F m) :
    ∀ m, (F m).FG ∧ Module.finrank ℂ (F (m + 1)) ≤ Module.finrank ℂ (F m) + Fintype.card ι := by
  have core_arithmetic_exists_lem_630 : ∀ m, Module.Finite ℂ (F m) → Module.Finite ℂ (F (m + 1)) ∧
      Module.finrank ℂ (F (m + 1)) ≤ Module.finrank ℂ (F m) + Fintype.card ι := by
    intro m hm
    obtain ⟨L, hL⟩ := hL m
    let j : LinearMap.ker L →ₗ[ℂ] F m :=
      { toFun := fun f => ⟨f.1.1, hL f.1 f.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hj : Function.Injective j := by
      intro f g hfg
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun x : F m => (x : M)) hfg
    have : Module.Finite ℂ (LinearMap.ker L) := Module.Finite.of_injective j hj
    have hfg : (⊤ : Submodule ℂ (F (m + 1))).FG := by
      refine Submodule.fg_of_fg_map_of_fg_inf_ker L ?_ ?_
      · exact IsNoetherian.noetherian _
      · rw [top_inf_eq]
        exact Module.Finite.iff_fg.1 inferInstance
    have : Module.Finite ℂ (F (m + 1)) := ⟨hfg⟩
    refine ⟨inferInstance, ?_⟩
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : Module.finrank ℂ (LinearMap.ker L) ≤ Module.finrank ℂ (F m) :=
      LinearMap.finrank_le_finrank_of_injective hj
    have h3 : Module.finrank ℂ (LinearMap.range L) ≤ Fintype.card ι := by
      calc Module.finrank ℂ (LinearMap.range L) ≤ Module.finrank ℂ (ι → ℂ) :=
            Submodule.finrank_le _
        _ = Fintype.card ι := Module.finrank_fintype_fun_eq_card ℂ
    omega
  have hfin : ∀ m, Module.Finite ℂ (F m) := by
    intro m
    rcases le_or_gt m m₀ with h | h
    · have : F m = ⊥ := le_bot_iff.1 (h0 ▸ hF h)
      rw [this]; infer_instance
    · refine Int.le_induction (motive := fun m _ => Module.Finite ℂ (F m)) ?_ ?_ m h.le
      · rw [h0]; infer_instance
      · intro n _ hn
        exact (core_arithmetic_exists_lem_630 n hn).1
  exact fun m => ⟨Module.Finite.iff_fg.1 (hfin m), (core_arithmetic_exists_lem_630 m (hfin m)).2⟩

end WittSubspaceNs1056

section ArtinGaloisNs760
variable {X : Type} [TopologicalSpace X] {C : MatrixLinearNs626 X 1} {k : ℕ} {β : Fin k → Option ℂ}
  {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ} {ν : Fin k → ℤ}

theorem matrix_linear_mem_lem_2416 (hE : C.IsConvexMeasurePropPred2 β e σ r) {f : X → ℂ} {m : ℤ} (hf : f ∈ matrixLinearDef_1202 C β e σ ν m) (j : ℕ) :
    (fun x => C.p x 0) ^ j * f ∈ matrixLinearDef_1202 C β e σ ν (m + j) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    have := matrix_linear_mem_lem_606 hE ih
    rw [show m + ((j + 1 : ℕ) : ℤ) = m + j + 1 by push_cast; ring, pow_succ', mul_assoc]
    exact this

theorem matrix_linear_eq_zero_of_poly_lin_indep_lem_2 (hE : C.IsConvexMeasurePropPred2 β e σ r) {IsCoreArithmeticLePred110 : ℕ} (b : Fin IsCoreArithmeticLePred110 → submoduleDef_90 C β e σ ν)
    (hli : LinearIndependent ℂ (fun z : Fin IsCoreArithmeticLePred110 × ℕ => (Top hE ^ z.2) (b z.1)))
    (Q : Fin IsCoreArithmeticLePred110 → Polynomial ℂ)
    (h : ∑ a, (fun x => (Q a).eval (C.p x 0)) * ((b a : submoduleDef_90 C β e σ ν) : X → ℂ) = 0) :
    ∀ a, Q a = 0 :=
  matrix_linear_eq_zero_of_poly_lin_indep_lem (Top hE) b hli Q (by
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_zero]
    simpa only [poly_eq_lem_34] using h)

theorem poly_coeff_eq_zero_of_submodule_abs_lem_2 (hE : C.IsConvexMeasurePropPred2 β e σ r) {IsCoreArithmeticLePred110 : ℕ} (b : Fin IsCoreArithmeticLePred110 → submoduleDef_90 C β e σ ν) (w : Fin IsCoreArithmeticLePred110 → ℤ)
    (h_mem_hyp_2074 : ∀ m, (matrixLinearDef_1202 C β e σ ν m).comap (submoduleDef_90 C β e σ ν).subtype = Submodule.span ℂ
      {f | ∃ (i : Fin IsCoreArithmeticLePred110) (j : ℕ), w i + j ≤ m ∧ f = (Top hE ^ j) (b i)})
    (m : ℤ) (g : X → ℂ) (hg : g ∈ matrixLinearDef_1202 C β e σ ν m) : ∃ P : Fin IsCoreArithmeticLePred110 → Polynomial ℂ,
      g = ∑ a, (fun x => (P a).eval (C.p x 0)) * ((b a : submoduleDef_90 C β e σ ν) : X → ℂ) ∧
      ∀ a (j : ℕ), m < w a + j → (P a).coeff j = 0 := by
  obtain ⟨P, hP, hc⟩ := poly_coeff_eq_zero_of_submodule_abs_lem (Top hE) b w _ h_mem_hyp_2074 m ⟨g, matrix_linear_le_lem_1170 m hg⟩ hg
  refine ⟨P, ?_, hc⟩
  have := congrArg Subtype.val hP
  rw [Submodule.coe_sum] at this
  simpa only [poly_eq_lem_34] using this

end ArtinGaloisNs760

end MatrixLinearNs2582

open MatrixLinearNs2582 in
theorem MatrixLinearNs2582 : IsMatrixLinearEqPred716 := by
  intro L S IsMatrixExistsPred128 X _ C k β e σ r ν hC hE
  classical
  let M := submoduleDef_90 C β e σ ν
  let T : Module.End ℂ M := Top hE
  let F : ℤ → Submodule ℂ M := fun m => (matrixLinearDef_1202 C β e σ ν m).comap M.subtype
  have h_mono_hyp_30 : Monotone F := fun m m' h => Submodule.comap_mono (mono_prop_lem_20 h)
  have hiff : ∀ m (f : M), T f ∈ F (m + 1) ↔ f ∈ F m := by
    intro m f
    obtain ⟨m', hm'⟩ := submodule_iff_lem_22.1 f.2
    exact ⟨fun h => matrix_linear_mem_lem_744 hE hm' h, fun h => matrix_linear_mem_lem_606 hE h⟩
  obtain ⟨m₀, hm₀⟩ := matrix_linear_exists_lem_1468 (ν := ν) L S hC hE
  have hbot : F m₀ = ⊥ := by
    ext f
    simp only [F, hm₀, Submodule.mem_comap, Submodule.mem_bot, Submodule.subtype_apply]
    exact ⟨fun h => Subtype.ext h, fun h => by simp [h]⟩
  have core_arithmetic_eq_lem_7230 : ∀ f : M, ∃ m, f ∈ F m := fun f => submodule_iff_lem_22.1 f.2
  have h_eq_hyp_126 := finrank_card_le_of_submodule_mono_lem F h_mono_hyp_30 m₀ hbot (Σ i : {i : Fin k // β i = none}, Fin (e i.1))
    (fun m => by
      obtain ⟨MatrixLinearNs2280, h_log_supp_eq_hyp⟩ := matrix_linear_eq_zero_lem_218 (ν := ν) L hC hE m
      exact ⟨MatrixLinearNs2280 ∘ₗ (Submodule.comapSubtypeEquivOfLe (matrix_linear_le_lem_1170 (m + 1))).toLinearMap,
        fun f hf => h_log_supp_eq_hyp _ hf⟩)
  rw [card_eq_lem_644 L hC hE] at h_eq_hyp_126
  obtain ⟨IsCoreArithmeticLePred110, b, w, hk, hbw, hli, h_mem_hyp_2074⟩ := IsMatrixExistsPred128 M T F C.deg_ne_lem h_mono_hyp_30 hiff ⟨m₀, hbot⟩ core_arithmetic_eq_lem_7230 h_eq_hyp_126
  obtain ⟨h_poly_hyp_58, h_step_hyp_19986⟩ := mvpoly_poly_submodule_ne_zero_lem_2 hC
  have hfin : ∀ ξ, Fintype (C.abs_le_lem_6 ξ) := fun ξ => (hC.2.2.2 ξ).fintype
  let Φ : ∀ ξ, (Fin IsCoreArithmeticLePred110 → ℂ) →ₗ[ℂ] (C.abs_le_lem_6 ξ → ℂ) := fun ξ =>
    { toFun := fun c x => ∑ a, c a * (b a : X → ℂ) x
      map_add' := fun c d => by ext x; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun t c => by ext x; simp [Finset.mul_sum, mul_assoc] }
  have hΦ : ∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 → Function.Surjective (Φ ξ) := by
    intro ξ hξ v
    have := hfin ξ
    have hδ : ∀ y : C.abs_le_lem_6 ξ, ∃ c : Fin IsCoreArithmeticLePred110 → ℂ, ∀ x : C.abs_le_lem_6 ξ,
        ∑ a, c a * (b a : X → ℂ) x = if x = y then 1 else 0 := by
      intro y
      have hy : C.p y.1 = ξ := Set.mem_singleton_iff.1 y.2.2
      obtain ⟨m, g, hg, hg1, hg0⟩ := matrix_linear_exists_lem_510 (ν := ν) L S hC hE y.1 y.2.1
      obtain ⟨P, hP, -⟩ := poly_coeff_eq_zero_of_submodule_abs_lem_2 hE b w h_mem_hyp_2074 m g hg
      refine ⟨fun a => (P a).eval (ξ 0), fun x => ?_⟩
      have hx := congrFun hP x.1
      have hpx : C.p x.1 0 = ξ 0 := by rw [Set.mem_singleton_iff.1 x.2.2]
      simp only [Finset.sum_apply, Pi.mul_apply, hpx] at hx
      rw [← hx]
      split_ifs with hxy
      · rw [hxy]; exact hg1
      · exact hg0 x.1 (by rw [hy]; exact x.2) (fun h => hxy (Subtype.ext h))
    choose h_le_hyp_6906 h_le_hyp_2496 using hδ
    refine ⟨∑ y, v y • h_le_hyp_6906 y, ?_⟩
    ext x
    change ∑ a, (∑ y, v y • h_le_hyp_6906 y) a * (b a : X → ℂ) x.1 = v x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, h_le_hyp_2496]
    simp
  have hcard : ∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 → ∀ _ : Fintype (C.abs_le_lem_6 ξ),
      Module.finrank ℂ (C.abs_le_lem_6 ξ → ℂ) = C.deg_ne_lem := by
    intro ξ hξ _
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (L.deriv_sum_eq_of_analytic_lem 1 X C hC).2.1 ξ hξ
  have h_le_hyp_916 : IsCoreArithmeticLePred110 = C.deg_ne_lem := by
    apply le_antisymm hk
    have := hfin h_poly_hyp_58
    have := LinearMap.finrank_range_le (Φ h_poly_hyp_58)
    rw [LinearMap.range_eq_top.2 (hΦ h_poly_hyp_58 h_step_hyp_19986), finrank_top, hcard h_poly_hyp_58 h_step_hyp_19986 (hfin h_poly_hyp_58),
      Module.finrank_fin_fun] at this
    exact this
  subst h_le_hyp_916
  refine ⟨fun a => (b a : X → ℂ), w, fun a => hbw a, ?_, fun c => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ a, w a ≤ N := ⟨(∑ a, |w a|).toNat, fun a =>
      le_trans (le_abs_self _) (le_trans (Finset.single_le_sum (f := fun a => |w a|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ a)) (Int.self_le_toNat _))⟩
    refine Filter.eventually_atTop.2 ⟨N, fun m hm => ?_⟩
    have h1 : dim (matrixLinearDef_1330 C β e σ ν (m : ℤ)) = Module.finrank ℂ (F m) := by
      unfold dim
      change Module.finrank ℂ (Submodule.span ℂ (matrixLinearDef_1202 C β e σ ν m : Set (X → ℂ))) = _
      rw [Submodule.span_eq]
      exact (Submodule.comapSubtypeEquivOfLe (matrix_linear_le_lem_1170 (ν := ν) (m : ℤ))).finrank_eq.symm
    rw [h1, h_mem_hyp_2074]
    refine finrank_submodule_exists_of_lin_indep_lem T b w hli m (fun a => ?_)
    have := hN a
    have : (N : ℤ) ≤ m := by exact_mod_cast hm
    omega
  · intro ξ hξ hc
    have := hfin ξ
    have hinj : Function.Injective (Φ ξ) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Module.finrank_fin_fun, hcard ξ hξ (hfin ξ)])).2 (hΦ ξ hξ)
    apply hinj
    rw [map_zero]
    ext x
    exact hc x.1 x.2
  · intro z hz hc
    let f : X → ℂ := ∑ a, c a • (b a : X → ℂ)
    have hfM : f ∈ submoduleDef_90 C β e σ ν := by
      have := (∑ a, c a • b a).2
      simpa [f, Submodule.coe_sum] using this
    obtain ⟨m, hm⟩ := submodule_iff_lem_22.1 hfM
    obtain ⟨g, hg, hfg⟩ := matrix_linear_exists_of_mvpoly_poly_lem_16 hC hE hz hm (fun i hi => by
      have := hc i hi
      convert this using 1
      ext s
      simp [f, Finset.sum_apply])
    obtain ⟨P, hP, -⟩ := poly_coeff_eq_zero_of_submodule_abs_lem_2 hE b w h_mem_hyp_2074 m g hg
    have key := matrix_linear_eq_zero_of_poly_lin_indep_lem_2 hE b hli
      (fun a => Polynomial.C (c a) - (Polynomial.X - Polynomial.C z) * P a) (by
        ext x
        have h1 := hfg x
        have h2 := congrFun hP x
        simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply] at h1 h2
        simp only [Finset.sum_apply, Pi.mul_apply, Polynomial.eval_sub, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_X, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        rw [← h2, h1]; ring)
    funext a
    have := congrArg (Polynomial.eval z) (key a)
    simpa using this
  · intro hc
    by_contra coeff_ne_zero_of_val_lem
    have hS : (Finset.univ.filter fun a => c a ≠ 0).Nonempty := by
      obtain ⟨a, ha⟩ := Function.ne_iff.1 coeff_ne_zero_of_val_lem
      exact ⟨a, by simpa using ha⟩
    let W := (Finset.univ.filter fun a => c a ≠ 0).sup' hS w
    have hW : ∀ a, c a ≠ 0 → w a ≤ W := fun a ha => Finset.le_sup' w (by simpa using ha)
    let f : X → ℂ := ∑ a, c a • ((fun x => C.p x 0) ^ (W - w a).toNat * (b a : X → ℂ))
    have hf : f ∈ matrixLinearDef_1202 C β e σ ν W := by
      refine Submodule.sum_mem _ fun a _ => ?_
      by_cases ha : c a = 0
      · simp [ha]
      · refine Submodule.smul_mem _ _ ?_
        have := matrix_linear_mem_lem_2416 hE (hbw a) (W - w a).toNat
        rwa [show w a + ((W - w a).toNat : ℤ) = W by have := hW a ha; omega] at this
    have hf' := matrix_linear_mem_lem_826 hE hf (fun i hi =>
      matrix_linear_prop_lem_1712 (hc i hi) (sum_eventually_lem_18 hE c (fun a => (b a : X → ℂ)) w W hW i hi))
    obtain ⟨P, hP, h_step_hyp_40776⟩ := poly_coeff_eq_zero_of_submodule_abs_lem_2 hE b w h_mem_hyp_2074 (W - 1) f hf'
    have key := matrix_linear_eq_zero_of_poly_lin_indep_lem_2 hE b hli
      (fun a => Polynomial.C (c a) * Polynomial.X ^ (W - w a).toNat - P a) (by
        ext x
        have h2 := congrFun hP x
        simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
          Pi.pow_apply] at h2
        simp only [Finset.sum_apply, Pi.mul_apply, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib, mul_assoc]
        rw [← h2, sub_self])
    obtain ⟨a, ha⟩ := hS
    have hca : c a ≠ 0 := by simpa using ha
    have h3 := congrArg (fun q => Polynomial.coeff q (W - w a).toNat) (key a)
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at h3
    rw [h_step_hyp_40776 a _ (by have := hW a hca; omega)] at h3
    exact hca (by simpa using h3)

end Arithmetic2.MilnorWood.Count2
