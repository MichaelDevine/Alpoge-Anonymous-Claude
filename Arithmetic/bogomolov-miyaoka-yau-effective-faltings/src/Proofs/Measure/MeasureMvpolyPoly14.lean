import Proofs.Measure.MeasurableMeasureIntegral43

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs20

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs6082

theorem of_complex_lem_907 {F G : ℂ → ℂ} {a : ℤ} (hF : complexEventuallyNhdsDef_3 F a) (hG : complexEventuallyNhdsDef_3 G a) :
    complexEventuallyNhdsDef_3 (F + G) a := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  refine ⟨c + d, ?_⟩
  filter_upwards [hc, hd] with s h1 h2
  calc ‖(F + G) s‖ ≤ ‖F s‖ + ‖G s‖ := norm_add_le _ _
    _ ≤ c * ‖s‖ ^ a + d * ‖s‖ ^ a := add_le_add h1 h2
    _ = (c + d) * ‖s‖ ^ a := by ring

theorem of_complex_lem_263 {F : ℂ → ℂ} {a : ℤ} (c : ℂ) (hF : complexEventuallyNhdsDef_3 F a) : complexEventuallyNhdsDef_3 (c • F) a := by
  obtain ⟨d, hd⟩ := hF
  refine ⟨‖c‖ * d, ?_⟩
  filter_upwards [hd] with s h
  rw [Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem aux_lem_1229 (a : ℤ) : complexEventuallyNhdsDef_3 0 a := ⟨0, Filter.Eventually.of_forall fun s => by simp⟩

theorem complex_eventually_le_lem_2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ≤ 1 := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)]
    with s hs
  simpa using hs

theorem of_complex_lem_821 {F : ℂ → ℂ} {a b : ℤ} (hF : complexEventuallyNhdsDef_3 F a) (h : b ≤ a) : complexEventuallyNhdsDef_3 F b := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨max c 0, ?_⟩
  filter_upwards [hc, complex_eventually_le_lem_2, self_mem_nhdsWithin] with s hs hs1 hs0
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
  calc ‖F s‖ ≤ c * ‖s‖ ^ a := hs
    _ ≤ max c 0 * ‖s‖ ^ a :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hpos.le _)
    _ ≤ max c 0 * ‖s‖ ^ b :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ hpos hs1 h) (le_max_right _ _)

theorem of_complex_eventually_lem_9 {F G : ℂ → ℂ} {a : ℤ} (hF : complexEventuallyNhdsDef_3 F a)
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), F s = G s) : complexEventuallyNhdsDef_3 G a := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨c, by filter_upwards [hc, h] with s h1 h2; rwa [← h2]⟩

theorem aux_lem_9683 {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} {f g : X → ℂ}
    (hf : U.aux_sym_8435 f) (hg : U.aux_sym_8435 g) : U.aux_sym_8435 (f + g) :=
  fun O σ h => (hf O σ h).add (hg O σ h)

theorem of_complex_lem_453 {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} {f : X → ℂ} (c : ℂ)
    (hf : U.aux_sym_8435 f) : U.aux_sym_8435 (c • f) :=
  fun O σ h => (hf O σ h).const_smul c

theorem aux_lem_29515 {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} : U.aux_sym_8435 0 :=
  fun _ _ _ => differentiableOn_const 0

def aux_sym_8223 {X : Type} [TopologicalSpace X] (C : aux_sym_2191 X 1) {k : ℕ} (β : Fin k → Option ℂ)
    (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (ν : Fin k → ℤ) (m : ℤ) : Submodule ℂ (X → ℂ) where
  carrier := complexOptionDef_12 C β e σ ν m
  add_mem' := fun {f g} hf hg => ⟨aux_lem_9683 hf.1 hg.1, fun x hx => by simp [hf.2.1 x hx, hg.2.1 x hx],
    fun i => of_complex_lem_907 (hf.2.2 i) (hg.2.2 i)⟩
  zero_mem' := ⟨aux_lem_29515, fun _ _ => rfl, fun _ => aux_lem_1229 _⟩
  smul_mem' := fun c f hf => ⟨of_complex_lem_453 c hf.1, fun x hx => by simp [hf.2.1 x hx],
    fun i => of_complex_lem_263 c (hf.2.2 i)⟩

theorem iff_of_complex_lem_8 {X : Type} [TopologicalSpace X] {C : aux_sym_2191 X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {ν : Fin k → ℤ} {m : ℤ} {f : X → ℂ} :
    f ∈ aux_sym_8223 C β e σ ν m ↔ f ∈ complexOptionDef_12 C β e σ ν m := Iff.rfl

theorem mono_of_complex_option_lem {X : Type} [TopologicalSpace X] {C : aux_sym_2191 X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {ν : Fin k → ℤ} : Monotone (aux_sym_8223 C β e σ ν) := by
  intro m m' h f hf
  refine ⟨hf.1, hf.2.1, fun i => of_complex_lem_821 (hf.2.2 i) ?_⟩
  cases β i with
  | none => simp only [Option.elim]; nlinarith [(Int.natCast_nonneg (e i))]
  | some _ => simp [Option.elim]

section AuxStruct92
variable {X : Type} [TopologicalSpace X] {C : aux_sym_2191 X 1} {k : ℕ} {β : Fin k → Option ℂ}
  {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ} {ν : Fin k → ℤ}

theorem complex_nhds_ne_lem_3 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) : complexNormDef_42 e r ∈ 𝓝[≠] (0 : ℂ) := by
  have h1 : {s : ℂ | ‖s‖ ^ e < r} ∈ 𝓝 (0 : ℂ) := by
    apply IsOpen.mem_nhds
    · exact isOpen_lt (continuous_norm.pow e) continuous_const
    · simp [zero_pow he.ne', hr]
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with s h1 h2
  exact ⟨h2, h1⟩

theorem complex_eventually_ne_zero_lem_2 (hE : C.mvpolyComplexContinuousDef β e σ r) (i : Fin k) : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
    s ≠ 0 ∧ σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = complexOptionDef_17 (β i) (e i) s := by
  filter_upwards [complex_nhds_ne_lem_3 (hE.2.2.1 i).1 hE.1] with s hs
  exact ⟨hs.1, (hE.2.2.1 i).2.2.2 s hs⟩

theorem of_complex_lem_154 {F G : ℂ → ℂ} {a b : ℤ} (hF : complexEventuallyNhdsDef_3 F a) (hG : complexEventuallyNhdsDef_3 G b) :
    complexEventuallyNhdsDef_3 (F * G) (a + b) := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  refine ⟨c * d, ?_⟩
  filter_upwards [hc, hd, self_mem_nhdsWithin] with s h1 h2 hs
  have hs' : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs
  rw [Pi.mul_apply, norm_mul, zpow_add₀ hs']
  calc ‖F s‖ * ‖G s‖ ≤ (c * ‖s‖ ^ a) * (d * ‖s‖ ^ b) :=
        mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = c * d * (‖s‖ ^ a * ‖s‖ ^ b) := by ring

theorem complex_lem_249 (n : ℤ) : complexEventuallyNhdsDef_3 (fun s : ℂ => s ^ n) n :=
  ⟨1, Filter.Eventually.of_forall fun s => by simp [norm_zpow]⟩

theorem aux_lem_31382 (hE : C.mvpolyComplexContinuousDef β e σ r) (i : Fin k) :
    complexEventuallyNhdsDef_3 ((fun x => C.p x 0) ∘ σ i) (-(β i).elim (e i : ℤ) fun _ => 0) := by
  cases hb : β i with
  | none =>
    refine of_complex_eventually_lem_9 (complex_lem_249 (-(e i : ℤ))) ?_
    filter_upwards [complex_eventually_ne_zero_lem_2 hE i] with s hs
    simp [hs.2.2, complexOptionDef_17, hb, zpow_neg]
  | some b =>
    refine ⟨‖b‖ + 1, ?_⟩
    filter_upwards [complex_eventually_ne_zero_lem_2 hE i, complex_eventually_le_lem_2] with s hs h1
    simp only [Option.elim, neg_zero, zpow_zero, mul_one, Function.comp_apply, hs.2.2, complexOptionDef_17,
      hb]
    calc ‖b + s ^ e i‖ ≤ ‖b‖ + ‖s‖ ^ e i := by rw [← norm_pow]; exact norm_add_le _ _
      _ ≤ ‖b‖ + 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) h1

theorem of_complex_lem_373 {f : X → ℂ} (hf : C.aux_sym_8435 f) : C.aux_sym_8435 ((fun x => C.p x 0) * f) := by
  intro O σ' hs
  refine ((differentiable_apply (0 : Fin 1)).differentiableOn.mul (hf O σ' hs)).congr ?_
  intro ξ hξ
  simp [(hs.2.2 ξ hξ).2]

theorem mem_of_complex_lem_43 (hE : C.mvpolyComplexContinuousDef β e σ r) {f : X → ℂ} {m : ℤ} (hf : f ∈ aux_sym_8223 C β e σ ν m) :
    (fun x => C.p x 0) * f ∈ aux_sym_8223 C β e σ ν (m + 1) := by
  refine ⟨of_complex_lem_373 hf.1, fun x hx => by simp [hf.2.1 x hx], fun i => ?_⟩
  have h := of_complex_lem_154 (aux_lem_31382 hE i) (hf.2.2 i)
  cases hb : β i with
  | none =>
    simp only [hb, Option.elim] at h ⊢
    rw [show ν i - (m + 1) * (e i : ℤ) = -(e i : ℤ) + (ν i - m * e i) by ring]
    exact h
  | some b =>
    simp only [hb, Option.elim] at h ⊢
    rw [show ν i - 0 = -0 + (ν i - 0) by ring]
    exact h

theorem aux_lem_31355 (hE : C.mvpolyComplexContinuousDef β e σ r) (i : Fin k) (hb : β i = none) :
    complexEventuallyNhdsDef_3 (fun s => (C.p (σ i s) 0)⁻¹) (e i : ℤ) := by
  refine of_complex_eventually_lem_9 (complex_lem_249 (e i : ℤ)) ?_
  filter_upwards [complex_eventually_ne_zero_lem_2 hE i] with s hs
  simp [hs.2.2, complexOptionDef_17, hb]

theorem mem_of_complex_lem_51 (hE : C.mvpolyComplexContinuousDef β e σ r) {f : X → ℂ} {m m' : ℤ} (hf : f ∈ aux_sym_8223 C β e σ ν m')
    (h : (fun x => C.p x 0) * f ∈ aux_sym_8223 C β e σ ν (m + 1)) : f ∈ aux_sym_8223 C β e σ ν m := by
  refine ⟨hf.1, hf.2.1, fun i => ?_⟩
  cases hb : β i with
  | none =>
    have h1 := of_complex_lem_154 (aux_lem_31355 hE i hb) (h.2.2 i)
    simp only [hb, Option.elim] at h1 ⊢
    rw [show ν i - m * (e i : ℤ) = (e i : ℤ) + (ν i - (m + 1) * e i) by ring]
    refine of_complex_eventually_lem_9 h1 ?_
    filter_upwards [complex_eventually_ne_zero_lem_2 hE i] with s hs
    have h0 : C.p (σ i s) 0 ≠ 0 := by
      rw [hs.2.2, hb]; simp [complexOptionDef_17, hs.1]
    simp only [Pi.mul_apply, Function.comp_apply]
    field_simp
  | some b =>
    have h1 := hf.2.2 i
    simp only [hb, Option.elim] at h1 ⊢
    exact h1

theorem complex_nhds_ne_lem_6 {e₀ : ℕ} {r₀ : ℝ} (he : 0 < e₀) (hr : 0 < r₀) :
    complexNormDef_42 e₀ r₀ ∈ 𝓝[≠] (0 : ℂ) := by
  have h1 : {s : ℂ | ‖s‖ ^ e₀ < r₀} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt (continuous_norm.pow e₀) continuous_const).mem_nhds
      (by simp [zero_pow he.ne', hr])
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with s hs hs0
  exact ⟨hs0, hs⟩

theorem mvpoly_norm_eq_zero_of_complex_lem (hE : C.mvpolyComplexContinuousDef β e σ r) {G : X → ℂ}
    (hlim : ∀ i, Tendsto (G ∘ σ i) (𝓝[≠] 0) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ρ : ℝ, 0 < ρ ∧ ∀ x ∈ C.Ω, (R < ‖C.p x 0‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < ρ) → ‖G x‖ ≤ ε := by
  obtain ⟨hr, hroots, h_step_13132, hcover⟩ := hE
  have aux_sym_398 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ i, ‖G (σ i s)‖ ≤ ε :=
    Filter.eventually_all.2 fun i => ((hlim i).eventually
      (Metric.closedBall_mem_nhds (0 : ℂ) hε)).mono fun s hs => by simpa using hs
  obtain ⟨δ, hδ, h_step_353⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 aux_sym_398)
  set δ' := min δ 1 with h_step_54848
  have aux_sym_6898 : 0 < δ' := lt_min hδ one_pos
  have h_step_3300 : δ' ≤ 1 := min_le_right _ _
  set E := ∑ i, e i with h_step_41183
  set q := δ' ^ E with h_step_4024
  have hq : 0 < q := pow_pos aux_sym_6898 _
  refine ⟨max q⁻¹ r⁻¹, min q r, lt_min hq hr, fun x hx h_step_28198 => ?_⟩
  have h_step_14504 : r⁻¹ < ‖C.p x 0‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < r := by
    rcases h_step_28198 with h | ⟨b, hb, h⟩
    · exact Or.inl (lt_of_le_of_lt (le_max_right _ _) h)
    · exact Or.inr ⟨b, hb, lt_of_lt_of_le h (min_le_right _ _)⟩
  obtain ⟨⟨i, s⟩, ⟨hs, hsx⟩, -⟩ := hcover x hx h_step_14504
  simp only at hs hsx
  obtain ⟨he, hβ, -, hσ⟩ := h_step_13132 i
  have hps := (hσ s hs).2
  rw [hsx] at hps
  have h_step_30092 : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
  suffices hsq : ‖s‖ ^ e i < q by
    have hlt : ‖s‖ < δ' := by
      by_contra aux_sym_1561
      rw [not_lt] at aux_sym_1561
      have : q ≤ ‖s‖ ^ e i := by
        calc q = δ' ^ E := rfl
          _ ≤ δ' ^ e i := pow_le_pow_of_le_one aux_sym_6898.le h_step_3300
              (Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i))
          _ ≤ ‖s‖ ^ e i := pow_le_pow_left₀ aux_sym_6898.le aux_sym_1561 _
      exact absurd hsq (not_lt.2 this)
    have := h_step_353 (show dist s 0 < δ by simpa using lt_of_lt_of_le hlt (min_le_left _ _)) hs.1
    rw [← hsx]
    exact this i
  cases aux_sym_6026 : β i with
  | none =>
    rw [aux_sym_6026] at hps
    simp only [complexOptionDef_17, Option.elim] at hps
    have hnorm : ‖C.p x 0‖ = (‖s‖ ^ e i)⁻¹ := by rw [hps, norm_inv, norm_pow]
    rcases h_step_28198 with h | ⟨b, hb, h⟩
    · have : q⁻¹ < (‖s‖ ^ e i)⁻¹ := lt_of_le_of_lt (le_max_left _ _) (hnorm ▸ h)
      exact (inv_lt_inv₀ hq h_step_30092).1 this
    · exfalso
      have hb' := (hroots b hb).1
      have h1 : ‖C.p x 0‖ ≤ ‖b‖ + ‖C.p x 0 - b‖ := by
        have := norm_add_le b (C.p x 0 - b)
        simpa using this
      have h2 : r⁻¹ < ‖C.p x 0‖ := by
        rw [hnorm]
        exact (inv_lt_inv₀ hr h_step_30092).2 hs.2
      have h3 : ‖C.p x 0 - b‖ < r := lt_of_lt_of_le h (min_le_right _ _)
      linarith
  | some b' =>
    rw [aux_sym_6026] at hps
    simp only [complexOptionDef_17, Option.elim] at hps
    have h_step_25822 := hβ b' aux_sym_6026
    have hsr : ‖s‖ ^ e i < r := hs.2
    rcases h_step_28198 with h | ⟨b, hb, h⟩
    · exfalso
      have h1 : ‖C.p x 0‖ ≤ ‖b'‖ + ‖s‖ ^ e i := by
        rw [hps, ← norm_pow]
        exact norm_add_le _ _
      have h2 := (hroots b' h_step_25822).1
      have h3 : r⁻¹ ≤ max q⁻¹ r⁻¹ := le_max_right _ _
      linarith
    · by_cases h_step_51704 : b' = b
      · subst h_step_51704
        have : C.p x 0 - b' = s ^ e i := by rw [hps]; ring
        rw [this, norm_pow] at h
        exact lt_of_lt_of_le h (min_le_left _ _)
      · exfalso
        have h1 := (hroots b hb).2 b' h_step_25822 h_step_51704
        have h2 : ‖b' - b‖ ≤ ‖C.p x 0 - b‖ + ‖C.p x 0 - b'‖ := by
          calc ‖b' - b‖ = ‖(C.p x 0 - b) - (C.p x 0 - b')‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        have h3 : ‖C.p x 0 - b'‖ = ‖s‖ ^ e i := by rw [hps]; simp [norm_pow]
        have h4 : ‖C.p x 0 - b‖ < r := lt_of_lt_of_le h (min_le_right _ _)
        linarith

theorem complex_deriv_mem_of_mvpoly_lem (L : AuxNs263) (hC : C.mvpolyEvalDef_9) {G : X → ℂ} (hG : C.aux_sym_8435 G) (t : ℂ)
    (ht : MvPolynomial.eval (fun _ => t) C.Δ ≠ 0) :
    DifferentiableAt ℂ (fun t : ℂ => ∑ᶠ x ∈ C.aux_sym_124 (fun _ => t), G x) t := by
  obtain ⟨-, -, h_step_19393, -⟩ := L.aux_sym_8886 1 X C hC
  have hopen : IsOpen {ξ : AuxStruct22 1 | MvPolynomial.eval ξ C.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (fun _ => t) ht
  obtain ⟨τ, hτ, hbij⟩ := h_step_19393 (Metric.ball (fun _ => t) ε) Metric.isOpen_ball
    (convex_ball _ _) (fun ξ hξ => hball hξ)
  have h_step_13798 : Continuous fun t' : ℂ => (fun _ : Fin 1 => t') := continuous_pi fun _ => continuous_id
  have h_step_42453 : ∀ᶠ t' in 𝓝 t, (fun _ : Fin 1 => t') ∈ Metric.ball (fun _ : Fin 1 => t) ε :=
    h_step_13798.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  have heq : (fun t' : ℂ => ∑ j, G (τ j (fun _ => t'))) =ᶠ[𝓝 t]
      fun t' => ∑ᶠ x ∈ C.aux_sym_124 (fun _ => t'), G x := by
    filter_upwards [h_step_42453] with t' ht'
    rw [← finsum_mem_eq_of_bijOn (fun j => τ j (fun _ => t')) (hbij _ ht') (fun j _ => rfl),
      finsum_mem_univ, finsum_eq_sum_of_fintype]
  have h_step_11000 : DifferentiableAt ℂ (fun t' : ℂ => (fun _ : Fin 1 => t')) t :=
    differentiableAt_pi.2 fun _ => differentiableAt_id
  have hsum : DifferentiableAt ℂ (fun t' : ℂ => ∑ j, G (τ j (fun _ => t'))) t := by
    have h := DifferentiableAt.sum (𝕜 := ℂ) (u := Finset.univ)
      (A := fun (j : Fin C.aux_sym_377) (t' : ℂ) => G (τ j (fun _ => t'))) (x := t) ?_
    · convert h using 1
      ext t'
      simp [Finset.sum_apply]
    intro j _
    have hd : DifferentiableAt ℂ (G ∘ τ j) (fun _ => t) :=
      (hG _ _ (hτ j)).differentiableAt (Metric.ball_mem_nhds _ hε)
    exact (DifferentiableAt.comp (g := G ∘ τ j) t hd h_step_11000 :
      DifferentiableAt ℂ ((G ∘ τ j) ∘ fun t' : ℂ => (fun _ : Fin 1 => t')) t)
  exact hsum.congr_of_eventuallyEq heq.symm

theorem sum_eq_zero_of_mvpoly_complex_lem (L : AuxNs263) (hC : C.mvpolyEvalDef_9) (hE : C.mvpolyComplexContinuousDef β e σ r) {G : X → ℂ}
    (hG : C.aux_sym_8435 G) (hlim : ∀ i, Tendsto (G ∘ σ i) (𝓝[≠] 0) (𝓝 0)) (t : ℂ)
    (ht : MvPolynomial.eval (fun _ => t) C.Δ ≠ 0) :
    ∑ᶠ x ∈ C.aux_sym_124 (fun _ => t), G x = 0 := by
  classical
  set aux_sym_1065 : ℂ → ℂ := fun t => ∑ᶠ x ∈ C.aux_sym_124 (fun _ => t), G x with h_step_19766
  set T' : ℂ → ℂ := fun t => if MvPolynomial.eval (fun _ => t) C.Δ = 0 then 0 else aux_sym_1065 t with hT'
  obtain ⟨-, hcard, -⟩ := L.aux_sym_8886 1 X C hC
  have h_step_41736 : ∀ ε > 0, ∃ R ρ : ℝ, 0 < ρ ∧ ∀ t, (R < ‖t‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖t - b‖ < ρ) → ‖T' t‖ ≤ C.aux_sym_377 * ε := by
    intro ε hε
    obtain ⟨R, ρ, hρ, h⟩ := mvpoly_norm_eq_zero_of_complex_lem hE hlim hε
    refine ⟨R, ρ, hρ, fun t ht => ?_⟩
    simp only [hT']
    split_ifs with h0
    · simp only [norm_zero]; positivity
    · have hfin := hC.2.2.2 (fun _ => t)
      simp only [h_step_19766]
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
      calc ‖∑ x ∈ hfin.toFinset, G x‖ ≤ ∑ x ∈ hfin.toFinset, ‖G x‖ := norm_sum_le _ _
        _ ≤ ∑ x ∈ hfin.toFinset, ε := Finset.sum_le_sum fun x hx => by
            rw [Set.Finite.mem_toFinset] at hx
            have hxp : C.p x = fun _ => t := hx.2
            apply h x hx.1
            simp only [hxp]
            exact ht
        _ = C.aux_sym_377 * ε := by
            rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin, hcard _ h0]
  have hopen : IsOpen {t : ℂ | MvPolynomial.eval (fun _ => t) C.Δ ≠ 0} :=
    isOpen_ne_fun ((MvPolynomial.continuous_eval _).comp (continuous_pi fun _ => continuous_id))
      continuous_const
  have h_step_36962 : ∀ t, MvPolynomial.eval (fun _ => t) C.Δ ≠ 0 → DifferentiableAt ℂ T' t := by
    intro t ht
    refine (complex_deriv_mem_of_mvpoly_lem L hC hG t ht).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ht] with t' ht'
    simp [hT', ht', h_step_19766]
  have h_step_43002 : ∀ ε > (0 : ℝ), (C.aux_sym_377 : ℝ) * (ε / (C.aux_sym_377 + 1)) < ε := by
    intro ε hε
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have h_step_12178 : ∀ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ContinuousAt T' b := by
    intro b hb
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨R, ρ, hρ, h⟩ := h_step_41736 (ε / (C.aux_sym_377 + 1)) (by positivity)
    refine ⟨ρ, hρ, fun t ht => ?_⟩
    have aux_sym_989 : T' b = 0 := by simp [hT', hb]
    rw [aux_sym_989, dist_zero_right]
    exact lt_of_le_of_lt (h t (Or.inr ⟨b, hb, by rwa [dist_eq_norm] at ht⟩)) (h_step_43002 ε hε)
  have hdiff : Differentiable ℂ T' := by
    intro t
    by_cases ht : MvPolynomial.eval (fun _ => t) C.Δ = 0
    · have hr := hE.1
      have hball : Metric.ball t r ∈ 𝓝 t := Metric.ball_mem_nhds _ hr
      have hon : DifferentiableOn ℂ T' (Metric.ball t r \ {t}) := by
        intro t' ht'
        apply DifferentiableAt.differentiableWithinAt
        apply h_step_36962
        intro h0
        have h1 := (hE.2.1 t ht).2 t' h0 (by simpa using ht'.2)
        have h2 : ‖t' - t‖ < r := by simpa [dist_eq_norm] using ht'.1
        linarith
      exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hball).1
        ⟨hon, h_step_12178 t ht⟩).differentiableAt hball
    · exact h_step_36962 t ht
  have h_step_784 : Tendsto T' (cocompact ℂ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, ρ, hρ, h⟩ := h_step_41736 (ε / (C.aux_sym_377 + 1)) (by positivity)
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with t ht
    rw [dist_zero_right]
    exact lt_of_le_of_lt (h t (Or.inl ht)) (h_step_43002 ε hε)
  have h0 := hdiff.apply_eq_of_tendsto_cocompact t h_step_784
  simpa [hT', ht, h_step_19766] using h0

theorem mvpoly_complex_le_lem_13 (P : MvPolynomial (Fin 1) ℂ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℂ, 1 ≤ ‖t‖ →
    ‖MvPolynomial.eval (fun _ => t) P‖ ≤ A * ‖t‖ ^ P.totalDegree := by
  refine ⟨∑ d ∈ P.support, ‖P.coeff d‖,
    Finset.sum_nonneg fun _ _ => norm_nonneg _, fun t ht => ?_⟩
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Finset.prod_pow_eq_pow_sum, norm_pow]
  exact pow_le_pow_right₀ ht (MvPolynomial.le_totalDegree hd)

theorem mvpoly_complex_lem_21 (P : MvPolynomial (Fin 1) ℂ) :
    Differentiable ℂ fun ξ : AuxStruct22 1 => MvPolynomial.eval ξ P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact fun ξ => (hp ξ).add (hq ξ)
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact fun ξ => (hp ξ).mul (differentiable_apply n ξ)

theorem mvpoly_complex_le_lem_3 (P : MvPolynomial (Fin 1) ℂ) (b : ℂ)
    (hb : MvPolynomial.eval (fun _ => b) P = 0) :
    ∃ A > 0, ∀ᶠ u in 𝓝 (0 : ℂ), ‖MvPolynomial.eval (fun _ => b + u) P‖ ≤ A * ‖u‖ := by
  have hd : Differentiable ℂ fun u : ℂ => MvPolynomial.eval (fun _ : Fin 1 => b + u) P :=
    (mvpoly_complex_lem_21 P).comp
      (differentiable_pi.2 fun _ => (differentiable_const b).add differentiable_id)
  obtain ⟨A, hA, hO⟩ := ((hd 0).hasFDerivAt.isBigO_sub).exists_pos
  refine ⟨A, hA, ?_⟩
  filter_upwards [hO.bound] with u hu
  simpa [hb] using hu

theorem tendsto_nhds_ne_of_complex_lem {F : ℂ → ℂ} {K : ℝ} {a : ℤ} (ha : 1 ≤ a)
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖F s‖ ≤ K * ‖s‖ ^ a) : Tendsto F (𝓝[≠] 0) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun s : ℂ => |K| * ‖s‖) ?_ ?_
  · filter_upwards [h, complex_eventually_le_lem_2, self_mem_nhdsWithin] with s hs hs1 hs0
    have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
    calc ‖F s‖ ≤ K * ‖s‖ ^ a := hs
      _ ≤ |K| * ‖s‖ ^ a := mul_le_mul_of_nonneg_right (le_abs_self K) (zpow_nonneg hpos.le _)
      _ ≤ |K| * ‖s‖ ^ (1 : ℤ) := mul_le_mul_of_nonneg_left
          (zpow_le_zpow_right_of_le_one₀ hpos hs1 ha) (abs_nonneg K)
      _ = |K| * ‖s‖ := by rw [zpow_one]
  · have : Tendsto (fun s : ℂ => |K| * ‖s‖) (𝓝 0) (𝓝 (|K| * ‖(0 : ℂ)‖)) :=
      (continuous_const.mul continuous_norm).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds

theorem mvpoly_complex_le_lem_20 (hE : C.mvpolyComplexContinuousDef β e σ r) {f h : X → ℂ} {K : ℝ} {c N : ℕ} {m : ℤ}
    (hf : f ∈ aux_sym_8223 C β e σ ν m) (hh : ∀ x ∈ C.Ω, ‖h x‖ ≤ 1 + K * (1 + ‖C.p x 0‖ ^ 2) ^ c)
    (i : Fin k) (b : ℂ) (aux_sym_6026 : β i = some b) :
    ∃ K', ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      ‖f (σ i s) * (MvPolynomial.eval (C.p (σ i s)) C.Δ) ^ N * h (σ i s)‖ ≤
        K' * ‖s‖ ^ (ν i + N) := by
  obtain ⟨hr, -, h_step_13132, -⟩ := hE
  obtain ⟨he, hβ, -, hσ⟩ := h_step_13132 i
  have h_step_32751 := hβ b aux_sym_6026
  obtain ⟨c₁, hc₁⟩ := hf.2.2 i
  rw [aux_sym_6026] at hc₁
  obtain ⟨A, hA, h_step_25133⟩ := mvpoly_complex_le_lem_3 C.Δ b h_step_32751
  have htend : Tendsto (fun s : ℂ => s ^ e i) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℂ => s ^ e i) (𝓝 0) (𝓝 (0 ^ e i)) := (continuous_pow _).tendsto 0
    rw [zero_pow he.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  set H := 1 + |K| * (1 + (‖b‖ + 1) ^ 2) ^ c with hH
  refine ⟨max c₁ 0 * A ^ N * H, ?_⟩
  filter_upwards [hc₁, htend.eventually h_step_25133, complex_nhds_ne_lem_6 he hr, complex_eventually_le_lem_2,
    self_mem_nhdsWithin] with s hs1 aux_sym_4074 h_step_49251 h_step_6837 hs0
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
  obtain ⟨h_step_54887, hp⟩ := hσ s h_step_49251
  rw [aux_sym_6026] at hp
  simp only [complexOptionDef_17, Option.elim] at hp
  have hpx : C.p (σ i s) = fun _ => b + s ^ e i :=
    funext fun j => by rw [Fin.fin_one_eq_zero j, hp]
  have hfb : ‖f (σ i s)‖ ≤ max c₁ 0 * ‖s‖ ^ ν i := by
    simp only [Option.elim, sub_zero, Function.comp] at hs1
    exact hs1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hpos.le _))
  have h_step_27241 : ‖MvPolynomial.eval (C.p (σ i s)) C.Δ‖ ≤ A * ‖s‖ := by
    rw [hpx]
    calc _ ≤ A * ‖s ^ e i‖ := aux_sym_4074
      _ ≤ A * ‖s‖ := by
        rw [norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hpos.le h_step_6837 he.ne') hA.le
  have h_step_28942 : ‖h (σ i s)‖ ≤ H := by
    refine (hh _ h_step_54887).trans ?_
    rw [hp]
    have h1 : ‖b + s ^ e i‖ ≤ ‖b‖ + 1 := by
      calc ‖b + s ^ e i‖ ≤ ‖b‖ + ‖s ^ e i‖ := norm_add_le _ _
        _ ≤ ‖b‖ + 1 := by rw [norm_pow]; gcongr; exact pow_le_one₀ hpos.le h_step_6837
    have h2 : (1 + ‖b + s ^ e i‖ ^ 2) ^ c ≤ (1 + (‖b‖ + 1) ^ 2) ^ c := by gcongr
    have h3 : K * (1 + ‖b + s ^ e i‖ ^ 2) ^ c ≤ |K| * (1 + (‖b‖ + 1) ^ 2) ^ c :=
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg K))
    linarith
  rw [norm_mul, norm_mul, norm_pow, zpow_add₀ hpos.ne', zpow_natCast]
  calc ‖f (σ i s)‖ * ‖MvPolynomial.eval (C.p (σ i s)) C.Δ‖ ^ N * ‖h (σ i s)‖
      ≤ (max c₁ 0 * ‖s‖ ^ ν i) * (A * ‖s‖) ^ N * H := by gcongr
    _ = max c₁ 0 * A ^ N * H * (‖s‖ ^ ν i * ‖s‖ ^ N) := by ring

theorem aux_eq_lem_10809 (u : ℝ) (hu : 0 < u) (a : ℤ) (e₀ n : ℕ) :
    u ^ a * ((u ^ e₀)⁻¹) ^ n = u ^ (a - e₀ * n) := by
  rw [inv_pow, ← pow_mul, ← zpow_natCast u (e₀ * n), ← zpow_neg, ← zpow_add₀ hu.ne']
  congr 1

theorem mvpoly_complex_le_lem_15 (hE : C.mvpolyComplexContinuousDef β e σ r) {f h : X → ℂ} {K : ℝ} {c N : ℕ} {m : ℤ}
    (hf : f ∈ aux_sym_8223 C β e σ ν m) (hh : ∀ x ∈ C.Ω, ‖h x‖ ≤ 1 + K * (1 + ‖C.p x 0‖ ^ 2) ^ c)
    (i : Fin k) (aux_sym_6026 : β i = none) :
    ∃ K', ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      ‖f (σ i s) * (MvPolynomial.eval (C.p (σ i s)) C.Δ) ^ N * h (σ i s)‖ ≤
        K' * ‖s‖ ^ (ν i - m * e i - e i * (C.Δ.totalDegree * N + 2 * c)) := by
  obtain ⟨hr, -, h_step_13132, -⟩ := hE
  obtain ⟨he, -, -, hσ⟩ := h_step_13132 i
  obtain ⟨c₁, hc₁⟩ := hf.2.2 i
  rw [aux_sym_6026] at hc₁
  obtain ⟨A, hA, h_step_51502⟩ := mvpoly_complex_le_lem_13 C.Δ
  set D := C.Δ.totalDegree with hD
  refine ⟨max c₁ 0 * A ^ N * (1 + |K| * 2 ^ c), ?_⟩
  filter_upwards [hc₁, complex_nhds_ne_lem_6 he hr, complex_eventually_le_lem_2, self_mem_nhdsWithin]
    with s hs1 h_step_49251 h_step_6837 hs0
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
  obtain ⟨h_step_54887, hp⟩ := hσ s h_step_49251
  rw [aux_sym_6026] at hp
  simp only [complexOptionDef_17, Option.elim] at hp
  have hpx : C.p (σ i s) = fun _ => (s ^ e i)⁻¹ :=
    funext fun j => by rw [Fin.fin_one_eq_zero j, hp]
  set aux_sym_6854 := (‖s‖ ^ e i)⁻¹ with h_step_30236
  have h_step_48773 : ‖(s ^ e i)⁻¹‖ = aux_sym_6854 := by rw [norm_inv, norm_pow]
  have h_step_43270 : 1 ≤ aux_sym_6854 := one_le_inv₀ (pow_pos hpos _) |>.2 (pow_le_one₀ hpos.le h_step_6837)
  have hfb : ‖f (σ i s)‖ ≤ max c₁ 0 * ‖s‖ ^ (ν i - m * e i) := by
    simp only [Option.elim, Function.comp] at hs1
    exact hs1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hpos.le _))
  have h_step_27241 : ‖MvPolynomial.eval (C.p (σ i s)) C.Δ‖ ≤ A * aux_sym_6854 ^ D := by
    rw [hpx, ← h_step_48773]
    exact h_step_51502 _ (h_step_48773 ▸ h_step_43270)
  have h_step_28942 : ‖h (σ i s)‖ ≤ (1 + |K| * 2 ^ c) * aux_sym_6854 ^ (2 * c) := by
    refine (hh _ h_step_54887).trans ?_
    rw [hp, h_step_48773]
    have h1 : (1 + aux_sym_6854 ^ 2) ^ c ≤ 2 ^ c * aux_sym_6854 ^ (2 * c) := by
      rw [pow_mul, ← mul_pow]
      gcongr
      nlinarith
    have h2 : 1 ≤ aux_sym_6854 ^ (2 * c) := one_le_pow₀ h_step_43270
    have h3 : K * (1 + aux_sym_6854 ^ 2) ^ c ≤ |K| * (2 ^ c * aux_sym_6854 ^ (2 * c)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg K))
    nlinarith
  rw [norm_mul, norm_mul, norm_pow]
  calc ‖f (σ i s)‖ * ‖MvPolynomial.eval (C.p (σ i s)) C.Δ‖ ^ N * ‖h (σ i s)‖
      ≤ (max c₁ 0 * ‖s‖ ^ (ν i - m * e i)) * (A * aux_sym_6854 ^ D) ^ N *
          ((1 + |K| * 2 ^ c) * aux_sym_6854 ^ (2 * c)) := by gcongr
    _ = max c₁ 0 * A ^ N * (1 + |K| * 2 ^ c) *
          (‖s‖ ^ (ν i - m * e i) * aux_sym_6854 ^ (D * N + 2 * c)) := by ring
    _ = _ := by
      rw [h_step_30236, aux_eq_lem_10809 _ hpos]
      push_cast
      ring_nf

theorem aux_eq_lem_16115 (L : AuxNs263) (S : AuxNs308) (hC : C.mvpolyEvalDef_9) (hE : C.mvpolyComplexContinuousDef β e σ r) :
    ∃ m, aux_sym_8223 C β e σ ν m = ⊥ := by
  classical
  obtain ⟨c, hc⟩ := S 1 X C hC
  set D := C.Δ.totalDegree with hD
  set h_step_38305 : ℕ := ∑ i, (ν i).natAbs with h_step_44530
  set N : ℕ := h_step_38305 + 1 with hN
  refine ⟨-((2 * c + D * N + h_step_38305 + 1 : ℕ) : ℤ), ?_⟩
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  funext x₀
  by_cases hx₀ : x₀ ∈ C.Ω
  swap
  · exact hf.2.1 x₀ hx₀
  obtain ⟨h, ⟨h_step_52819, -, K, hK⟩, h1, h0⟩ := hc x₀ hx₀
  have h_step_21529 : ∀ x ∈ C.Ω, ‖h x‖ ≤ 1 + K * (1 + ‖C.p x 0‖ ^ 2) ^ c := by
    intro x hx
    have := hK x hx
    have hα : Real.exp (((c : ℝ) • C.α) x) = (1 + ‖C.p x 0‖ ^ 2) ^ c := by
      simp only [Pi.smul_apply, smul_eq_mul, aux_sym_2191.α, AuxNs5459.aux_sym_1914, Fin.sum_univ_one]
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [hα] at this
    nlinarith [sq_nonneg (‖h x‖ - 1), norm_nonneg (h x)]
  set G : X → ℂ := fun x => f x * (MvPolynomial.eval (C.p x) C.Δ) ^ N * h x with hG
  have aux_sym_3024 := L.aux_sym_11016 1 X C hC
  have h_step_38076 : C.aux_sym_8435 G := by
    have h_step_39816 : C.aux_sym_8435 fun x => MvPolynomial.eval (C.p x) C.Δ := (aux_sym_3024.1 C.Δ).1
    intro O τ hτ
    exact ((hf.1 O τ hτ).mul ((h_step_39816 O τ hτ).pow N)).mul (h_step_52819 O τ hτ)
  have h_step_25959 : ∀ i, Tendsto (G ∘ σ i) (𝓝[≠] 0) (𝓝 0) := by
    intro i
    have hsle : (ν i).natAbs ≤ h_step_38305 :=
      Finset.single_le_sum (f := fun i => (ν i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have hν : -((ν i).natAbs : ℤ) ≤ ν i := by
      rw [Int.natCast_natAbs]
      exact neg_abs_le _
    have h_step_6254 : ((ν i).natAbs : ℤ) ≤ h_step_38305 := by exact_mod_cast hsle
    have he : 1 ≤ (e i : ℤ) := by exact_mod_cast (hE.2.2.1 i).1
    cases aux_sym_6026 : β i with
    | none =>
      obtain ⟨K', hK'⟩ := mvpoly_complex_le_lem_15 (N := N) hE hf h_step_21529 i aux_sym_6026
      refine tendsto_nhds_ne_of_complex_lem ?_ hK'
      have aux_sym_8200 : ((h_step_38305 : ℤ) + 1) ≤ ((h_step_38305 : ℤ) + 1) * e i := by nlinarith
      have : ν i - (-((2 * c + D * N + h_step_38305 + 1 : ℕ) : ℤ)) * e i - e i * (D * N + 2 * c) =
          ν i + ((h_step_38305 : ℤ) + 1) * e i := by push_cast; ring
      rw [this]
      linarith
    | some b =>
      obtain ⟨K', hK'⟩ := mvpoly_complex_le_lem_20 (N := N) hE hf h_step_21529 i b aux_sym_6026
      refine tendsto_nhds_ne_of_complex_lem ?_ hK'
      linarith
  have h_step_44542 : (fun _ : Fin 1 => C.p x₀ 0) = C.p x₀ :=
    funext fun j => by rw [Fin.fin_one_eq_zero j]
  have aux_sym_5102 : MvPolynomial.eval (fun _ => C.p x₀ 0) C.Δ ≠ 0 := by
    rw [h_step_44542]; exact hC.2.1 x₀ hx₀
  have aux_sym_6778 := sum_eq_zero_of_mvpoly_complex_lem L hC hE h_step_38076 h_step_25959 (C.p x₀ 0) aux_sym_5102
  rw [h_step_44542] at aux_sym_6778
  have hfin := hC.2.2.2 (C.p x₀)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at aux_sym_6778
  have hmem : x₀ ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hx₀, rfl⟩
  rw [Finset.sum_eq_single x₀ (fun x hx aux_sym_8036 => by
    rw [Set.Finite.mem_toFinset] at hx
    simp [hG, h0 x hx aux_sym_8036]) (fun h => absurd hmem h)] at aux_sym_6778
  simp only [hG, h1, mul_one] at aux_sym_6778
  have aux_sym_8036 : (MvPolynomial.eval (C.p x₀) C.Δ) ^ N ≠ 0 := pow_ne_zero _ (hC.2.1 x₀ hx₀)
  simpa [aux_sym_8036] using aux_sym_6778

theorem mem_of_complex_norm_lem_8 {ρ : ℝ} {n : ℕ} (hn : 0 < n) {z : ℂ} (h_step_18726 : z ≠ 0) (hz : ‖z‖ < min 1 ρ) :
    z ∈ complexNormDef_42 n ρ :=
  ⟨h_step_18726, (pow_le_of_le_one (norm_nonneg _) (hz.le.trans (min_le_left _ _)) hn.ne').trans_lt
    (hz.trans_le (min_le_right _ _))⟩

theorem complex_subset_lem_7 (hE : C.mvpolyComplexContinuousDef β e σ r) (i : Fin k) :
    sphere (0 : ℂ) (min (1 / 2) (r / 2)) ⊆ complexNormDef_42 (e i) r := by
  have hr := hE.1
  have he := (hE.2.2.1 i).1
  intro z hz
  have hz' : ‖z‖ = min (1 / 2) (r / 2) := by simpa using hz
  have hpos : 0 < min (1 / 2 : ℝ) (r / 2) := lt_min (by norm_num) (by linarith)
  refine mem_of_complex_norm_lem_8 he (by rintro rfl; simp at hz'; linarith) ?_
  rw [hz']
  exact lt_min ((min_le_left _ _).trans_lt (by norm_num))
    ((min_le_right _ _).trans_lt (by linarith))

theorem complex_continuous_lem_25 (L : AuxNs263) (hC : C.mvpolyEvalDef_9) (hE : C.mvpolyComplexContinuousDef β e σ r) {f : X → ℂ} (hf : C.aux_sym_8435 f)
    (i : Fin k) (μ : ℤ) (j : ℕ) :
    ContinuousOn (fun z : ℂ => (z - 0)⁻¹ ^ j • (z - 0)⁻¹ • (z ^ (-μ) * f (σ i z)))
      (sphere 0 (min (1 / 2) (r / 2))) := by
  have hsub := complex_subset_lem_7 hE i
  have aux_sym_8036 : ∀ z ∈ sphere (0 : ℂ) (min (1 / 2) (r / 2)), z ≠ 0 := fun z hz => (hsub hz).1
  have h1 : ContinuousOn (fun z : ℂ => (z - 0)⁻¹) (sphere 0 (min (1 / 2) (r / 2))) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => by simpa using aux_sym_8036 z hz)
  have h2 : ContinuousOn (fun z : ℂ => z ^ (-μ)) (sphere 0 (min (1 / 2) (r / 2))) :=
    continuousOn_id.zpow₀ _ (fun z hz => Or.inl (aux_sym_8036 z hz))
  have h3 : ContinuousOn (f ∘ σ i) (sphere 0 (min (1 / 2) (r / 2))) :=
    ((L.fld_1389 X C k β e σ r hC hE).1 f i hf).continuousOn.mono hsub
  exact (h1.pow j).smul (h1.smul (h2.mul h3))

theorem of_complex_lem_693 (L : AuxNs263) (hC : C.mvpolyEvalDef_9) (hE : C.mvpolyComplexContinuousDef β e σ r) {f : X → ℂ} (hf : C.aux_sym_8435 f)
    (i : Fin k) (μ : ℤ) (hμ : complexEventuallyNhdsDef_3 (f ∘ σ i) μ)
    (h0 : ∀ j < e i, (∮ z in C(0, min (1 / 2) (r / 2)),
      (z - 0)⁻¹ ^ j • (z - 0)⁻¹ • (z ^ (-μ) * f (σ i z))) = 0) :
    complexEventuallyNhdsDef_3 (f ∘ σ i) (μ + e i) := by
  have hr := hE.1
  have he := (hE.2.2.1 i).1
  have h_step_22640 : 0 < min (1 / 2 : ℝ) (r / 2) := lt_min (by norm_num) (by linarith)
  have h_step_49983 : min (1 / 2 : ℝ) (r / 2) < min 1 r :=
    lt_min ((min_le_left _ _).trans_lt (by norm_num)) ((min_le_right _ _).trans_lt (by linarith))
  have h_step_12408 : 0 < min 1 r := h_step_22640.trans h_step_49983
  have hdiff := (L.fld_1389 X C k β e σ r hC hE).1 f i hf
  set g : ℂ → ℂ := fun z => z ^ (-μ) * f (σ i z) with hg
  have hsub : ball (0 : ℂ) (min 1 r) \ {0} ⊆ complexNormDef_42 (e i) r := fun z hz =>
    mem_of_complex_norm_lem_8 he hz.2 (mem_ball_zero_iff.1 hz.1)
  have hgd : DifferentiableOn ℂ g (ball 0 (min 1 r) \ {0}) := by
    intro z hz
    exact ((differentiableAt_zpow.2 (Or.inl hz.2)).differentiableWithinAt).mul
      ((hdiff z (hsub hz)).mono hsub)
  obtain ⟨c, hc⟩ := hμ
  have aux_sym_7917 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖g s‖ ≤ c := by
    filter_upwards [hc, self_mem_nhdsWithin] with s hs hs0
    have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
    calc ‖g s‖ = ‖s‖ ^ (-μ) * ‖f (σ i s)‖ := by simp [hg, norm_zpow]
      _ ≤ ‖s‖ ^ (-μ) * (c * ‖s‖ ^ μ) := mul_le_mul_of_nonneg_left hs (zpow_nonneg hpos.le _)
      _ = c := by
        rw [zpow_neg, mul_comm c, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hpos.ne'), one_mul]
  obtain ⟨δ, hδ, h_step_896⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 aux_sym_7917)
  set δ' := min δ (min 1 r)
  have aux_sym_5513 : 0 < δ' := lt_min hδ h_step_12408
  have aux_sym_9549 := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds (0 : ℂ) aux_sym_5513)
    (hgd.mono (sdiff_subset_sdiff_left (ball_subset_ball (min_le_right _ _))))
    ⟨c, by
      rintro _ ⟨z, hz, rfl⟩
      exact h_step_896 (by
        rw [dist_zero_right]
        exact (mem_ball_zero_iff.1 hz.1).trans_le (min_le_left _ _)) hz.2⟩
  set G := Function.update g 0 (limUnder (𝓝[{(0 : ℂ)}ᶜ] 0) g) with hG
  have h_step_2695 : ∀ z, z ≠ 0 → G z = g z := fun z hz => Function.update_of_ne hz _ _
  have h_step_43943 : DifferentiableOn ℂ G (closedBall 0 (min (1 / 2) (r / 2))) := by
    intro z hz
    have h_step_27280 : z ∈ ball (0 : ℂ) (min 1 r) :=
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt h_step_49983)
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases h_step_18726 : z = 0
    · subst h_step_18726
      exact aux_sym_9549.differentiableAt (ball_mem_nhds _ aux_sym_5513)
    · have hopen : IsOpen (ball (0 : ℂ) (min 1 r) \ {0}) := isOpen_ball.sdiff isClosed_singleton
      have hat := hgd.differentiableAt (hopen.mem_nhds ⟨h_step_27280, h_step_18726⟩)
      refine hat.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds h_step_18726] with y hy
      exact h_step_2695 y hy
  have hps := h_step_43943.hasFPowerSeriesOnBall (R := ⟨min (1 / 2) (r / 2), h_step_22640.le⟩) h_step_22640
  have h_step_36023 : ∀ n < e i, cauchyPowerSeries G 0 (min (1 / 2) (r / 2)) n = 0 := by
    intro n hn
    have hI : (∮ z in C(0, min (1 / 2) (r / 2)), (z - 0)⁻¹ ^ n • (z - 0)⁻¹ • G z) = 0 := by
      refine (circleIntegral.integral_congr h_step_22640.le fun z hz => ?_).trans (h0 n hn)
      have h_step_18726 : z ≠ 0 := by
        rintro rfl
        simp at hz
        linarith
      simp only [h_step_2695 z h_step_18726, hg]
    simp only [cauchyPowerSeries, hI, smul_zero]
    ext
    simp
  have h_step_23778 : HasFPowerSeriesAt G (cauchyPowerSeries G 0 (min (1 / 2) (r / 2))) 0 :=
    hps.hasFPowerSeriesAt
  have aux_sym_11019 : ∀ y, (cauchyPowerSeries G 0 (min (1 / 2) (r / 2))).partialSum (e i) y = 0 := by
    intro y
    simp only [FormalMultilinearSeries.partialSum]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [h_step_36023 n (Finset.mem_range.1 hn)]
    rfl
  obtain ⟨K, hK⟩ := (h_step_23778.isBigO_sub_partialSum_pow (e i)).bound
  refine ⟨K, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin] with s hs hs0
  have h_step_52723 : s ≠ 0 := hs0
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 h_step_52723
  simp only [aux_sym_11019, sub_zero, zero_add, norm_pow, norm_norm] at hs
  rw [h_step_2695 s h_step_52723] at hs
  have aux_sym_6822 : f (σ i s) = s ^ μ * g s := by
    simp only [hg]
    rw [← mul_assoc, ← zpow_add₀ h_step_52723, add_neg_cancel, zpow_zero, one_mul]
  calc ‖(f ∘ σ i) s‖ = ‖s‖ ^ μ * ‖g s‖ := by
        rw [Function.comp_apply, aux_sym_6822, norm_mul, norm_zpow]
    _ ≤ ‖s‖ ^ μ * (K * ‖s‖ ^ e i) := mul_le_mul_of_nonneg_left hs (zpow_nonneg hpos.le _)
    _ = K * ‖s‖ ^ (μ + e i) := by
        rw [zpow_add₀ hpos.ne', zpow_natCast]
        ring

theorem linear_map_complex_eq_zero_lem_2 (L : AuxNs263) (hC : C.mvpolyEvalDef_9) (hE : C.mvpolyComplexContinuousDef β e σ r) (m : ℤ) :
    ∃ aux_sym_8736 : aux_sym_8223 C β e σ ν (m + 1) →ₗ[ℂ] ((Σ i : {i : Fin k // β i = none}, Fin (e i.1)) → ℂ),
      ∀ f, aux_sym_8736 f = 0 → (f : X → ℂ) ∈ aux_sym_8223 C β e σ ν m := by
  have h_step_22640 : (0 : ℝ) ≤ min (1 / 2) (r / 2) := le_min (by norm_num) (by linarith [hE.1])
  let μ : Fin k → ℤ := fun i => ν i - (m + 1) * e i
  have hint : ∀ f : X → ℂ, C.aux_sym_8435 f → ∀ i j, CircleIntegrable
      (fun z : ℂ => (z - 0)⁻¹ ^ j • (z - 0)⁻¹ • (z ^ (-μ i) * f (σ i z))) 0 (min (1 / 2) (r / 2)) :=
    fun f hf i j => (complex_continuous_lem_25 L hC hE hf i _ j).circleIntegrable h_step_22640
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
    have hf' : (f : X → ℂ) ∈ complexOptionDef_12 C β e σ ν (m + 1) := f.2
    refine ⟨hf'.1, hf'.2.1, fun i => ?_⟩
    have hfi := hf'.2.2 i
    cases hi : β i with
    | some b => simpa [hi] using hfi
    | none =>
      rw [hi] at hfi
      have := of_complex_lem_693 L hC hE hf'.1 i (μ i) (by simpa using hfi)
        (fun j hj => congrFun hf ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
      simp only [Option.elim]
      convert this using 2
      simp only [μ]
      ring

theorem card_eq_lem_201 (L : AuxNs263) (hC : C.mvpolyEvalDef_9) (hE : C.mvpolyComplexContinuousDef β e σ r) :
    Fintype.card (Σ i : {i : Fin k // β i = none}, Fin (e i.1)) = C.aux_sym_377 := by
  classical
  have h := (L.fld_1389 X C k β e σ r hC hE).2.2.2.2.2.1 none (fun c hc => by simp at hc)
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← h]
  exact (Finset.sum_subtype _ (by simp) _).symm

theorem mvpoly_complex_lem_30 (b : ℂ) (Q : MvPolynomial (Fin 1) ℂ) :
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

theorem mvpoly_complex_le_lem_22 (b : ℂ) (Q : MvPolynomial (Fin 1) ℂ)
    (hb : MvPolynomial.eval (fun _ => b) Q = 0) (e : ℕ) (he : 0 < e) :
    ∃ A > 0, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖MvPolynomial.eval (fun _ => b + s ^ e) Q‖ ≤ A * ‖s‖ := by
  obtain ⟨A, hA, h_step_4910⟩ := ((mvpoly_complex_lem_30 b Q).differentiableAt (x := 0)).isBigO_sub.exists_pos
  have ht : Tendsto (fun s : ℂ => s ^ e) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℂ => s ^ e) (𝓝 0) (𝓝 (0 ^ e)) := (continuous_pow e).tendsto 0
    rw [zero_pow he.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := (h_step_4910.comp_tendsto ht).bound
  refine ⟨A, hA, ?_⟩
  filter_upwards [h2, complex_eventually_le_lem_2] with s hs hs1
  simp only [Function.comp, add_zero, hb, sub_zero] at hs
  calc ‖MvPolynomial.eval (fun _ => b + s ^ e) Q‖ ≤ A * ‖s ^ e‖ := hs
    _ ≤ A * ‖s‖ := by
      gcongr
      rw [norm_pow]
      exact pow_le_of_le_one (norm_nonneg _) hs1 he.ne'

theorem exists_of_complex_lem_20 {F : ℂ → ℂ} (hF : MeromorphicAt F 0) : ∃ n : ℕ, complexEventuallyNhdsDef_3 F (-(n : ℤ)) := by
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

theorem complex_eventually_ne_lem_5 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ complexNormDef_42 e r := by
  have hc : Tendsto (fun s : ℂ => ‖s‖ ^ e) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ ^ e)) :=
    ((continuous_norm.pow e).tendsto 0)
  rw [norm_zero, zero_pow he.ne'] at hc
  filter_upwards [nhdsWithin_le_nhds (hc.eventually (eventually_lt_nhds hr)), self_mem_nhdsWithin]
    with s hs hs0
  exact ⟨hs0, hs⟩

theorem aux_eq_zero_lem_743 (L : AuxNs263) (S : AuxNs308) (hC : C.mvpolyEvalDef_9) (hE : C.mvpolyComplexContinuousDef β e σ r)
    (x₀ : X) (hx₀ : x₀ ∈ C.Ω) : ∃ m g, g ∈ aux_sym_8223 C β e σ ν m ∧ g x₀ = 1 ∧
      ∀ x ∈ C.aux_sym_124 (C.p x₀), x ≠ x₀ → g x = 0 := by
  classical
  obtain ⟨c, hc⟩ := S 1 X C hC
  obtain ⟨h, hh, h_step_37370, h_step_48903⟩ := hc x₀ hx₀
  obtain ⟨hQ, h_step_35653, -, -, -, -, hα, -⟩ := L.aux_sym_11016 1 X C hC
  have h_step_6903 : C.AuxNs627 ((c : ℝ) • C.α) := Submodule.smul_mem _ _ (Submodule.subset_span hα)
  have h_step_8225 : C.AuxNs3221 h := ((L.fld_1041 1 X C hC).2 _ h_step_6903).2.2.1 h (Or.inr hh)
  set D : X → ℂ := fun x => MvPolynomial.eval (C.p x) C.Δ with hD
  set N : ℕ := ∑ i, (ν i).toNat with hN
  have h_step_14703 : ∀ i, ν i ≤ N := by
    intro i
    refine (Int.self_le_toNat _).trans ?_
    rw [hN]
    push_cast
    exact Finset.single_le_sum (f := fun i => ((ν i).toNat : ℤ)) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  set F : X → ℂ := fun x => D x ^ N * h x with hF
  have h_step_18599 : C.AuxNs3221 F := by
    have h2 := (h_step_35653 _ _ (hQ (C.Δ ^ N)) h_step_8225).2
    convert h2 using 1
    ext x
    simp [F, D, map_pow]
  have hD0 : D x₀ ≠ 0 := hC.2.1 x₀ hx₀
  have h_step_13132 := L.fld_1389 X C k β e σ r hC hE
  have h_step_1363 : ∀ i, MeromorphicAt (F ∘ σ i) 0 := (h_step_13132.2.1 F h_step_18599.1).1 h_step_18599
  choose n hn using fun i => exists_of_complex_lem_20 (h_step_1363 i)
  refine ⟨∑ i, (((ν i).toNat + n i : ℕ) : ℤ), (D x₀ ^ N)⁻¹ • F,
    ⟨of_complex_lem_453 _ h_step_18599.1, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    simp [F, hh.2.1 x hx]
  · intro i
    show complexEventuallyNhdsDef_3 ((D x₀ ^ N)⁻¹ • (F ∘ σ i)) _
    refine of_complex_lem_263 _ ?_
    obtain ⟨he, hβ, -, hσ⟩ := hE.2.2.1 i
    cases hb : β i with
    | none =>
      simp only [Option.elim]
      refine of_complex_lem_821 (hn i) ?_
      set M : ℤ := ∑ j, (((ν j).toNat + n j : ℕ) : ℤ) with h_step_20107
      have hm : (((ν i).toNat + n i : ℕ) : ℤ) ≤ M :=
        Finset.single_le_sum (f := fun j => (((ν j).toNat + n j : ℕ) : ℤ))
          (fun _ _ => by positivity) (Finset.mem_univ i)
      have hm0 : (0 : ℤ) ≤ M := Finset.sum_nonneg fun _ _ => by positivity
      have he1 : (1 : ℤ) ≤ e i := by exact_mod_cast he
      have hν := Int.self_le_toNat (ν i)
      have hcast : (((ν i).toNat + n i : ℕ) : ℤ) = ((ν i).toNat : ℤ) + (n i : ℤ) := by
        push_cast; ring
      have aux_sym_8200 := mul_le_mul_of_nonneg_left he1 hm0
      linarith
    | some b =>
      simp only [Option.elim, sub_zero]
      refine of_complex_lem_821 ?_ (h_step_14703 i)
      have h_step_32751 : MvPolynomial.eval (fun _ => b) C.Δ = 0 := hβ b hb
      obtain ⟨A, hA, h_step_51502⟩ := mvpoly_complex_le_lem_22 b C.Δ h_step_32751 (e i) he
      obtain ⟨K, hK⟩ := hh.2.2
      set B : ℝ := max K 0 * Real.exp (c * Real.log (1 + (‖b‖ + 1) ^ 2)) with hB
      refine ⟨A ^ N * (1 + B), ?_⟩
      filter_upwards [h_step_51502, complex_eventually_ne_lem_5 he hE.1, complex_eventually_le_lem_2] with s hs1 aux_sym_4074 h_step_49251
      obtain ⟨h_step_54887, hp⟩ := hσ s aux_sym_4074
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
            exact pow_le_one₀ (norm_nonneg _) h_step_49251
      have h_step_10758 : C.α (σ i s) ≤ Real.log (1 + (‖b‖ + 1) ^ 2) := by
        simp only [aux_sym_2191.α, AuxNs5459.aux_sym_1914, Fin.sum_univ_one]
        apply Real.log_le_log (by positivity)
        gcongr
      have h_step_269 : ‖h (σ i s)‖ ^ 2 ≤ B := by
        refine (hK _ h_step_54887).trans ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        calc K * Real.exp (c * C.α (σ i s)) ≤ max K 0 * Real.exp (c * C.α (σ i s)) := by
              gcongr; exact le_max_left _ _
          _ ≤ B := by
              rw [hB]
              gcongr
      have h_step_23650 : ‖h (σ i s)‖ ≤ 1 + B := by
        nlinarith [norm_nonneg (h (σ i s)), sq_nonneg (‖h (σ i s)‖ - 1)]
      simp only [Function.comp, F, norm_mul, norm_pow, zpow_natCast]
      rw [hDs]
      calc ‖MvPolynomial.eval (fun _ => b + s ^ e i) C.Δ‖ ^ N * ‖h (σ i s)‖
          ≤ (A * ‖s‖) ^ N * (1 + B) := by
            gcongr
          _ = A ^ N * (1 + B) * ‖s‖ ^ N := by ring
  · simp [F, h_step_37370, hD0]
  · intro x hx aux_sym_8036
    simp [F, h_step_48903 x hx aux_sym_8036]

theorem complex_nhds_ne_lem_4 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    complexNormDef_42 e r ∈ 𝓝[≠] (0 : ℂ) := by
  have hc : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r := by
    have h0 : ‖(0 : ℂ)‖ ^ e < r := by simpa [zero_pow he.ne'] using hr
    exact (continuous_norm.pow e).continuousAt.eventually_lt continuousAt_const h0
  filter_upwards [nhdsWithin_le_nhds hc, self_mem_nhdsWithin] with s h1 h2
  exact ⟨h2, h1⟩

theorem of_complex_eventually_lem_5 {F G : ℂ → ℂ} {a b : ℤ} (K : ℝ) (hF : complexEventuallyNhdsDef_3 F a)
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖G s‖ ≤ K * ‖F s‖ * ‖s‖ ^ (b - a)) : complexEventuallyNhdsDef_3 G b := by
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

theorem eq_of_mvpoly_complex_lem_7 (hC : C.mvpolyEvalDef_9) (hE : C.mvpolyComplexContinuousDef β e σ r) {z : ℂ}
    (hz : MvPolynomial.eval (fun _ => z) C.Δ = 0) {f : X → ℂ} {m : ℤ} (hf : f ∈ aux_sym_8223 C β e σ ν m)
    (h : ∀ i, β i = some z → complexEventuallyNhdsDef_3 (f ∘ σ i) (ν i + e i)) :
    ∃ g ∈ aux_sym_8223 C β e σ ν m, ∀ x, f x = (C.p x 0 - z) * g x := by
  have aux_sym_8036 : ∀ x ∈ C.Ω, C.p x 0 - z ≠ 0 := by
    intro x hx h0
    apply hC.2.1 x hx
    have : C.p x = fun _ => z := by
      funext j; rw [Subsingleton.elim j 0]; exact sub_eq_zero.1 h0
    rw [this]; exact hz
  refine ⟨fun x => f x / (C.p x 0 - z), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro O τ hτ
    have h0 : Differentiable ℂ (fun ξ : AuxStruct22 1 => ξ 0) := by
      have := differentiable_pi.1 (differentiable_id (𝕜 := ℂ) (E := AuxStruct22 1)) 0
      simpa using this
    have aux_sym_8385 : DifferentiableOn ℂ (fun ξ : AuxStruct22 1 => ξ 0 - z) O :=
      (h0.sub_const z).differentiableOn
    have hd : DifferentiableOn ℂ (fun ξ : AuxStruct22 1 => f (τ ξ) * (ξ 0 - z)⁻¹) O := by
      refine (hf.1 O τ hτ).mul (aux_sym_8385.inv ?_)
      intro ξ hξ
      obtain ⟨h1, h2⟩ := hτ.2.2 ξ hξ
      have := aux_sym_8036 _ h1
      rwa [h2] at this
    refine hd.congr fun ξ hξ => ?_
    obtain ⟨-, h2⟩ := hτ.2.2 ξ hξ
    simp only [Function.comp, h2, div_eq_mul_inv]
  · intro x hx; simp [hf.2.1 x hx]
  · intro i
    obtain ⟨he, -, -, hσ⟩ := hE.2.2.1 i
    have aux_sym_398 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = complexOptionDef_17 (β i) (e i) s :=
      Filter.mem_of_superset (complex_nhds_ne_lem_4 he hE.1) fun s hs => hσ s hs
    have hfi := hf.2.2 i
    cases hb : β i with
    | none =>
      rw [hb] at hfi aux_sym_398
      simp only [Option.elim] at hfi ⊢
      have hδ : (0 : ℝ) < 1 / (‖z‖ + 1) := by positivity
      refine of_complex_eventually_lem_5 1 hfi ?_
      filter_upwards [aux_sym_398, complex_eventually_le_lem_2, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with s h1 h2 h3 h4
      simp only [sub_self, zpow_zero, mul_one, one_mul, Function.comp, h1.2, complexOptionDef_17,
        Option.elim]
      have hs0 : 0 < ‖s‖ := norm_pos_iff.2 h3
      have h_step_6129 : ‖s‖ < 1 / (‖z‖ + 1) := by simpa using h4
      have hle : ‖s‖ ^ e i ≤ 1 / (‖z‖ + 1) :=
        (pow_le_of_le_one hs0.le h2 he.ne').trans h_step_6129.le
      have hinv := one_div_le_one_div_of_le (pow_pos hs0 (e i)) hle
      simp only [one_div, inv_inv] at hinv
      have hden : 1 ≤ ‖(s ^ e i)⁻¹ - z‖ := by
        have := norm_sub_norm_le (s ^ e i)⁻¹ z
        rw [norm_inv, norm_pow] at this
        linarith
      rw [norm_div]
      exact div_le_self (norm_nonneg _) hden
    | some b =>
      rw [hb] at hfi aux_sym_398
      simp only [Option.elim, sub_zero] at hfi ⊢
      by_cases hbz : b = z
      · subst hbz
        refine of_complex_eventually_lem_5 1 (h i hb) ?_
        filter_upwards [aux_sym_398, self_mem_nhdsWithin] with s h1 h3
        have hs0 : 0 < ‖s‖ := norm_pos_iff.2 h3
        have hq : ν i - (ν i + (e i : ℤ)) = -(e i : ℤ) := by ring
        simp only [Function.comp, h1.2, complexOptionDef_17, Option.elim, add_sub_cancel_left, hq,
          zpow_neg, zpow_natCast, norm_div, norm_pow, one_mul]
        rw [div_eq_mul_inv]
      · have h_step_54882 : 0 < ‖b - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hbz)
        have hδ : (0 : ℝ) < ‖b - z‖ / 2 := by positivity
        refine of_complex_eventually_lem_5 (2 / ‖b - z‖) hfi ?_
        filter_upwards [aux_sym_398, complex_eventually_le_lem_2, self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with s h1 h2 h3 h4
        simp only [sub_self, zpow_zero, mul_one, Function.comp, h1.2, complexOptionDef_17, Option.elim]
        have hs0 : 0 < ‖s‖ := norm_pos_iff.2 h3
        have h_step_6129 : ‖s‖ < ‖b - z‖ / 2 := by simpa using h4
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
      rw [mul_div_cancel₀ _ (aux_sym_8036 x hx)]
    · simp [hf.2.1 x hx]

theorem mem_of_complex_lem_61 (hE : C.mvpolyComplexContinuousDef β e σ r) {f : X → ℂ} {W : ℤ} (hf : f ∈ aux_sym_8223 C β e σ ν W)
    (h : ∀ i, β i = none → complexEventuallyNhdsDef_3 (fun s => s ^ (W * e i) * f (σ i s)) (ν i + e i)) :
    f ∈ aux_sym_8223 C β e σ ν (W - 1) := by
  refine ⟨hf.1, hf.2.1, fun i => ?_⟩
  cases hb : β i with
  | none =>
    have h1 := of_complex_lem_154 (complex_lem_249 (-(W * e i))) (h i hb)
    simp only [Option.elim]
    rw [show ν i - (W - 1) * (e i : ℤ) = -(W * e i) + (ν i + e i) by ring]
    refine of_complex_eventually_lem_9 h1 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Pi.mul_apply, Function.comp_apply, zpow_neg]
    rw [← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hs), one_mul]
  | some b =>
    have h1 := hf.2.2 i
    simp only [hb, Option.elim] at h1 ⊢
    exact h1

theorem complex_eventually_ne_lem_6 (hE : C.mvpolyComplexContinuousDef β e σ r) {aux_sym_2730 : ℕ} (c : Fin aux_sym_2730 → ℂ) (b : Fin aux_sym_2730 → X → ℂ)
    (w : Fin aux_sym_2730 → ℤ) (W : ℤ) (hW : ∀ a, c a ≠ 0 → w a ≤ W) (i : Fin k) (hi : β i = none) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), (∑ a, c a • fun s => s ^ (w a * e i) * b a (σ i s)) s =
      s ^ (W * e i) * (∑ a, c a • ((fun x => C.p x 0) ^ (W - w a).toNat * b a)) (σ i s) := by
  filter_upwards [complex_eventually_ne_zero_lem_2 hE i] with s hs
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.pow_apply, hs.2.2,
    hi, complexOptionDef_17, Option.elim, Finset.mul_sum]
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

theorem mvpoly_eval_ne_zero_lem_6 (hC : C.mvpolyEvalDef_9) : ∃ ξ : AuxStruct22 1, MvPolynomial.eval ξ C.Δ ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hC.1 (MvPolynomial.funext fun x => by simp [h x])

def submoduleComplexOptionDef (C : aux_sym_2191 X 1) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X)
    (ν : Fin k → ℤ) : Submodule ℂ (X → ℂ) := ⨆ m : ℤ, aux_sym_8223 C β e σ ν m

theorem iff_of_complex_lem_5 {f : X → ℂ} : f ∈ submoduleComplexOptionDef C β e σ ν ↔ ∃ m, f ∈ aux_sym_8223 C β e σ ν m :=
  Submodule.mem_iSup_of_directed _ mono_of_complex_option_lem.directed_le

theorem aux_le_lem_5030 (m : ℤ) : aux_sym_8223 C β e σ ν m ≤ submoduleComplexOptionDef C β e σ ν := le_iSup (aux_sym_8223 C β e σ ν) m

def Top (hE : C.mvpolyComplexContinuousDef β e σ r) : Module.End ℂ (submoduleComplexOptionDef C β e σ ν) where
  toFun f := ⟨(fun x => C.p x 0) * (f : X → ℂ), by
    obtain ⟨m, hm⟩ := iff_of_complex_lem_5.1 f.2
    exact iff_of_complex_lem_5.2 ⟨m + 1, mem_of_complex_lem_43 hE hm⟩⟩
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp; ring

theorem complex_eq_lem_589 (hE : C.mvpolyComplexContinuousDef β e σ r) (n : ℕ) (f : submoduleComplexOptionDef C β e σ ν) :
    (((Top hE ^ n) f : submoduleComplexOptionDef C β e σ ν) : X → ℂ) = (fun x => C.p x 0 ^ n) * (f : X → ℂ) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    ext x
    have h1 := congrFun ih x
    simp only [Pi.mul_apply] at h1
    change C.p x 0 * _ = _
    rw [h1]; simp only [Pi.mul_apply]; ring

theorem poly_complex_lem (hE : C.mvpolyComplexContinuousDef β e σ r) (P : Polynomial ℂ) (f : submoduleComplexOptionDef C β e σ ν) :
    ((Polynomial.aeval (Top hE) P f : submoduleComplexOptionDef C β e σ ν) : X → ℂ) =
      (fun x => P.eval (C.p x 0)) * (f : X → ℂ) := by
  ext x
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Submodule.coe_sum,
    Finset.sum_apply, Pi.mul_apply, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, complex_eq_lem_589, Pi.mul_apply, smul_eq_mul]
  ring

end AuxStruct92

section aux_sym_9507
variable {M : Type} [AddCommGroup M] [Module ℂ M] (T : Module.End ℂ M) {aux_sym_2730 : ℕ} (b : Fin aux_sym_2730 → M)
  (w : Fin aux_sym_2730 → ℤ)

theorem eq_zero_of_poly_lin_indep_lem (hli : LinearIndependent ℂ (fun z : Fin aux_sym_2730 × ℕ => (T ^ z.2) (b z.1)))
    (Q : Fin aux_sym_2730 → Polynomial ℂ) (h : ∑ a, Polynomial.aeval T (Q a) (b a) = 0) : ∀ a, Q a = 0 := by
  classical
  set N := Finset.univ.sup (fun a => (Q a).natDegree) + 1 with hN
  have aux_sym_8921 : ∀ a, (Q a).natDegree < N := fun a =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun a => (Q a).natDegree) (Finset.mem_univ a))
  have aux_sym_4200 : ∀ a, Polynomial.aeval T (Q a) (b a) =
      ∑ j ∈ Finset.range N, (Q a).coeff j • (T ^ j) (b a) := by
    intro a
    rw [Polynomial.aeval_eq_sum_range' (aux_sym_8921 a), LinearMap.sum_apply]
    rfl
  have h' : ∑ z ∈ Finset.univ ×ˢ Finset.range N,
      (Q z.1).coeff z.2 • (T ^ z.2) (b z.1) = 0 := by
    rw [Finset.sum_product, ← h]
    exact Finset.sum_congr rfl fun a _ => (aux_sym_4200 a).symm
  have hz := linearIndependent_iff'.1 hli _ (fun z => (Q z.1).coeff z.2) h'
  intro a
  ext j
  rw [Polynomial.coeff_zero]
  by_cases hj : j < N
  · exact hz (a, j) (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (aux_sym_8921 a) (not_lt.1 hj))

theorem poly_complex_eq_zero_of_submodule_lem (F : ℤ → Submodule ℂ M)
    (h_step_26873 : ∀ m, F m = Submodule.span ℂ
      {f | ∃ (i : Fin aux_sym_2730) (j : ℕ), w i + j ≤ m ∧ f = (T ^ j) (b i)})
    (m : ℤ) (g : M) (hg : g ∈ F m) : ∃ P : Fin aux_sym_2730 → Polynomial ℂ,
      g = ∑ a, Polynomial.aeval T (P a) (b a) ∧ ∀ a (j : ℕ), m < w a + j → (P a).coeff j = 0 := by
  classical
  rw [h_step_26873 m] at hg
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

theorem finrank_submodule_le_of_lin_indep_lem_2 (hli : LinearIndependent ℂ (fun z : Fin aux_sym_2730 × ℕ => (T ^ z.2) (b z.1)))
    (m : ℤ) (hm : ∀ a, w a ≤ m + 1) :
    (Module.finrank ℂ (Submodule.span ℂ
      {f | ∃ (i : Fin aux_sym_2730) (j : ℕ), w i + j ≤ m ∧ f = (T ^ j) (b i)}) : ℤ) = ∑ a, (m - w a + 1) := by
  classical
  set B := ∑ a, (m - w a + 1).toNat
  set s : Finset (Fin aux_sym_2730 × ℕ) :=
    (Finset.univ ×ˢ Finset.range B).filter (fun z => w z.1 + z.2 ≤ m) with hs
  have hB : ∀ i, (m - w i + 1).toNat ≤ B := fun i =>
    Finset.single_le_sum (f := fun a => (m - w a + 1).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have h_step_10179 : {f | ∃ (i : Fin aux_sym_2730) (j : ℕ), w i + j ≤ m ∧ f = (T ^ j) (b i)} =
      Set.range (fun z : s => (T ^ z.1.2) (b z.1.1)) := by
    ext f
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      have h1 := hB i
      refine ⟨⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_range.2 (by omega)⟩, hij⟩⟩, rfl⟩
    · rintro ⟨⟨⟨i, j⟩, hz⟩, rfl⟩
      exact ⟨i, j, (Finset.mem_filter.1 hz).2, rfl⟩
  have h_step_21558 : LinearIndependent ℂ (fun z : s => (T ^ z.1.2) (b z.1.1)) :=
    hli.comp (fun z : s => z.1) Subtype.val_injective
  have aux_sym_8343 : ∀ a, (Finset.range B).filter (fun j : ℕ => w a + j ≤ m) =
      Finset.range (m - w a + 1).toNat := by
    intro a
    have h1 := hB a
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hcard : s.card = ∑ a, (m - w a + 1).toNat := by
    rw [hs, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_boole, aux_sym_8343 a, Finset.card_range]
    simp
  rw [h_step_10179, finrank_span_eq_card h_step_21558, Fintype.card_coe, hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := hm a
  omega

omit T b w in
theorem finrank_complex_le_of_submodule_lem_6 (F : ℤ → Submodule ℂ M) (hF : Monotone F) (m₀ : ℤ) (h0 : F m₀ = ⊥)
    (ι : Type) [Fintype ι] (hL : ∀ m, ∃ L : F (m + 1) →ₗ[ℂ] (ι → ℂ), ∀ f, L f = 0 → (f : M) ∈ F m) :
    ∀ m, (F m).FG ∧ Module.finrank ℂ (F (m + 1)) ≤ Module.finrank ℂ (F m) + Fintype.card ι := by
  have aux_sym_5024 : ∀ m, Module.Finite ℂ (F m) → Module.Finite ℂ (F (m + 1)) ∧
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
        exact (aux_sym_5024 n hn).1
  exact fun m => ⟨Module.Finite.iff_fg.1 (hfin m), (aux_sym_5024 m (hfin m)).2⟩

end aux_sym_9507

section AuxNs1830
variable {X : Type} [TopologicalSpace X] {C : aux_sym_2191 X 1} {k : ℕ} {β : Fin k → Option ℂ}
  {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ} {ν : Fin k → ℤ}

theorem mem_of_complex_lem_171 (hE : C.mvpolyComplexContinuousDef β e σ r) {f : X → ℂ} {m : ℤ} (hf : f ∈ aux_sym_8223 C β e σ ν m) (j : ℕ) :
    (fun x => C.p x 0) ^ j * f ∈ aux_sym_8223 C β e σ ν (m + j) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    have := mem_of_complex_lem_43 hE ih
    rw [show m + ((j + 1 : ℕ) : ℤ) = m + j + 1 by push_cast; ring, pow_succ', mul_assoc]
    exact this

theorem eq_zero_of_poly_lin_indep_lem_3 (hE : C.mvpolyComplexContinuousDef β e σ r) {aux_sym_2730 : ℕ} (b : Fin aux_sym_2730 → submoduleComplexOptionDef C β e σ ν)
    (hli : LinearIndependent ℂ (fun z : Fin aux_sym_2730 × ℕ => (Top hE ^ z.2) (b z.1)))
    (Q : Fin aux_sym_2730 → Polynomial ℂ)
    (h : ∑ a, (fun x => (Q a).eval (C.p x 0)) * ((b a : submoduleComplexOptionDef C β e σ ν) : X → ℂ) = 0) :
    ∀ a, Q a = 0 :=
  eq_zero_of_poly_lin_indep_lem (Top hE) b hli Q (by
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_zero]
    simpa only [poly_complex_lem] using h)

theorem poly_complex_eq_zero_of_submodule_lem_2 (hE : C.mvpolyComplexContinuousDef β e σ r) {aux_sym_2730 : ℕ} (b : Fin aux_sym_2730 → submoduleComplexOptionDef C β e σ ν) (w : Fin aux_sym_2730 → ℤ)
    (h_step_26873 : ∀ m, (aux_sym_8223 C β e σ ν m).comap (submoduleComplexOptionDef C β e σ ν).subtype = Submodule.span ℂ
      {f | ∃ (i : Fin aux_sym_2730) (j : ℕ), w i + j ≤ m ∧ f = (Top hE ^ j) (b i)})
    (m : ℤ) (g : X → ℂ) (hg : g ∈ aux_sym_8223 C β e σ ν m) : ∃ P : Fin aux_sym_2730 → Polynomial ℂ,
      g = ∑ a, (fun x => (P a).eval (C.p x 0)) * ((b a : submoduleComplexOptionDef C β e σ ν) : X → ℂ) ∧
      ∀ a (j : ℕ), m < w a + j → (P a).coeff j = 0 := by
  obtain ⟨P, hP, hc⟩ := poly_complex_eq_zero_of_submodule_lem (Top hE) b w _ h_step_26873 m ⟨g, aux_le_lem_5030 m hg⟩ hg
  refine ⟨P, ?_, hc⟩
  have := congrArg Subtype.val hP
  rw [Submodule.coe_sum] at this
  simpa only [poly_complex_lem] using this

end AuxNs1830

end AuxNs6082

open AuxNs6082 in
theorem AuxNs6082 : auxDef_5395 := by
  intro L S aux_sym_5883 X _ C k β e σ r ν hC hE
  classical
  let M := submoduleComplexOptionDef C β e σ ν
  let T : Module.End ℂ M := Top hE
  let F : ℤ → Submodule ℂ M := fun m => (aux_sym_8223 C β e σ ν m).comap M.subtype
  have h_step_51195 : Monotone F := fun m m' h => Submodule.comap_mono (mono_of_complex_option_lem h)
  have hiff : ∀ m (f : M), T f ∈ F (m + 1) ↔ f ∈ F m := by
    intro m f
    obtain ⟨m', hm'⟩ := iff_of_complex_lem_5.1 f.2
    exact ⟨fun h => mem_of_complex_lem_51 hE hm' h, fun h => mem_of_complex_lem_43 hE h⟩
  obtain ⟨m₀, hm₀⟩ := aux_eq_lem_16115 (ν := ν) L S hC hE
  have hbot : F m₀ = ⊥ := by
    ext f
    simp only [F, hm₀, Submodule.mem_comap, Submodule.mem_bot, Submodule.subtype_apply]
    exact ⟨fun h => Subtype.ext h, fun h => by simp [h]⟩
  have aux_sym_3246 : ∀ f : M, ∃ m, f ∈ F m := fun f => iff_of_complex_lem_5.1 f.2
  have h_step_835 := finrank_complex_le_of_submodule_lem_6 F h_step_51195 m₀ hbot (Σ i : {i : Fin k // β i = none}, Fin (e i.1))
    (fun m => by
      obtain ⟨aux_sym_8736, h_step_9496⟩ := linear_map_complex_eq_zero_lem_2 (ν := ν) L hC hE m
      exact ⟨aux_sym_8736 ∘ₗ (Submodule.comapSubtypeEquivOfLe (aux_le_lem_5030 (m + 1))).toLinearMap,
        fun f hf => h_step_9496 _ hf⟩)
  rw [card_eq_lem_201 L hC hE] at h_step_835
  obtain ⟨aux_sym_2730, b, w, hk, hbw, hli, h_step_26873⟩ := aux_sym_5883 M T F C.aux_sym_377 h_step_51195 hiff ⟨m₀, hbot⟩ aux_sym_3246 h_step_835
  obtain ⟨h_step_30717, h_step_17685⟩ := mvpoly_eval_ne_zero_lem_6 hC
  have hfin : ∀ ξ, Fintype (C.aux_sym_124 ξ) := fun ξ => (hC.2.2.2 ξ).fintype
  let Φ : ∀ ξ, (Fin aux_sym_2730 → ℂ) →ₗ[ℂ] (C.aux_sym_124 ξ → ℂ) := fun ξ =>
    { toFun := fun c x => ∑ a, c a * (b a : X → ℂ) x
      map_add' := fun c d => by ext x; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun t c => by ext x; simp [Finset.mul_sum, mul_assoc] }
  have hΦ : ∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 → Function.Surjective (Φ ξ) := by
    intro ξ hξ v
    have := hfin ξ
    have hδ : ∀ y : C.aux_sym_124 ξ, ∃ c : Fin aux_sym_2730 → ℂ, ∀ x : C.aux_sym_124 ξ,
        ∑ a, c a * (b a : X → ℂ) x = if x = y then 1 else 0 := by
      intro y
      have hy : C.p y.1 = ξ := Set.mem_singleton_iff.1 y.2.2
      obtain ⟨m, g, hg, hg1, hg0⟩ := aux_eq_zero_lem_743 (ν := ν) L S hC hE y.1 y.2.1
      obtain ⟨P, hP, -⟩ := poly_complex_eq_zero_of_submodule_lem_2 hE b w h_step_26873 m g hg
      refine ⟨fun a => (P a).eval (ξ 0), fun x => ?_⟩
      have hx := congrFun hP x.1
      have hpx : C.p x.1 0 = ξ 0 := by rw [Set.mem_singleton_iff.1 x.2.2]
      simp only [Finset.sum_apply, Pi.mul_apply, hpx] at hx
      rw [← hx]
      split_ifs with hxy
      · rw [hxy]; exact hg1
      · exact hg0 x.1 (by rw [hy]; exact x.2) (fun h => hxy (Subtype.ext h))
    choose h_step_24808 h_step_9115 using hδ
    refine ⟨∑ y, v y • h_step_24808 y, ?_⟩
    ext x
    change ∑ a, (∑ y, v y • h_step_24808 y) a * (b a : X → ℂ) x.1 = v x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, h_step_9115]
    simp
  have hcard : ∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 → ∀ _ : Fintype (C.aux_sym_124 ξ),
      Module.finrank ℂ (C.aux_sym_124 ξ → ℂ) = C.aux_sym_377 := by
    intro ξ hξ _
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (L.aux_sym_8886 1 X C hC).2.1 ξ hξ
  have h_step_3248 : aux_sym_2730 = C.aux_sym_377 := by
    apply le_antisymm hk
    have := hfin h_step_30717
    have := LinearMap.finrank_range_le (Φ h_step_30717)
    rw [LinearMap.range_eq_top.2 (hΦ h_step_30717 h_step_17685), finrank_top, hcard h_step_30717 h_step_17685 (hfin h_step_30717),
      Module.finrank_fin_fun] at this
    exact this
  subst h_step_3248
  refine ⟨fun a => (b a : X → ℂ), w, fun a => hbw a, ?_, fun c => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ a, w a ≤ N := ⟨(∑ a, |w a|).toNat, fun a =>
      le_trans (le_abs_self _) (le_trans (Finset.single_le_sum (f := fun a => |w a|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ a)) (Int.self_le_toNat _))⟩
    refine Filter.eventually_atTop.2 ⟨N, fun m hm => ?_⟩
    have h1 : dim (complexOptionDef_12 C β e σ ν (m : ℤ)) = Module.finrank ℂ (F m) := by
      unfold dim
      change Module.finrank ℂ (Submodule.span ℂ (aux_sym_8223 C β e σ ν m : Set (X → ℂ))) = _
      rw [Submodule.span_eq]
      exact (Submodule.comapSubtypeEquivOfLe (aux_le_lem_5030 (ν := ν) (m : ℤ))).finrank_eq.symm
    rw [h1, h_step_26873]
    refine finrank_submodule_le_of_lin_indep_lem_2 T b w hli m (fun a => ?_)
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
    have hfM : f ∈ submoduleComplexOptionDef C β e σ ν := by
      have := (∑ a, c a • b a).2
      simpa [f, Submodule.coe_sum] using this
    obtain ⟨m, hm⟩ := iff_of_complex_lem_5.1 hfM
    obtain ⟨g, hg, hfg⟩ := eq_of_mvpoly_complex_lem_7 hC hE hz hm (fun i hi => by
      have := hc i hi
      convert this using 1
      ext s
      simp [f, Finset.sum_apply])
    obtain ⟨P, hP, -⟩ := poly_complex_eq_zero_of_submodule_lem_2 hE b w h_step_26873 m g hg
    have key := eq_zero_of_poly_lin_indep_lem_3 hE b hli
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
    by_contra aux_sym_8036
    have hS : (Finset.univ.filter fun a => c a ≠ 0).Nonempty := by
      obtain ⟨a, ha⟩ := Function.ne_iff.1 aux_sym_8036
      exact ⟨a, by simpa using ha⟩
    let W := (Finset.univ.filter fun a => c a ≠ 0).sup' hS w
    have hW : ∀ a, c a ≠ 0 → w a ≤ W := fun a ha => Finset.le_sup' w (by simpa using ha)
    let f : X → ℂ := ∑ a, c a • ((fun x => C.p x 0) ^ (W - w a).toNat * (b a : X → ℂ))
    have hf : f ∈ aux_sym_8223 C β e σ ν W := by
      refine Submodule.sum_mem _ fun a _ => ?_
      by_cases ha : c a = 0
      · simp [ha]
      · refine Submodule.smul_mem _ _ ?_
        have := mem_of_complex_lem_171 hE (hbw a) (W - w a).toNat
        rwa [show w a + ((W - w a).toNat : ℤ) = W by have := hW a ha; omega] at this
    have hf' := mem_of_complex_lem_61 hE hf (fun i hi =>
      of_complex_eventually_lem_9 (hc i hi) (complex_eventually_ne_lem_6 hE c (fun a => (b a : X → ℂ)) w W hW i hi))
    obtain ⟨P, hP, h_step_36023⟩ := poly_complex_eq_zero_of_submodule_lem_2 hE b w h_step_26873 (W - 1) f hf'
    have key := eq_zero_of_poly_lin_indep_lem_3 hE b hli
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
    rw [h_step_36023 a _ (by have := hW a hca; omega)] at h3
    exact hca (by simpa using h3)

end aux_sym_5167.aux_sym_7962.AuxNs20
