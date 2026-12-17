import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs1622

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
open AuxNs5459 (AuxStruct22)

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ}

def proj (a z : AuxStruct22 (n + 1)) : AuxStruct22 (n + 1) := aux_sym_240 a (Fin.tail z)

def AuxNs297 (C : AuxNs2555 Y (n + 1)) (a : AuxStruct22 (n + 1)) (x y : Y) : Prop :=
  ∃ O σ, C.auxDef_2664 O σ ∧ Convex ℝ O ∧ C.p x ∈ O ∧ proj a (C.p x) ∈ O ∧ σ (C.p x) = x ∧
    σ (proj a (C.p x)) = y

open Classical in
def aux_sym_1337 (C : AuxNs2555 Y (n + 1)) (a : AuxStruct22 (n + 1)) (x : Y) : Y :=
  if h : ∃ y, AuxNs297 C a x y then h.choose else x

lemma aux_lem_22025 {C : AuxNs2555 Y (n + 1)} {O O' : Set (AuxStruct22 (n + 1))} {σ : AuxStruct22 (n + 1) → Y}
    (h : C.auxDef_2664 O σ) (h_step_27837 : IsOpen O') : C.auxDef_2664 (O ∩ O') σ :=
  ⟨h.1.inter h_step_27837, inter_subset_left.trans h.2.1, h.2.2.1.mono inter_subset_left,
    fun ξ hξ => h.2.2.2 ξ hξ.1⟩

lemma eq_of_convex_lem_2 {C : AuxNs2555 Y (n + 1)} (hG : C.aux_decl_610) (a : AuxStruct22 (n + 1)) {x : Y}
    {O : Set (AuxStruct22 (n + 1))} {σ : AuxStruct22 (n + 1) → Y} (hs : C.auxDef_2664 O σ) (hc : Convex ℝ O)
    (h1 : C.p x ∈ O) (h2 : proj a (C.p x) ∈ O) (h3 : σ (C.p x) = x) :
    aux_sym_1337 C a x = σ (proj a (C.p x)) := by
  have hex : ∃ y, AuxNs297 C a x y := ⟨_, O, σ, hs, hc, h1, h2, h3, rfl⟩
  obtain ⟨O', σ', hs', hc', h_step_48525, h2', h_step_54981, h_step_6129⟩ := hex.choose_spec
  have hr : aux_sym_1337 C a x = hex.choose := by simp only [aux_sym_1337, hex, ↓reduceDIte]
  rw [hr, ← h_step_6129]
  have aux_sym_4074 : C.auxDef_2664 (O' ∩ O) σ := by rw [inter_comm]; exact aux_lem_22025 hs hs'.1
  have heq : EqOn σ' σ (O' ∩ O) :=
    hG.unique _ σ' σ (aux_lem_22025 hs' hs.1) aux_sym_4074 (hc'.inter hc).isPreconnected
      ⟨C.p x, ⟨h_step_48525, h1⟩, h_step_54981.trans h3.symm⟩
  exact heq ⟨h2', h2⟩

lemma eq_of_convex_lem {C : AuxNs2555 Y (n + 1)} (hG : C.aux_decl_610) (a : AuxStruct22 (n + 1))
    {O : Set (AuxStruct22 (n + 1))} {σ : AuxStruct22 (n + 1) → Y} (hs : C.auxDef_2664 O σ) (hc : Convex ℝ O)
    {ξ : AuxStruct22 (n + 1)} (h1 : ξ ∈ O) (h2 : proj a ξ ∈ O) : aux_sym_1337 C a (σ ξ) = σ (proj a ξ) := by
  have hp : C.p (σ ξ) = ξ := hs.2.2.2 ξ h1
  have := eq_of_convex_lem_2 hG a hs hc (by rw [hp]; exact h1) (by rw [hp]; exact h2) (by rw [hp])
  rw [this, hp]

lemma continuous_lem_49 (hS : nnrealDef_178) (a : AuxStruct22 (n + 1)) : Continuous (proj a) :=
  (hS n a).2.1.continuous.comp
    (continuous_pi fun i => continuous_apply (Fin.succ i) : Continuous fun z : AuxStruct22 (n + 1) =>
      Fin.tail z)

lemma complex_deriv_lem_86 (z : AuxStruct22 (n + 1)) :
    DifferentiableAt ℂ (fun ξ : AuxStruct22 (n + 1) => Fin.tail ξ) z :=
  differentiableAt_pi.2 fun i => differentiableAt_apply (Fin.succ i) z

def distDef_10 (C : AuxNs2555 Y (n + 1)) (a : AuxStruct22 (n + 1)) (φ : Y → ℝ) : Set (AuxStruct22 (n + 1)) :=
  {z | ∃ ρ, ball (proj a z) ρ ⊆ C.base ∧ z ∈ ball (proj a z) ρ ∧
    ∀ x ∈ C.p ⁻¹' {z}, φ (aux_sym_1337 C a x) < φ x + 1}

lemma aux_eq_lem_10754 {C : AuxNs2555 Y (n + 1)} (hC : C.aux_sym_8606) (hG : C.aux_decl_610) (hS : nnrealDef_178)
    (a : AuxStruct22 (n + 1)) {x : Y} (hx : x ∈ C.aux_sym_94) (hl : aux_sym_3447 a (C.p x) = 0) : aux_sym_1337 C a x = x := by
  obtain ⟨z, hzx⟩ : ∃ z, C.p x = z := ⟨_, rfl⟩
  have hz : z ∈ C.base := hzx ▸ hx
  rw [hzx] at hl
  have hpz : proj a z = z := ((hS n a).1 z).2.2.1.1 hl
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hC.isOpen z hz
  obtain ⟨d, σ, aux_sym_2720⟩ := hC.split (ball z ρ) isOpen_ball (convex_ball _ _) hb
  obtain ⟨i, -, hi⟩ := (aux_sym_2720.2 z (mem_ball_self hρ)).surjOn (show x ∈ C.p ⁻¹' {z} from hzx)
  rw [← hi, eq_of_convex_lem hG a (aux_sym_2720.1 i) (convex_ball _ _) (mem_ball_self hρ)
    (by rw [hpz]; exact mem_ball_self hρ), hpz]

lemma aux_mem_lem_1303 {C : AuxNs2555 Y (n + 1)} (hC : C.aux_sym_8606) (hG : C.aux_decl_610) (hS : nnrealDef_178)
    (a : AuxStruct22 (n + 1)) (φ : Y → ℝ) {z : AuxStruct22 (n + 1)} (hz : z ∈ C.base) (hl : aux_sym_3447 a z = 0) :
    z ∈ distDef_10 C a φ := by
  have hpz : proj a z = z := ((hS n a).1 z).2.2.1.1 hl
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hC.isOpen z hz
  refine ⟨ρ, by rw [hpz]; exact hb, by rw [hpz]; exact mem_ball_self hρ, ?_⟩
  intro x hx
  have hx' : C.p x = z := hx
  have hxd : x ∈ C.aux_sym_94 := by show C.p x ∈ C.base; rw [hx']; exact hz
  rw [aux_eq_lem_10754 hC hG hS a hxd (by rw [hx']; exact hl)]
  linarith

lemma of_continuous_lem_2 {C : AuxNs2555 Y (n + 1)} (hC : C.aux_sym_8606) (hG : C.aux_decl_610) (hS : nnrealDef_178)
    (a : AuxStruct22 (n + 1)) {φ : Y → ℝ} (hφ : ContinuousOn φ C.aux_sym_94) : IsOpen (distDef_10 C a φ) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨ρ, hsub, hz, hw⟩
  obtain ⟨d, σ, aux_sym_2720⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have hpc := continuous_lem_49 hS a
  have h_step_9840 : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have hd : ∀ᶠ ξ in 𝓝 z, dist ξ (proj a ξ) + dist (proj a ξ) (proj a z) < ρ := by
    have hcont : Continuous fun ξ => dist ξ (proj a ξ) + dist (proj a ξ) (proj a z) :=
      (continuous_id.dist hpc).add (hpc.dist continuous_const)
    have h0 : dist z (proj a z) + dist (proj a z) (proj a z) < ρ := by
      rw [dist_self, add_zero]; exact mem_ball.1 hz
    exact hcont.continuousAt.eventually_lt continuousAt_const h0
  have hwt : ∀ i, ∀ᶠ ξ in 𝓝 z, φ (σ i (proj a ξ)) < φ (σ i ξ) + 1 := by
    intro i
    have hs := aux_sym_2720.1 i
    have h_step_29086 : ContinuousOn (fun ξ => φ (σ i ξ)) (ball (proj a z) ρ) :=
      hφ.comp hs.2.2.1 (fun ξ hξ => by
        show C.p (σ i ξ) ∈ C.base
        rw [hs.2.2.2 ξ hξ]; exact hsub hξ)
    have c1 : ContinuousAt (fun ξ => φ (σ i ξ)) z := h_step_29086.continuousAt (isOpen_ball.mem_nhds hz)
    have c2 : ContinuousAt (fun ξ => φ (σ i (proj a ξ))) z :=
      (h_step_29086.continuousAt (isOpen_ball.mem_nhds h_step_9840)).comp hpc.continuousAt
    have h0 : φ (σ i (proj a z)) < φ (σ i z) + 1 := by
      have := hw (σ i z) (show C.p (σ i z) = z from hs.2.2.2 z hz)
      rwa [eq_of_convex_lem hG a hs (convex_ball _ _) hz h_step_9840] at this
    exact c2.eventually_lt (c1.add continuousAt_const) h0
  filter_upwards [hd, Filter.eventually_all.2 hwt] with ξ hξ h_step_54348
  have h_step_28739 : ξ ∈ ball (proj a z) ρ :=
    mem_ball.2 (lt_of_le_of_lt (dist_triangle _ _ _) hξ)
  have h_step_9569 : proj a ξ ∈ ball (proj a z) ρ :=
    mem_ball.2 (by linarith [dist_nonneg (x := ξ) (y := proj a ξ)])
  refine ⟨ρ - dist (proj a ξ) (proj a z), ?_, ?_, ?_⟩
  · exact (ball_subset_ball' (by linarith)).trans hsub
  · rw [mem_ball]; linarith
  · intro x hx
    obtain ⟨i, -, rfl⟩ := (aux_sym_2720.2 ξ h_step_28739).surjOn hx
    rw [eq_of_convex_lem hG a (aux_sym_2720.1 i) (convex_ball _ _) h_step_28739 h_step_9569]
    exact h_step_54348 i

omit [MeasurableSpace Y] [TopologicalSpace Y] in
lemma aux_sym_6537 {x y : Y} (φ : Y → ℝ) (f : Y → ℂ) (h : φ y < φ x + 1) :
    ENNReal.ofReal (‖f y‖ ^ 2 * Real.exp (-φ x)) ≤ 3 * wt f φ y := by
  unfold wt
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  rw [h3, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have he1 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have he : Real.exp (-φ x) ≤ 3 * Real.exp (-φ y) := by
    calc Real.exp (-φ x) ≤ Real.exp (1 + -φ y) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp 1 * Real.exp (-φ y) := Real.exp_add _ _
      _ ≤ 3 * Real.exp (-φ y) := mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
  calc ‖f y‖ ^ 2 * Real.exp (-φ x) ≤ ‖f y‖ ^ 2 * (3 * Real.exp (-φ y)) :=
        mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = 3 * (‖f y‖ ^ 2 * Real.exp (-φ y)) := by ring

lemma aux_sym_5811 {C : AuxNs2555 Y (n + 1)} (hC : C.aux_sym_8606) (hG : C.aux_decl_610) (hS : nnrealDef_178) (a : AuxStruct22 (n + 1))
    (φ : Y → ℝ) {f : Y → ℂ} (hf : C.complexDerivDef_27 a f) :
    (C.aux_decl_105 (distDef_10 C a φ)).aux_sym_8435 fun x => f (aux_sym_1337 C a x) := by
  intro x hx
  change C.p x ∈ distDef_10 C a φ at hx
  change DifferentiableAt ℂ ((fun x => f (aux_sym_1337 C a x)) ∘ C.sec x) (C.p x)
  obtain ⟨z, hzx⟩ : ∃ z, C.p x = z := ⟨_, rfl⟩
  rw [hzx] at hx ⊢
  obtain ⟨ρ, hsub, hz, -⟩ := hx
  obtain ⟨d, σ, aux_sym_2720⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have h_step_9840 : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  obtain ⟨i, -, hi⟩ := (aux_sym_2720.2 z hz).surjOn (show x ∈ C.p ⁻¹' {z} from hzx)
  have hs := aux_sym_2720.1 i
  have h_step_6366 : C.sec x =ᶠ[𝓝 z] σ i := by rw [← hi]; exact (hG.aux_sym_8886 _ _ hs).2 z hz
  have aux_sym_398 : ((fun x => f (aux_sym_1337 C a x)) ∘ C.sec x) =ᶠ[𝓝 z]
      fun ξ => f (σ i (aux_sym_240 a (Fin.tail ξ))) := by
    have hO : ∀ᶠ ξ in 𝓝 z, ξ ∈ ball (proj a z) ρ := isOpen_ball.mem_nhds hz
    have h_step_27837 : ∀ᶠ ξ in 𝓝 z, proj a ξ ∈ ball (proj a z) ρ :=
      (continuous_lem_49 hS a).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds h_step_9840)
    filter_upwards [h_step_6366, hO, h_step_27837] with ξ h1 h2 h3
    simp only [Function.comp_apply]
    rw [h1, eq_of_convex_lem hG a hs (convex_ball _ _) h2 h3]
    rfl
  have hdiff : DifferentiableAt ℂ (fun ξ : AuxStruct22 (n + 1) => f (σ i (aux_sym_240 a (Fin.tail ξ)))) z := by
    have hF := hf _ _ hs
    have hopen : IsOpen (aux_sym_240 a ⁻¹' ball (proj a z) ρ) :=
      isOpen_ball.preimage (hS n a).2.1.continuous
    have hmem : Fin.tail z ∈ aux_sym_240 a ⁻¹' ball (proj a z) ρ := h_step_9840
    exact (hF.differentiableAt (hopen.mem_nhds hmem)).comp z (complex_deriv_lem_86 z)
  exact hdiff.congr_of_eventuallyEq aux_sym_398

lemma aux_sym_10018 {C : AuxNs2555 Y (n + 1)} (hC : C.aux_sym_8606) (hG : C.aux_decl_610) (a : AuxStruct22 (n + 1))
    (φ : Y → ℝ) (f : Y → ℂ) {z : AuxStruct22 (n + 1)} (h_step_46842 : z ∈ distDef_10 C a φ) :
    ∑' x : C.p ⁻¹' {z}, wt (fun x => f (aux_sym_1337 C a x)) φ x ≤
      3 * ∑' x : C.p ⁻¹' {aux_sym_240 a (Fin.tail z)}, wt f φ x := by
  obtain ⟨ρ, hsub, hz, hw⟩ := h_step_46842
  obtain ⟨d, σ, aux_sym_2720⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have h_step_9840 : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have aux_sym_5060 : ∀ x : C.p ⁻¹' {z}, aux_sym_1337 C a x.1 ∈ C.p ⁻¹' {aux_sym_240 a (Fin.tail z)} := by
    rintro ⟨x, hx⟩
    obtain ⟨i, -, rfl⟩ := (aux_sym_2720.2 z hz).surjOn hx
    rw [eq_of_convex_lem hG a (aux_sym_2720.1 i) (convex_ball _ _) hz h_step_9840]
    exact (aux_sym_2720.1 i).2.2.2 _ h_step_9840
  let m : C.p ⁻¹' {z} → C.p ⁻¹' {aux_sym_240 a (Fin.tail z)} := fun x => ⟨aux_sym_1337 C a x.1, aux_sym_5060 x⟩
  have hinj : Function.Injective m := by
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ h
    obtain ⟨i, -, rfl⟩ := (aux_sym_2720.2 z hz).surjOn hx
    obtain ⟨j, -, rfl⟩ := (aux_sym_2720.2 z hz).surjOn hx'
    have h' : σ i (proj a z) = σ j (proj a z) := by
      have := congrArg Subtype.val h
      simp only [m] at this
      rwa [eq_of_convex_lem hG a (aux_sym_2720.1 i) (convex_ball _ _) hz h_step_9840,
        eq_of_convex_lem hG a (aux_sym_2720.1 j) (convex_ball _ _) hz h_step_9840] at this
    have hij : i = j := (aux_sym_2720.2 _ h_step_9840).injOn (mem_univ _) (mem_univ _) h'
    subst hij; rfl
  calc ∑' x : C.p ⁻¹' {z}, wt (fun x => f (aux_sym_1337 C a x)) φ x
      ≤ ∑' x : C.p ⁻¹' {z}, 3 * wt f φ (m x) :=
        ENNReal.tsum_le_tsum fun x => aux_sym_6537 φ f (hw x.1 x.2)
    _ = 3 * ∑' x : C.p ⁻¹' {z}, wt f φ (m x) := ENNReal.tsum_mul_left
    _ ≤ 3 * ∑' y : C.p ⁻¹' {aux_sym_240 a (Fin.tail z)}, wt f φ y :=
        by gcongr; exact ENNReal.tsum_comp_le_tsum_of_injective hinj fun y => wt f φ y

end AuxNs1622

theorem AuxNs1622 : AuxNs4119 := by
  intro aux_sym_6199 hS n Y _ _ C a φ f hC hφ hf
  have hG : C.aux_decl_610 := aux_sym_6199.germ (n + 1) Y C hC
  refine ⟨AuxNs1622.distDef_10 C a φ, fun x => f (AuxNs1622.aux_sym_1337 C a x),
    AuxNs1622.of_continuous_lem_2 hC hG hS a hφ, fun z hz => ?_,
    fun z hz hl => AuxNs1622.aux_mem_lem_1303 hC hG hS a φ hz hl, AuxNs1622.aux_sym_5811 hC hG hS a φ hf,
    fun x hx hl => ?_, fun z hz => AuxNs1622.aux_sym_10018 hC hG a φ f hz⟩
  · obtain ⟨ρ, hsub, hzb, -⟩ := hz
    exact hsub hzb
  · show f _ = f x
    rw [AuxNs1622.aux_eq_lem_10754 hC hG hS a hx hl]

end aux_sym_5167.aux_sym_7962.AuxNs289
