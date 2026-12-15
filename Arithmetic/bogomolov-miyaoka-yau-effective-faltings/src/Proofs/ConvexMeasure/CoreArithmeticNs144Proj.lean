import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace ConvexMeasureNs478

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
open Hyperbolic (Space2)

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ}

def proj (a z : Space2 (n + 1)) : Space2 (n + 1) := IsCoreArithmeticEqPred10 a (Fin.tail z)

def MatrixLinearNs100 (C : CoreArithmeticNs1474 Y (n + 1)) (a : Space2 (n + 1)) (x y : Y) : Prop :=
  ∃ O σ, C.IsDiffOnDiffMemPred O σ ∧ Convex ℝ O ∧ C.p x ∈ O ∧ proj a (C.p x) ∈ O ∧ σ (C.p x) = x ∧
    σ (proj a (C.p x)) = y

open Classical in
def artin_galois_mem_lem_156 (C : CoreArithmeticNs1474 Y (n + 1)) (a : Space2 (n + 1)) (x : Y) : Y :=
  if h : ∃ y, MatrixLinearNs100 C a x y then h.choose else x

lemma convex_measure_prop_lem_1162 {C : CoreArithmeticNs1474 Y (n + 1)} {O O' : Set (Space2 (n + 1))} {σ : Space2 (n + 1) → Y}
    (h : C.IsDiffOnDiffMemPred O σ) (h_eq_hyp_4800 : IsOpen O') : C.IsDiffOnDiffMemPred (O ∩ O') σ :=
  ⟨h.1.inter h_eq_hyp_4800, inter_subset_left.trans h.2.1, h.2.2.1.mono inter_subset_left,
    fun ξ hξ => h.2.2.2 ξ hξ.1⟩

lemma convex_measure_eq_of_convex_lem_8 {C : CoreArithmeticNs1474 Y (n + 1)} (hG : C.ConvexMeasureStruct48) (a : Space2 (n + 1)) {x : Y}
    {O : Set (Space2 (n + 1))} {σ : Space2 (n + 1) → Y} (hs : C.IsDiffOnDiffMemPred O σ) (hc : Convex ℝ O)
    (h1 : C.p x ∈ O) (h2 : proj a (C.p x) ∈ O) (h3 : σ (C.p x) = x) :
    artin_galois_mem_lem_156 C a x = σ (proj a (C.p x)) := by
  have hex : ∃ y, MatrixLinearNs100 C a x y := ⟨_, O, σ, hs, hc, h1, h2, h3, rfl⟩
  obtain ⟨O', σ', hs', hc', h_eq_hyp_8490, h2', h_eq_hyp_9622, h_eq_hyp_1048⟩ := hex.choose_spec
  have hr : artin_galois_mem_lem_156 C a x = hex.choose := by simp only [artin_galois_mem_lem_156, hex, ↓reduceDIte]
  rw [hr, ← h_eq_hyp_1048]
  have det_eq_lem_132 : C.IsDiffOnDiffMemPred (O' ∩ O) σ := by rw [inter_comm]; exact convex_measure_prop_lem_1162 hs hs'.1
  have heq : EqOn σ' σ (O' ∩ O) :=
    hG.unique _ σ' σ (convex_measure_prop_lem_1162 hs' hs.1) det_eq_lem_132 (hc'.inter hc).isPreconnected
      ⟨C.p x, ⟨h_eq_hyp_8490, h1⟩, h_eq_hyp_9622.trans h3.symm⟩
  exact heq ⟨h2', h2⟩

lemma convex_measure_eq_of_convex_lem_6 {C : CoreArithmeticNs1474 Y (n + 1)} (hG : C.ConvexMeasureStruct48) (a : Space2 (n + 1))
    {O : Set (Space2 (n + 1))} {σ : Space2 (n + 1) → Y} (hs : C.IsDiffOnDiffMemPred O σ) (hc : Convex ℝ O)
    {ξ : Space2 (n + 1)} (h1 : ξ ∈ O) (h2 : proj a ξ ∈ O) : artin_galois_mem_lem_156 C a (σ ξ) = σ (proj a ξ) := by
  have hp : C.p (σ ξ) = ξ := hs.2.2.2 ξ h1
  have := convex_measure_eq_of_convex_lem_8 hG a hs hc (by rw [hp]; exact h1) (by rw [hp]; exact h2) (by rw [hp])
  rw [this, hp]

lemma diff_cont_eq_lem (hS : IsLogExistsPred52) (a : Space2 (n + 1)) : Continuous (proj a) :=
  (hS n a).2.1.continuous.comp
    (continuous_pi fun i => continuous_apply (Fin.succ i) : Continuous fun z : Space2 (n + 1) =>
      Fin.tail z)

lemma diff_eq_lem_42 (z : Space2 (n + 1)) :
    DifferentiableAt ℂ (fun ξ : Space2 (n + 1) => Fin.tail ξ) z :=
  differentiableAt_pi.2 fun i => differentiableAt_apply (Fin.succ i) z

def IsAbsExistsPred120 (C : CoreArithmeticNs1474 Y (n + 1)) (a : Space2 (n + 1)) (φ : Y → ℝ) : Set (Space2 (n + 1)) :=
  {z | ∃ ρ, ball (proj a z) ρ ⊆ C.base ∧ z ∈ ball (proj a z) ρ ∧
    ∀ x ∈ C.p ⁻¹' {z}, φ (artin_galois_mem_lem_156 C a x) < φ x + 1}

lemma convex_measure_eq_lem_4848 {C : CoreArithmeticNs1474 Y (n + 1)} (hC : C.CoreArithmeticNs3170) (hG : C.ConvexMeasureStruct48) (hS : IsLogExistsPred52)
    (a : Space2 (n + 1)) {x : Y} (hx : x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2) (hl : coeffAbsSumDef a (C.p x) = 0) : artin_galois_mem_lem_156 C a x = x := by
  obtain ⟨z, hzx⟩ : ∃ z, C.p x = z := ⟨_, rfl⟩
  have hz : z ∈ C.base := hzx ▸ hx
  rw [hzx] at hl
  have hpz : proj a z = z := ((hS n a).1 z).2.2.1.1 hl
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hC.isOpen z hz
  obtain ⟨d, σ, mvpoly_poly_submodule_exists_lem_6⟩ := hC.split (ball z ρ) isOpen_ball (convex_ball _ _) hb
  obtain ⟨i, -, hi⟩ := (mvpoly_poly_submodule_exists_lem_6.2 z (mem_ball_self hρ)).surjOn (show x ∈ C.p ⁻¹' {z} from hzx)
  rw [← hi, convex_measure_eq_of_convex_lem_6 hG a (mvpoly_poly_submodule_exists_lem_6.1 i) (convex_ball _ _) (mem_ball_self hρ)
    (by rw [hpz]; exact mem_ball_self hρ), hpz]

lemma convex_measure_mem_lem_266 {C : CoreArithmeticNs1474 Y (n + 1)} (hC : C.CoreArithmeticNs3170) (hG : C.ConvexMeasureStruct48) (hS : IsLogExistsPred52)
    (a : Space2 (n + 1)) (φ : Y → ℝ) {z : Space2 (n + 1)} (hz : z ∈ C.base) (hl : coeffAbsSumDef a z = 0) :
    z ∈ IsAbsExistsPred120 C a φ := by
  have hpz : proj a z = z := ((hS n a).1 z).2.2.1.1 hl
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hC.isOpen z hz
  refine ⟨ρ, by rw [hpz]; exact hb, by rw [hpz]; exact mem_ball_self hρ, ?_⟩
  intro x hx
  have hx' : C.p x = z := hx
  have hxd : x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2 := by show C.p x ∈ C.base; rw [hx']; exact hz
  rw [convex_measure_eq_lem_4848 hC hG hS a hxd (by rw [hx']; exact hl)]
  linarith

lemma convex_measure_prop_of_cont_lem_2 {C : CoreArithmeticNs1474 Y (n + 1)} (hC : C.CoreArithmeticNs3170) (hG : C.ConvexMeasureStruct48) (hS : IsLogExistsPred52)
    (a : Space2 (n + 1)) {φ : Y → ℝ} (hφ : ContinuousOn φ C.matrix_linear_prop_of_mvpoly_poly_lem_2) : IsOpen (IsAbsExistsPred120 C a φ) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨ρ, hsub, hz, hw⟩
  obtain ⟨d, σ, mvpoly_poly_submodule_exists_lem_6⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have hpc := diff_cont_eq_lem hS a
  have h_step_hyp_11210 : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have hd : ∀ᶠ ξ in 𝓝 z, dist ξ (proj a ξ) + dist (proj a ξ) (proj a z) < ρ := by
    have hcont : Continuous fun ξ => dist ξ (proj a ξ) + dist (proj a ξ) (proj a z) :=
      (continuous_id.dist hpc).add (hpc.dist continuous_const)
    have h0 : dist z (proj a z) + dist (proj a z) (proj a z) < ρ := by
      rw [dist_self, add_zero]; exact mem_ball.1 hz
    exact hcont.continuousAt.eventually_lt continuousAt_const h0
  have hwt : ∀ i, ∀ᶠ ξ in 𝓝 z, φ (σ i (proj a ξ)) < φ (σ i ξ) + 1 := by
    intro i
    have hs := mvpoly_poly_submodule_exists_lem_6.1 i
    have h_mem_hyp_2236 : ContinuousOn (fun ξ => φ (σ i ξ)) (ball (proj a z) ρ) :=
      hφ.comp hs.2.2.1 (fun ξ hξ => by
        show C.p (σ i ξ) ∈ C.base
        rw [hs.2.2.2 ξ hξ]; exact hsub hξ)
    have c1 : ContinuousAt (fun ξ => φ (σ i ξ)) z := h_mem_hyp_2236.continuousAt (isOpen_ball.mem_nhds hz)
    have c2 : ContinuousAt (fun ξ => φ (σ i (proj a ξ))) z :=
      (h_mem_hyp_2236.continuousAt (isOpen_ball.mem_nhds h_step_hyp_11210)).comp hpc.continuousAt
    have h0 : φ (σ i (proj a z)) < φ (σ i z) + 1 := by
      have := hw (σ i z) (show C.p (σ i z) = z from hs.2.2.2 z hz)
      rwa [convex_measure_eq_of_convex_lem_6 hG a hs (convex_ball _ _) hz h_step_hyp_11210] at this
    exact c2.eventually_lt (c1.add continuousAt_const) h0
  filter_upwards [hd, Filter.eventually_all.2 hwt] with ξ hξ h_step_hyp_61416
  have h_mem_hyp_2202 : ξ ∈ ball (proj a z) ρ :=
    mem_ball.2 (lt_of_le_of_lt (dist_triangle _ _ _) hξ)
  have h_mem_hyp_780 : proj a ξ ∈ ball (proj a z) ρ :=
    mem_ball.2 (by linarith [dist_nonneg (x := ξ) (y := proj a ξ)])
  refine ⟨ρ - dist (proj a ξ) (proj a z), ?_, ?_, ?_⟩
  · exact (ball_subset_ball' (by linarith)).trans hsub
  · rw [mem_ball]; linarith
  · intro x hx
    obtain ⟨i, -, rfl⟩ := (mvpoly_poly_submodule_exists_lem_6.2 ξ h_mem_hyp_2202).surjOn hx
    rw [convex_measure_eq_of_convex_lem_6 hG a (mvpoly_poly_submodule_exists_lem_6.1 i) (convex_ball _ _) h_mem_hyp_2202 h_mem_hyp_780]
    exact h_step_hyp_61416 i

omit [MeasurableSpace Y] [TopologicalSpace Y] in
lemma core_arithmetic_le_lem_4040 {x y : Y} (φ : Y → ℝ) (f : Y → ℂ) (h : φ y < φ x + 1) :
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

lemma artin_galois_prop_lem_1672 {C : CoreArithmeticNs1474 Y (n + 1)} (hC : C.CoreArithmeticNs3170) (hG : C.ConvexMeasureStruct48) (hS : IsLogExistsPred52) (a : Space2 (n + 1))
    (φ : Y → ℝ) {f : Y → ℂ} (hf : C.IsDiffOnDiffEqPred2 a f) :
    (C.core_arithmetic_prop_of_inj_lem (IsAbsExistsPred120 C a φ)).ComplexAnalyticNs154 fun x => f (artin_galois_mem_lem_156 C a x) := by
  intro x hx
  change C.p x ∈ IsAbsExistsPred120 C a φ at hx
  change DifferentiableAt ℂ ((fun x => f (artin_galois_mem_lem_156 C a x)) ∘ C.sec x) (C.p x)
  obtain ⟨z, hzx⟩ : ∃ z, C.p x = z := ⟨_, rfl⟩
  rw [hzx] at hx ⊢
  obtain ⟨ρ, hsub, hz, -⟩ := hx
  obtain ⟨d, σ, mvpoly_poly_submodule_exists_lem_6⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have h_step_hyp_11210 : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  obtain ⟨i, -, hi⟩ := (mvpoly_poly_submodule_exists_lem_6.2 z hz).surjOn (show x ∈ C.p ⁻¹' {z} from hzx)
  have hs := mvpoly_poly_submodule_exists_lem_6.1 i
  have h_step_hyp_7254 : C.sec x =ᶠ[𝓝 z] σ i := by rw [← hi]; exact (hG.deriv_sum_eq_of_analytic_lem _ _ hs).2 z hz
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ((fun x => f (artin_galois_mem_lem_156 C a x)) ∘ C.sec x) =ᶠ[𝓝 z]
      fun ξ => f (σ i (IsCoreArithmeticEqPred10 a (Fin.tail ξ))) := by
    have hO : ∀ᶠ ξ in 𝓝 z, ξ ∈ ball (proj a z) ρ := isOpen_ball.mem_nhds hz
    have h_eq_hyp_4800 : ∀ᶠ ξ in 𝓝 z, proj a ξ ∈ ball (proj a z) ρ :=
      (diff_cont_eq_lem hS a).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds h_step_hyp_11210)
    filter_upwards [h_step_hyp_7254, hO, h_eq_hyp_4800] with ξ h1 h2 h3
    simp only [Function.comp_apply]
    rw [h1, convex_measure_eq_of_convex_lem_6 hG a hs (convex_ball _ _) h2 h3]
    rfl
  have hdiff : DifferentiableAt ℂ (fun ξ : Space2 (n + 1) => f (σ i (IsCoreArithmeticEqPred10 a (Fin.tail ξ)))) z := by
    have hF := hf _ _ hs
    have hopen : IsOpen (IsCoreArithmeticEqPred10 a ⁻¹' ball (proj a z) ρ) :=
      isOpen_ball.preimage (hS n a).2.1.continuous
    have hmem : Fin.tail z ∈ IsCoreArithmeticEqPred10 a ⁻¹' ball (proj a z) ρ := h_step_hyp_11210
    exact (hF.differentiableAt (hopen.mem_nhds hmem)).comp z (diff_eq_lem_42 z)
  exact hdiff.congr_of_eventuallyEq matrix_linear_eq_of_mvpoly_poly_lem_12

lemma sums {C : CoreArithmeticNs1474 Y (n + 1)} (hC : C.CoreArithmeticNs3170) (hG : C.ConvexMeasureStruct48) (a : Space2 (n + 1))
    (φ : Y → ℝ) (f : Y → ℂ) {z : Space2 (n + 1)} (h_le_hyp_13008 : z ∈ IsAbsExistsPred120 C a φ) :
    ∑' x : C.p ⁻¹' {z}, wt (fun x => f (artin_galois_mem_lem_156 C a x)) φ x ≤
      3 * ∑' x : C.p ⁻¹' {IsCoreArithmeticEqPred10 a (Fin.tail z)}, wt f φ x := by
  obtain ⟨ρ, hsub, hz, hw⟩ := h_le_hyp_13008
  obtain ⟨d, σ, mvpoly_poly_submodule_exists_lem_6⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have h_step_hyp_11210 : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have mvpoly_poly_coeff_eq_lem_106 : ∀ x : C.p ⁻¹' {z}, artin_galois_mem_lem_156 C a x.1 ∈ C.p ⁻¹' {IsCoreArithmeticEqPred10 a (Fin.tail z)} := by
    rintro ⟨x, hx⟩
    obtain ⟨i, -, rfl⟩ := (mvpoly_poly_submodule_exists_lem_6.2 z hz).surjOn hx
    rw [convex_measure_eq_of_convex_lem_6 hG a (mvpoly_poly_submodule_exists_lem_6.1 i) (convex_ball _ _) hz h_step_hyp_11210]
    exact (mvpoly_poly_submodule_exists_lem_6.1 i).2.2.2 _ h_step_hyp_11210
  let m : C.p ⁻¹' {z} → C.p ⁻¹' {IsCoreArithmeticEqPred10 a (Fin.tail z)} := fun x => ⟨artin_galois_mem_lem_156 C a x.1, mvpoly_poly_coeff_eq_lem_106 x⟩
  have hinj : Function.Injective m := by
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ h
    obtain ⟨i, -, rfl⟩ := (mvpoly_poly_submodule_exists_lem_6.2 z hz).surjOn hx
    obtain ⟨j, -, rfl⟩ := (mvpoly_poly_submodule_exists_lem_6.2 z hz).surjOn hx'
    have h' : σ i (proj a z) = σ j (proj a z) := by
      have := congrArg Subtype.val h
      simp only [m] at this
      rwa [convex_measure_eq_of_convex_lem_6 hG a (mvpoly_poly_submodule_exists_lem_6.1 i) (convex_ball _ _) hz h_step_hyp_11210,
        convex_measure_eq_of_convex_lem_6 hG a (mvpoly_poly_submodule_exists_lem_6.1 j) (convex_ball _ _) hz h_step_hyp_11210] at this
    have hij : i = j := (mvpoly_poly_submodule_exists_lem_6.2 _ h_step_hyp_11210).injOn (mem_univ _) (mem_univ _) h'
    subst hij; rfl
  calc ∑' x : C.p ⁻¹' {z}, wt (fun x => f (artin_galois_mem_lem_156 C a x)) φ x
      ≤ ∑' x : C.p ⁻¹' {z}, 3 * wt f φ (m x) :=
        ENNReal.tsum_le_tsum fun x => core_arithmetic_le_lem_4040 φ f (hw x.1 x.2)
    _ = 3 * ∑' x : C.p ⁻¹' {z}, wt f φ (m x) := ENNReal.tsum_mul_left
    _ ≤ 3 * ∑' y : C.p ⁻¹' {IsCoreArithmeticEqPred10 a (Fin.tail z)}, wt f φ y :=
        by gcongr; exact ENNReal.tsum_comp_le_tsum_of_injective hinj fun y => wt f φ y

end ConvexMeasureNs478

theorem ConvexMeasureNs478 : CoreArithmeticNs2414 := by
  intro matrix_linear_eq_lem_7804 hS n Y _ _ C a φ f hC hφ hf
  have hG : C.ConvexMeasureStruct48 := matrix_linear_eq_lem_7804.germ (n + 1) Y C hC
  refine ⟨ConvexMeasureNs478.IsAbsExistsPred120 C a φ, fun x => f (ConvexMeasureNs478.artin_galois_mem_lem_156 C a x),
    ConvexMeasureNs478.convex_measure_prop_of_cont_lem_2 hC hG hS a hφ, fun z hz => ?_,
    fun z hz hl => ConvexMeasureNs478.convex_measure_mem_lem_266 hC hG hS a φ hz hl, ConvexMeasureNs478.artin_galois_prop_lem_1672 hC hG hS a φ hf,
    fun x hx hl => ?_, fun z hz => ConvexMeasureNs478.sums hC hG a φ f hz⟩
  · obtain ⟨ρ, hsub, hzb, -⟩ := hz
    exact hsub hzb
  · show f _ = f x
    rw [ConvexMeasureNs478.convex_measure_eq_lem_4848 hC hG hS a hx hl]

end Arithmetic2.MilnorWood.CoreArithmeticNs144
