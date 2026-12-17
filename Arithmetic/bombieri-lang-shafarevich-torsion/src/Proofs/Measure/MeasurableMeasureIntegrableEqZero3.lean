import Mathlib

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory Set
open scoped ContDiff

namespace aux_sym_7646.aux_sym_8701.aux_sym_3065

variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ : (Fin n → ℂ) → ℝ}

theorem aux_sym_9169 (n : ℕ) : ∃ κ : (Fin n → ℂ) → ℝ, ContDiff ℝ ∞ κ ∧ (∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) ∧
    (∀ z, 0 ≤ κ z) ∧ (∀ (u : ℂ) z, ‖u‖ = 1 → κ (u • z) = κ z) ∧ ∫ z, κ z = 1 := by
  obtain ⟨k, hk⟩ : ∃ k : (Fin n → ℂ) → ℝ, ∀ z, k z = expNegInvGlue (1 - ∑ j, ‖z j‖ ^ 2) := ⟨_, fun _ => rfl⟩
  have h1 : ContDiff ℝ ∞ k := by
    rw [funext hk]
    refine expNegInvGlue.contDiff.comp (contDiff_const.sub (ContDiff.sum fun j _ => ?_))
    exact (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ j)
  have h2 : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, k y = 0 := by
    intro y hy
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hy
    obtain ⟨j, hj⟩ := not_forall.1 hy
    have hj' : 1 < ‖y j‖ := not_le.1 hj
    have h3 : ‖y j‖ ^ 2 ≤ ∑ j, ‖y j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [hk]
    exact expNegInvGlue.zero_of_nonpos (by nlinarith)
  have h3 : ∀ z, 0 ≤ k z := fun z => by rw [hk]; exact expNegInvGlue.nonneg _
  have h4 : 0 < ∫ z, k z := by
    refine h1.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
      (HasCompactSupport.intro (isCompact_closedBall 0 1) h2) h3 ?_
    rw [hk]
    exact (expNegInvGlue.pos_of_pos (by simp)).ne'
  refine ⟨fun z => (∫ z, k z)⁻¹ * k z, contDiff_const.mul h1, fun y hy => by simp only [h2 y hy, mul_zero],
    fun z => mul_nonneg (inv_nonneg.2 h4.le) (h3 z), fun u z hu => ?_, ?_⟩
  · have : k (u • z) = k z := by simp only [hk, Pi.smul_apply, norm_smul, hu, one_mul]
    simp only [this]
  · rw [integral_const_mul, inv_mul_cancel₀ h4.ne']

theorem aux_sym_10468 (aux_sym_5653 : Continuous κ) (aux_sym_5270 : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) {g : (Fin n → ℂ) → F}
    (hg : Continuous g) : Integrable fun z => κ z • g z :=
  (aux_sym_5653.smul hg).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 1) fun y hy => by simp only [Pi.smul_apply', aux_sym_5270 y hy, zero_smul])

def aux_sym_344 (n : ℕ) (ε : ℝ) : Measure ((Fin n → ℂ) × ℝ) := volume.prod (volume.restrict (Ioc 0 ε))

instance (ε : ℝ) : SFinite (aux_sym_344 n ε) := by unfold aux_sym_344; infer_instance

theorem aux_sym_4219 (ε : ℝ) : aux_sym_344 n ε = (volume.prod volume).restrict (univ ×ˢ Ioc 0 ε) := by
  rw [aux_sym_344, ← Measure.prod_restrict, Measure.restrict_univ]

theorem integrable_of_complex_continuous_lem_5 (aux_sym_5653 : Continuous κ) (aux_sym_5270 : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) (ε : ℝ)
    {g : (Fin n → ℂ) × ℝ → F} (hg : Continuous g) : Integrable (fun p => κ p.1 • g p) (aux_sym_344 n ε) := by
  rw [aux_sym_4219]
  have hc : Continuous fun p : (Fin n → ℂ) × ℝ => κ p.1 • g p := (aux_sym_5653.comp continuous_fst).smul hg
  have h1 : IntegrableOn (fun p : (Fin n → ℂ) × ℝ => κ p.1 • g p) (closedBall 0 1 ×ˢ Icc 0 ε) (volume.prod volume) :=
    hc.continuousOn.integrableOn_compact ((isCompact_closedBall 0 1).prod isCompact_Icc)
  refine h1.of_forall_diff_eq_zero (MeasurableSet.univ.prod measurableSet_Ioc) fun p hp => ?_
  have : p.1 ∉ closedBall (0 : Fin n → ℂ) 1 := fun h => hp.2 ⟨h, Ioc_subset_Icc_self hp.1.2⟩
  simp only [aux_sym_5270 _ this, zero_smul]

theorem integral_eq_of_complex_continuous_lem_3 (aux_sym_5653 : Continuous κ) (aux_sym_5270 : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) {ε : ℝ} (hε : 0 ≤ ε)
    {g : (Fin n → ℂ) × ℝ → F} (hg : Continuous g) :
    ∫ p, κ p.1 • g p ∂aux_sym_344 n ε = ∫ z, ∫ s in (0 : ℝ)..ε, κ z • g (z, s) := by
  have h := integrable_of_complex_continuous_lem_5 aux_sym_5653 aux_sym_5270 ε hg
  rw [aux_sym_344] at h
  rw [aux_sym_344, integral_prod _ h]
  simp only [intervalIntegral.integral_of_le hε]

theorem aux_sym_2749 (aux_sym_5270 : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) {s ε : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ ε) {z : Fin n → ℂ}
    {v : F} (h : κ z • v ≠ 0) : ‖s • z‖ ≤ ε := by
  have hz : ‖z‖ ≤ 1 := by
    by_contra hz
    exact h (by rw [aux_sym_5270 z (by rwa [mem_closedBall_zero_iff]), zero_smul])
  rw [norm_smul, Real.norm_of_nonneg h0]
  nlinarith [norm_nonneg z]

theorem aux_sym_7395 (aux_sym_5270 : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) (ε : ℝ) (g : (Fin n → ℂ) × ℝ → F) :
    ∀ᵐ p ∂aux_sym_344 n ε, κ p.1 • g p ≠ 0 → ‖p.2 • p.1‖ ≤ ε := by
  rw [aux_sym_4219]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioc)] with p hp h
  exact aux_sym_2749 aux_sym_5270 hp.2.1.le hp.2.2 h

theorem aux_eq_lem_14902 (aux_sym_5653 : Continuous κ) (aux_sym_5270 : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (ι : (Fin n → ℂ) →L[ℝ] F →L[ℝ] F) {f : (Fin n → ℂ) → F} (hf : Continuous f) (y : Fin n → ℂ) :
    -∫ z, ∫ s in (0 : ℝ)..ε, κ z • ι z (f (y - s • z)) = ∫ p, (κ p.1 • -ι p.1) (f (y - p.2 • p.1)) ∂aux_sym_344 n ε := by
  rw [← integral_eq_of_complex_continuous_lem_3 aux_sym_5653 aux_sym_5270 hε (g := fun p => ι p.1 (f (y - p.2 • p.1))) (by fun_prop), ← integral_neg]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, smul_neg]

theorem aux_sym_7906 (aux_sym_5653 : Continuous κ) (aux_sym_5270 : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) (ε : ℝ)
    (ι : (Fin n → ℂ) →L[ℝ] F →L[ℝ] F) {f : (Fin n → ℂ) → F} (hf : Continuous f) (y : Fin n → ℂ) :
    Integrable (fun p => (κ p.1 • -ι p.1) (f (y - p.2 • p.1))) (aux_sym_344 n ε) :=
  integrable_of_complex_continuous_lem_5 aux_sym_5653 aux_sym_5270 ε (g := fun p => (-ι p.1) (f (y - p.2 • p.1))) (by fun_prop)

theorem integral_norm_le_of_complex_lem_10 (aux_sym_5336 : ∀ z, 0 ≤ κ z) (g : (Fin n → ℂ) → F) : ‖∫ z, κ z • g z‖ ≤ ∫ z, κ z * ‖g z‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [norm_smul, Real.norm_of_nonneg (aux_sym_5336 _)]

theorem aux_le_lem_10580 (aux_sym_5653 : Continuous κ) (aux_sym_5270 : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) (aux_sym_5336 : ∀ z, 0 ≤ κ z) (ε : ℝ)
    (ι : (Fin n → ℂ) →L[ℝ] F →L[ℝ] F) {f : (Fin n → ℂ) → F} (hf : Continuous f) (y : Fin n → ℂ) :
    ‖∫ p, (κ p.1 • -ι p.1) (f (y - p.2 • p.1)) ∂aux_sym_344 n ε‖ ≤ ∫ p, (κ p.1 • ‖ι‖) * ‖f (y - p.2 • p.1)‖ ∂aux_sym_344 n ε := by
  refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun p => ?_)
  · have h := integrable_of_complex_continuous_lem_5 aux_sym_5653 aux_sym_5270 ε (g := fun p => ‖ι‖ * ‖f (y - p.2 • p.1)‖) (by fun_prop)
    simpa only [smul_eq_mul, mul_assoc] using h
  · by_cases hz : p.1 ∈ closedBall (0 : Fin n → ℂ) 1
    · rw [mem_closedBall_zero_iff] at hz
      rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (aux_sym_5336 _), ContinuousLinearMap.neg_apply, norm_neg,
        smul_eq_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((ι.le_opNorm₂ _ _).trans ?_) (aux_sym_5336 _)
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_of_le_one_right (norm_nonneg ι) hz
    · simp [aux_sym_5270 _ hz]

theorem integral_eq_of_complex_continuous_lem (aux_sym_5653 : Continuous κ) (aux_sym_5270 : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) (aux_sym_5555 : ∫ z, κ z = 1) {ε : ℝ}
    (hε : 0 ≤ ε) (C : ℝ) : ∫ p, κ p.1 • C ∂aux_sym_344 n ε = C * ε := by
  rw [integral_eq_of_complex_continuous_lem_3 aux_sym_5653 aux_sym_5270 hε (g := fun _ => C) continuous_const]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [integral_const_mul, integral_mul_const, aux_sym_5555]
  ring

theorem aux_decl_467 [CompleteSpace F] {Z : Type} [MeasurableSpace Z] {ν : Measure Z} (Φ : ((Fin n → ℂ) →L[ℝ] F) →L[ℝ] F)
    {D : (Fin n → ℂ) →L[ℝ] F} {g : Z → (Fin n → ℂ) →L[ℝ] F} (hg : Integrable g ν) (h : ∀ X, D X = ∫ z, g z X ∂ν) :
    Φ D = ∫ z, Φ (g z) ∂ν := by
  rw [Φ.integral_comp_comm hg]
  congr 1
  refine ContinuousLinearMap.ext fun X => ?_
  rw [h, ContinuousLinearMap.integral_apply hg]

theorem aux_sym_10350 [CompleteSpace F] {f : (Fin n → ℂ) → F} (hf : ContDiff ℝ ∞ f) (y z : Fin n → ℂ) (ε : ℝ) :
    ∫ s in (0 : ℝ)..ε, -fderiv ℝ f (y - s • z) z = f (y - ε • z) - f y := by
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have h : ∀ s ∈ uIcc (0 : ℝ) ε, HasDerivAt (fun s : ℝ => f (y - s • z)) (-fderiv ℝ f (y - s • z) z) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => y - s • z) (-z) s := by
      simpa using ((hasDerivAt_id s).smul_const z).const_sub y
    have h2 := (hf.differentiable (by simp) (y - s • z)).hasFDerivAt.comp_hasDerivAt s h1
    rw [map_neg] at h2
    exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

theorem aux_sym_306 [CompleteSpace F] (aux_sym_5653 : Continuous κ) (aux_sym_5270 : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) (ε : ℝ)
    (Φ : ((Fin n → ℂ) →L[ℝ] F) →L[ℝ] F) {f : (Fin n → ℂ) → F} (hf : ContDiff ℝ ∞ f) (y : Fin n → ℂ)
    {D : (Fin n → ℂ) →L[ℝ] F} (hD : ∀ X, D X = ∫ z, κ z • fderiv ℝ f (y - ε • z) X) :
    Φ D = ∫ z, κ z • Φ (fderiv ℝ f (y - ε • z)) := by
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  rw [aux_decl_467 Φ (aux_sym_10468 aux_sym_5653 aux_sym_5270 (g := fun z => fderiv ℝ f (y - ε • z)) (by fun_prop)) hD]
  simp only [map_smul]

theorem integral_deriv_of_complex_lem [CompleteSpace F] (aux_sym_5653 : Continuous κ) (aux_sym_5270 : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0)
    (aux_sym_5555 : ∫ z, κ z = 1) {ε : ℝ} (hε : 0 ≤ ε) (ι : (Fin n → ℂ) →L[ℝ] F →L[ℝ] F) (Φ : ((Fin n → ℂ) →L[ℝ] F) →L[ℝ] F)
    {f : (Fin n → ℂ) → F} (hf : ContDiff ℝ ∞ f)
    (aux_sym_1814 : ∀ w X, ι X (Φ (fderiv ℝ f w)) + Φ (ι X ∘L fderiv ℝ f w) = fderiv ℝ f w X) (y : Fin n → ℂ)
    {D : (Fin n → ℂ) →L[ℝ] F} (hD : ∀ X, D X = ∫ p, (κ p.1 • -ι p.1) (fderiv ℝ f (y - p.2 • p.1) X) ∂aux_sym_344 n ε) :
    (∫ z, κ z • f (y - ε • z)) - f y =
      Φ D + ∫ p, (κ p.1 • -ι p.1) (Φ (fderiv ℝ f (y - p.2 • p.1))) ∂aux_sym_344 n ε := by
  have hc : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have aux_sym_706 := hf.continuous
  have hg : Continuous fun p : (Fin n → ℂ) × ℝ => -(ι p.1 ∘L fderiv ℝ f (y - p.2 • p.1)) :=
    (Continuous.clm_comp (by fun_prop) (by fun_prop)).neg
  have aux_sym_7635 := integrable_of_complex_continuous_lem_5 aux_sym_5653 aux_sym_5270 ε hg
  have aux_sym_4725 := aux_sym_7906 aux_sym_5653 aux_sym_5270 ε ι (f := fun w => Φ (fderiv ℝ f w)) (by fun_prop) y
  rw [aux_decl_467 Φ aux_sym_7635 hD, ← integral_add (Φ.integrable_comp aux_sym_7635) aux_sym_4725]
  have e1 : ∀ p : (Fin n → ℂ) × ℝ, Φ (κ p.1 • -(ι p.1 ∘L fderiv ℝ f (y - p.2 • p.1))) +
      (κ p.1 • -ι p.1) (Φ (fderiv ℝ f (y - p.2 • p.1))) = κ p.1 • -fderiv ℝ f (y - p.2 • p.1) p.1 := by
    intro p
    rw [← aux_sym_1814, map_smul, map_neg, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, ← smul_add, neg_add,
      add_comm]
  simp only [e1]
  rw [integral_eq_of_complex_continuous_lem_3 aux_sym_5653 aux_sym_5270 hε (g := fun p => -fderiv ℝ f (y - p.2 • p.1) p.1) (by fun_prop)]
  simp only [intervalIntegral.integral_smul, aux_sym_10350 hf, smul_sub]
  rw [integral_sub (aux_sym_10468 aux_sym_5653 aux_sym_5270 (by fun_prop)) (aux_sym_10468 aux_sym_5653 aux_sym_5270 continuous_const), integral_smul_const, aux_sym_5555, one_smul]

theorem swap (aux_sym_5653 : Continuous κ) (aux_sym_5270 : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) {g : (Fin n → ℂ) → (Fin n → ℂ) → ℂ} (hg : Continuous g.uncurry) (aux_sym_6713 : ∀ y ∉ K, ∀ z, g y z = 0) :
    ∫ y, ∫ z, κ z • g y z = ∫ z, ∫ y, κ z • g y z := by
  refine integral_integral_swap_of_hasCompactSupport (f := fun y z => κ z • g y z)
    ((aux_sym_5653.comp continuous_snd).smul hg) (HasCompactSupport.intro (hK.prod (isCompact_closedBall 0 1)) fun p hp => ?_)
  change κ p.2 • g p.1 p.2 = 0
  by_cases h : p.1 ∈ K
  · rw [aux_sym_5270 p.2 fun h' => hp ⟨h, h'⟩, zero_smul]
  · rw [aux_sym_6713 _ h, smul_zero]

theorem integral_eq_of_complex_continuous_lem_2 [CompleteSpace F] (aux_sym_5653 : Continuous κ) (aux_sym_5270 : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0)
    (ev : ∀ z, κ (-z) = κ z) (ε : ℝ) (B : F →L[ℝ] F →L[ℝ] ℂ) {K K' : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hK' : IsCompact K') {f f' : (Fin n → ℂ) → F} (hf : Continuous f) (hf' : Continuous f') (aux_sym_1305 : ∀ y ∉ K, f y = 0)
    (h_step_9921 : ∀ y ∉ K', f' y = 0) :
    ∫ y, B (∫ z, κ z • f (y - ε • z)) (f' y) = ∫ y, B (f y) (∫ z, κ z • f' (y - ε • z)) := by
  have e1 : ∀ y, B (∫ z, κ z • f (y - ε • z)) (f' y) = ∫ z, κ z • B (f (y - ε • z)) (f' y) := by
    intro y
    have h := (B.flip (f' y)).integral_comp_comm (aux_sym_10468 aux_sym_5653 aux_sym_5270 (g := fun z => f (y - ε • z)) (by fun_prop))
    simp only [map_smul, ContinuousLinearMap.flip_apply] at h
    exact h.symm
  have e2 : ∀ y, B (f y) (∫ z, κ z • f' (y - ε • z)) = ∫ z, κ z • B (f y) (f' (y - ε • z)) := by
    intro y
    have h := (B (f y)).integral_comp_comm (aux_sym_10468 aux_sym_5653 aux_sym_5270 (g := fun z => f' (y - ε • z)) (by fun_prop))
    simp only [map_smul] at h
    exact h.symm
  have c1 : Continuous fun p : (Fin n → ℂ) × (Fin n → ℂ) => B (f (p.1 - ε • p.2)) (f' p.1) := by fun_prop
  have c2 : Continuous fun p : (Fin n → ℂ) × (Fin n → ℂ) => B (f p.1) (f' (p.1 - ε • p.2)) := by fun_prop
  simp only [e1, e2]
  rw [swap aux_sym_5653 aux_sym_5270 hK' (g := fun y z => B (f (y - ε • z)) (f' y)) c1 (fun y hy z => by simp [h_step_9921 y hy]),
    swap aux_sym_5653 aux_sym_5270 hK (g := fun y z => B (f y) (f' (y - ε • z))) c2 (fun y hy z => by simp [aux_sym_1305 y hy]),
    ← integral_neg_eq_self (fun z => ∫ y, κ z • B (f y) (f' (y - ε • z)))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [ev]
  rw [← integral_sub_right_eq_self (fun y => κ z • B (f y) (f' (y - ε • -z))) (ε • z)]
  simp only [smul_neg, sub_neg_eq_add, sub_add_cancel]

section Complex
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem complex_sum_exists_lem_4 (a b : Fin n → V →L[ℂ] V) : ∃ Φ : ((Fin n → ℂ) →L[ℝ] V) →L[ℝ] V, ∀ D, Φ D =
    ∑ j, a j ((1 / 2 : ℂ) • (D (Pi.single j 1) - I • D (Pi.single j I))) +
      ∑ j, b j ((1 / 2 : ℂ) • (D (Pi.single j 1) + I • D (Pi.single j I))) := by
  refine ⟨∑ j, (a j).restrictScalars ℝ ∘L ((1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ V (Pi.single j 1 : Fin n → ℂ) -
      I • ContinuousLinearMap.apply ℝ V (Pi.single j I : Fin n → ℂ))) +
    ∑ j, (b j).restrictScalars ℝ ∘L ((1 / 2 : ℂ) • (ContinuousLinearMap.apply ℝ V (Pi.single j 1 : Fin n → ℂ) +
      I • ContinuousLinearMap.apply ℝ V (Pi.single j I : Fin n → ℂ))), fun D => ?_⟩
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply]
  rfl

theorem complex_eq_lem_120 (i : (Fin n → ℂ) →L[ℝ] V →L[ℂ] V) : ∃ ι : (Fin n → ℂ) →L[ℝ] V →L[ℝ] V, ∀ z v, ι z v = i z v :=
  ⟨ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ ∘L i, fun _ _ => rfl⟩

theorem aux_decl_977 (q : V →L⋆[ℂ] V →L[ℂ] ℂ) : ∃ B : V →L[ℝ] V →L[ℝ] ℂ, ∀ u v, B u v = q u v := by
  have hs : ∀ (r : ℝ) (u : V), r • u = (r : ℂ) • u := fun r u => rfl
  refine ⟨LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun u v => q u v) (fun u u' v => by simp) (fun r u v => ?_)
    (fun u v v' => by simp) (fun r u v => ?_)) ‖q‖ fun u v => q.le_opNorm₂ u v, fun u v => rfl⟩
  · rw [hs, map_smulₛₗ, Complex.conj_ofReal]
    rfl
  · rw [hs, map_smul]
    rfl

end Complex

end aux_sym_7646.aux_sym_8701.aux_sym_3065
