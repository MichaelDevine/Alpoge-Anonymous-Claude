import Proofs.Measure.MeasurableMeasureIntegrable23

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_7646.aux_sym_8701.AuxNs382

theorem aux_sym_177 {P V : Type} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] {K : Set P}
    (hK : IsCompact K) (f : P → V → ℝ) (h : V → ℝ) (hf : Continuous fun p : P × V => f p.1 p.2) (hh : Continuous h)
    (f2 : ∀ p (r : ℝ) v, f p (r • v) = r ^ 2 * f p v) (h2 : ∀ (r : ℝ) v, h (r • v) = r ^ 2 * h v)
    (pos : ∀ v ≠ 0, 0 < h v) : ∃ C, ∀ p ∈ K, ∀ v, f p v ≤ C * h v := by
  have ne : ∀ v ∈ sphere (0 : V) 1, v ≠ 0 := fun v aux_sym_6589 => ne_of_mem_sphere aux_sym_6589 one_ne_zero
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere (0 : V) 1)).bddAbove_image (f := fun p : P × V => f p.1 p.2 / h p.2)
    (hf.continuousOn.div (hh.comp continuous_snd).continuousOn fun p hp => (pos _ (ne _ hp.2)).ne')
  refine ⟨C, fun p hp v => ?_⟩
  by_cases aux_sym_6589 : v = 0
  · have e1 := f2 p 0 v
    have e2 := h2 0 v
    rw [zero_smul] at e1 e2
    rw [aux_sym_6589, e1, e2]
    simp
  · have n0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 aux_sym_6589
    have m : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
    have e : f p (‖v‖⁻¹ • v) / h (‖v‖⁻¹ • v) ≤ C := hC ⟨(p, ‖v‖⁻¹ • v), ⟨hp, m⟩, rfl⟩
    rwa [f2, h2, mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero n0)), div_le_iff₀ (pos v aux_sym_6589)] at e

variable {n : ℕ}

theorem norm_sum_eq_lem_3 (w : E n) : auxDef_9734 1 w = ∑ j, ‖w j‖ ^ 2 := by
  simp only [auxDef_9734, Matrix.one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem aux_sym_719 {A : E n →L[ℝ] E n} (h : ∀ w, auxDef_9734 1 (A w) ≤ auxDef_9734 1 w) : ‖A‖ ≤ n + 1 := by
  refine A.opNorm_le_bound (by positivity) fun w => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have h1 := h w
  rw [norm_sum_eq_lem_3, norm_sum_eq_lem_3] at h1
  have h2 : ‖A w j‖ ^ 2 ≤ ∑ j, ‖A w j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖A w j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h3 : ∑ j, ‖w j‖ ^ 2 ≤ n * ‖w‖ ^ 2 :=
    (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w j) 2).trans (by simp)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg ‖w‖), mul_nonneg n0 (sq_nonneg ‖w‖), sq_nonneg ‖w‖]

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} {y : E n}

theorem aux_lem_163 [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] (h : complexDerivNormDef_5) (hf : complexEventuallyNhdsDef_25 f y) :
    ContDiffAt ℝ ∞ f y := by
  obtain ⟨O, hO, op, m⟩ := _root_.eventually_nhds_iff.1 hf
  exact ((h (E n) F f O op fun z hz => (hO z hz).differentiableWithinAt).contDiffAt (op.mem_nhds m)).restrict_scalars ℝ

theorem aux_sym_378 [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] (hf : DifferentiableAt ℂ f y) (v : E n) :
    fderiv ℝ f y (I • v) = I • fderiv ℝ f y v := by
  rw [hf.fderiv_restrictScalars ℝ]
  exact (fderiv ℂ f y).map_smul I v

theorem aux_sym_2472 (hf : DifferentiableAt ℂ f y) (k : Fin n) : aux_decl_11 k f y = 0 := by
  have e : (Pi.single k I : E n) = I • (Pi.single k 1 : E n) := by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [aux_decl_11, e, aux_sym_378 hf, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

theorem aux_lem_10864 (T : F →L[ℂ] F) (hf : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => T (f z)) y :=
  (T.restrictScalars ℝ).contDiff.contDiffAt.comp y hf

end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : AuxNs3443 n V)

theorem eq_of_nhds_lem_5 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.aux_sym_6275 f y = G.aux_sym_6275 f' y := by
  simp only [AuxNs3443.aux_sym_6275, AuxNs3443.sumDef_89, AuxNs3443.auxDef_4781, aux_sym_874, aux_decl_11, h.fderiv_eq]

theorem deriv_eq_lem_14 : ∃ Φ : (E n →L[ℝ] V) →+ V, ∀ f y, G.auxDef_4781 f y = Φ (fderiv ℝ f y) := by
  refine ⟨AddMonoidHom.mk' (fun D => ∑ j, G.b j ((1 / 2 : ℂ) • (D (Pi.single j 1) + I • D (Pi.single j I))))
    fun D D' => ?_, fun _ _ => rfl⟩
  simp only [ContinuousLinearMap.add_apply, smul_add, map_add, Finset.sum_add_distrib]
  abel

theorem aux_eq_lem_6914 (a b c : E n) : G.aux_sym_1850 (a - b + c) = G.aux_sym_1850 a - G.aux_sym_1850 b + G.aux_sym_1850 c := by
  simp only [AuxNs3443.aux_sym_1850, smul_add, smul_sub, map_add, map_sub]
  abel

theorem aux_eq_zero_lem_1580 : G.aux_sym_1211 0 = 0 := by simp [AuxNs3443.aux_sym_1211, aux_sym_19]

variable [FiniteDimensional ℂ V]

theorem aux_sym_1319 (h2 : detNormDef) (h4 : detComplexDef_5) {B : E n →L[ℝ] E n} (hB : auxDef_5531 B) (pos : 0 < B.det) (v : V) :
    G.q (G.Γ B v) (G.σ (pull B 1) (G.Γ B v)) / (pull B 1).det = G.q v (G.σ 1 v) := by
  obtain ⟨-, -, -, -, aux_sym_1654, -⟩ := h2 n V G
  obtain ⟨-, -, -, -, -, -, -, l⟩ := h4 n V G 1 Matrix.PosDef.one
  obtain ⟨-, d, -, -, s⟩ := l B hB pos.ne'
  have hs : G.σ (pull B 1) (G.Γ B v) = G.Γ B (G.σ 1 v) := (congrArg (fun T : V →L[ℂ] V => T v) s).symm
  rw [d, Matrix.det_one, mul_one, hs, aux_sym_1654, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 pos.ne')]

theorem bound (h0 : detComplexNormDef) (h2 : detNormDef) (h4 : detComplexDef_5) (h5 : auxDef_11205) : ∃ C, ∀ (g g' : aux_sym_5046 n)
    (A : E n →L[ℝ] E n) (u : V), g.PosDef → g'.PosDef → auxDef_5531 A → (∀ w, auxDef_9734 g' (A w) ≤ auxDef_9734 g w) →
      (G.q (G.Γ A u) (G.σ g (G.Γ A u)) / g.det).re ≤ C * (G.q u (G.σ g' u) / g'.det).re := by
  obtain ⟨g1, g2, aux_sym_8244, -⟩ := h2 n V G
  obtain ⟨aux_sym_5336, aux_sym_5555, -⟩ := h0 n
  haveI : ProperSpace V := FiniteDimensional.proper ℂ V
  haveI : ProperSpace (E n →L[ℝ] E n) := FiniteDimensional.proper ℝ _
  obtain ⟨h, hh⟩ : ∃ h : V → ℝ, ∀ v, h v = (G.q v (G.σ 1 v)).re := ⟨_, fun _ => rfl⟩
  have hc : Continuous h := by
    rw [funext hh]
    exact continuous_re.comp (G.q.continuous.clm_apply (G.σ 1).continuous)
  have hom : ∀ (r : ℝ) v, h (r • v) = r ^ 2 * h v := fun r v => by
    have hs : r • v = (r : ℂ) • v := rfl
    rw [hh, hh, hs, map_smulₛₗ G.q, conj_ofReal, map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, re_ofReal_mul, re_ofReal_mul]
    ring
  obtain ⟨C, hC⟩ := aux_sym_177 (isCompact_closedBall (0 : E n →L[ℝ] E n) (n + 1)) (fun A v => h (G.Γ A v)) h
    (hc.comp ((aux_sym_8244.continuous.comp continuous_fst).clm_apply continuous_snd)) hc
    (fun A r v => by rw [← hom]; exact congrArg h ((G.Γ A).map_smul (r : ℂ) v)) hom
    fun v aux_sym_6589 => by rw [hh]; exact (h5 n V G 1 Matrix.PosDef.one).2.2.1 v aux_sym_6589
  refine ⟨C, fun g g' A u hg hg' _ le => ?_⟩
  obtain ⟨-, -, B, aux_sym_10649, h_step_35810, -, e1, e2, pB, rfl⟩ := aux_sym_5555 g hg
  obtain ⟨-, -, B', h_step_40375, h_step_53177, -, -, h_step_21217, h_step_55528, rfl⟩ := aux_sym_5555 g' hg'
  have ap : ∀ (X Y : E n →L[ℝ] E n) (v : V), G.Γ Y (G.Γ X v) = G.Γ (X ∘L Y) v := fun X Y v =>
    (congrArg (fun T : V →L[ℂ] V => T v) (g2 X Y)).symm
  obtain ⟨v, rfl⟩ : ∃ v, u = G.Γ B' v := ⟨G.Γ h_step_40375 u, by rw [ap, h_step_21217, g1]; rfl⟩
  have e : G.Γ A (G.Γ B' v) = G.Γ B (G.Γ ((B' ∘L A) ∘L aux_sym_10649) v) := by
    rw [ap, ap, ContinuousLinearMap.comp_assoc _ aux_sym_10649, e2, ContinuousLinearMap.comp_id]
  rw [e, aux_sym_1319 G h2 h4 h_step_35810 pB, aux_sym_1319 G h2 h4 h_step_53177 h_step_55528, ← hh, ← hh]
  refine hC _ (mem_closedBall_zero_iff.2 (aux_sym_719 fun w => ?_)) v
  have l := le (aux_sym_10649 w)
  rw [((aux_sym_5336 B h_step_35810).2.2.2.2.2 1).2.1, ((aux_sym_5336 B' h_step_53177).2.2.2.2.2 1).2.1,
    show B (aux_sym_10649 w) = w from congrArg (fun T : E n →L[ℝ] E n => T w) e1] at l
  exact l

theorem aux_eq_lem_468 (h3 : complexSumDef_33) {A : E n →L[ℝ] E n} (hA : auxDef_5531 A) (v : V) : G.Γ A (G.N v) = G.N (G.Γ A v) := by
  obtain ⟨-, -, -, aux_sym_5663, aux_sym_6133, -⟩ := h3 n V G
  have e := (aux_sym_5663 A (aux_sym_5531 n) (aux_sym_5531 n) (ContinuousLinearMap.ext fun y => (hA y).symm)).1
  rw [aux_sym_6133, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul]
  exact congrArg (fun T : V →L[ℂ] V => -I • T v) e

theorem complex_eq_lem_84 (h : complexDerivSumDef) {f : E n → V} {y : E n} (hf : ContDiffAt ℝ ∞ f y) :
    (2 : ℂ) • G.auxDef_4781 f y = G.aux_sym_6275 f y - G.N (G.aux_sym_6275 f y) + G.aux_sym_6275 (fun z => G.N (f z)) y := by
  obtain ⟨-, -, -, -, e, -⟩ := h n V G f y hf
  have e' : G.aux_sym_6275 f y = G.sumDef_89 f y + G.auxDef_4781 f y := rfl
  linear_combination (norm := module) e - e'

theorem aux_lem_25954 (h3 : complexSumDef_33) {W : E n → E n} {f : E n → V} {y : E n} (hW : ContDiffAt ℝ ∞ W y) (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun z => G.aux_sym_1850 (W z) (f z)) y := by
  have h_step_43914 : ∀ w, G.aux_sym_1850 w = ∑ j, w j • G.a' j := fun w => ((h3 n V G).1 0 w).2.2.2
  simp only [h_step_43914, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.1 hW j).smul (aux_lem_10864 (G.a' j) hf)

theorem split (h2 : detNormDef) (h3 : complexSumDef_33) (c : ℂ) {A : E n →L[ℝ] E n} (hA : auxDef_5531 A) (w W W' : E n) (v : V) :
    c • G.Γ A (G.aux_sym_1850 w v) =
      ∑ j, (c * (w - A W + W') j) • G.Γ A (G.a' j v) + G.aux_sym_1850 W (c • G.Γ A v) - c • G.Γ A (G.aux_sym_1850 W' v) := by
  have e1 : ∑ j, (c * (w - A W + W') j) • G.Γ A (G.a' j v) = c • G.Γ A (G.aux_sym_1850 (w - A W + W') v) := by
    rw [((h3 n V G).1 0 (w - A W + W')).2.2.2, ContinuousLinearMap.sum_apply, map_sum, Finset.smul_sum]
    simp only [ContinuousLinearMap.smul_apply, map_smul, mul_smul]
  have e2 : G.Γ A (G.aux_sym_1850 (A W) v) = G.aux_sym_1850 W (G.Γ A v) :=
    congrArg (fun T : V →L[ℂ] V => T v) (((h2 n V G).2.2.2.2.2 A hA).2.2.1 W)
  rw [e1, aux_eq_lem_6914, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, map_add, map_sub, e2, map_smul]
  module

variable (hO : complexDerivNormDef_5) (h3 : complexSumDef_33) (hD : complexDerivSumDef) (hN : derivDef_7) {τ : E n → E n} {y : E n} (hτ : complexEventuallyNhdsDef_25 τ y)
include hO h3 hD hN hτ

theorem deriv_eq_lem_23 {f : E n → V} (hf : ContDiffAt ℝ ∞ f (τ y)) :
    G.auxDef_4781 (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y = G.Γ (fderiv ℝ τ y) (G.auxDef_4781 f (τ y)) := by
  have sτ := aux_lem_163 hO hτ
  have n1 := hN n V G f τ y sτ hf
  have aux_sym_6544 := hN n V G _ τ y sτ (aux_lem_10864 G.N hf)
  have ev : (fun z => G.N (G.Γ (fderiv ℝ τ z) (f (τ z)))) =ᶠ[𝓝 y] fun z => G.Γ (fderiv ℝ τ z) (G.N (f (τ z))) :=
    hτ.mono fun z hz => (aux_eq_lem_468 G h3 (aux_sym_378 hz) _).symm
  refine smul_right_injective V (two_ne_zero (α := ℂ)) ?_
  change (2 : ℂ) • _ = (2 : ℂ) • _
  rw [← map_smul, complex_eq_lem_84 G hD n1.1, complex_eq_lem_84 G hD hf, eq_of_nhds_lem_5 G ev, n1.2, aux_sym_6544.2, map_add, map_sub,
    aux_eq_lem_468 G h3 (aux_sym_378 hτ.self_of_nhds)]

theorem aux_sym_110 {f : E n → V} (hf : ContDiffAt ℝ ∞ f (τ y)) {ψ : E n → ℂ} (hψ : complexEventuallyNhdsDef_25 ψ y) :
    ContDiffAt ℝ ∞ (fun z => ψ z • G.Γ (fderiv ℝ τ z) (f (τ z))) y ∧
      G.auxDef_4781 (fun z => ψ z • G.Γ (fderiv ℝ τ z) (f (τ z))) y = ψ y • G.Γ (fderiv ℝ τ y) (G.auxDef_4781 f (τ y)) := by
  have n1 := (hN n V G f τ y (aux_lem_163 hO hτ) hf).1
  have h_step_8442 := aux_lem_163 hO hψ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, e, -⟩ := hD n V G _ y n1
  refine ⟨h_step_8442.smul n1, ?_⟩
  rw [e ψ h_step_8442, deriv_eq_lem_23 G hO h3 hD hN hτ hf]
  simp only [aux_sym_2472 hψ.self_of_nhds, zero_smul, Finset.sum_const_zero, add_zero]

theorem deriv_eq_zero_of_complex_lem_3 (h2 : detNormDef) {W w W' : E n → E n} {φ : E n → ℂ} {u : E n → V} (hφ : complexEventuallyNhdsDef_25 φ y)
    (hu : ContDiffAt ℝ ∞ u (τ y)) (h0 : G.auxDef_4781 u (τ y) = 0) :
    G.auxDef_4781 (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 ∧
      (ContDiffAt ℝ ∞ W y → ContDiffAt ℝ ∞ W' (τ y) → complexEventuallyNhdsDef_25 (fun z => w z - fderiv ℝ τ z (W z) + W' (τ z)) y →
        ContDiffAt ℝ ∞ (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.aux_sym_1850 (w z) (u (τ z)))) y ∧
        G.auxDef_4781 (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.aux_sym_1850 (w z) (u (τ z)))) y =
          G.aux_sym_1211 (fderiv ℝ W y) (φ y • G.Γ (fderiv ℝ τ y) (u (τ y))) -
            φ y • G.Γ (fderiv ℝ τ y) (G.aux_sym_1211 (fderiv ℝ W' (τ y)) (u (τ y)))) := by
  have aux_sym_5270 := aux_sym_110 G hO h3 hD hN hτ hu hφ
  have z0 : G.auxDef_4781 (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 := by rw [aux_sym_5270.2, h0, map_zero, smul_zero]
  refine ⟨z0, fun hW hW' hH => ?_⟩
  have hj : ∀ j, complexEventuallyNhdsDef_25 (fun z => φ z * (w z - fderiv ℝ τ z (W z) + W' (τ z)) j) y := fun j =>
    (Eventually.and hφ hH).mono fun z hz => hz.1.mul (differentiableAt_pi.1 hz.2 j)
  have bu : ∀ X : E n → E n, ContDiffAt ℝ ∞ X (τ y) →
      G.auxDef_4781 (fun z => G.aux_sym_1850 (X z) (u z)) (τ y) = G.aux_sym_1211 (fderiv ℝ X (τ y)) (u (τ y)) := fun X hX => by
    have e := ((hD n V G u (τ y) hu).2.2.2.2.2.2.2.2.2.2.2 X hX).1
    rwa [h0, map_zero, add_zero] at e
  have aux_sym_10368 : ∀ j, G.auxDef_4781 (fun x => G.a' j (u x)) (τ y) = 0 := fun j => by
    have e := bu (fun _ => Pi.single j 1) contDiffAt_const
    rw [(hasFDerivAt_const _ _).fderiv, aux_eq_zero_lem_1580] at e
    exact e
  have T1 := fun j => aux_sym_110 G hO h3 hD hN hτ (aux_lem_10864 (G.a' j) hu) (hj j)
  have h_step_45043 := aux_lem_25954 G h3 hW aux_sym_5270.1
  have aux_sym_1183 := ((hD n V G _ y aux_sym_5270.1).2.2.2.2.2.2.2.2.2.2.2 W hW).1
  rw [z0, map_zero, add_zero] at aux_sym_1183
  have aux_sym_6445 := aux_sym_110 G hO h3 hD hN hτ (aux_lem_25954 G h3 hW' hu) hφ
  rw [bu W' hW'] at aux_sym_6445
  have ev : (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.aux_sym_1850 (w z) (u (τ z)))) =ᶠ[𝓝 y] fun z =>
      ∑ j, (φ z * (w z - fderiv ℝ τ z (W z) + W' (τ z)) j) • G.Γ (fderiv ℝ τ z) (G.a' j (u (τ z))) +
        G.aux_sym_1850 (W z) (φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) - φ z • G.Γ (fderiv ℝ τ z) (G.aux_sym_1850 (W' (τ z)) (u (τ z))) :=
    hτ.mono fun z hz => split G h2 h3 _ (aux_sym_378 hz) _ _ _ _
  refine ⟨(((ContDiffAt.sum fun j _ => (T1 j).1).add h_step_45043).sub aux_sym_6445.1).congr_of_eventuallyEq ev, ?_⟩
  obtain ⟨Φ, hΦ⟩ := deriv_eq_lem_14 G
  have D := (((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => ((T1 j).1.differentiableAt (by simp)).hasFDerivAt).fun_add
    (h_step_45043.differentiableAt (by simp)).hasFDerivAt).fun_sub (aux_sym_6445.1.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hΦ, ev.fderiv_eq, D, map_sub, map_add, map_sum, ← hΦ, ← hΦ, aux_sym_1183, aux_sym_6445.2,
    Finset.sum_eq_zero fun j _ => by rw [← hΦ, (T1 j).2, aux_sym_10368, map_zero, smul_zero], zero_add]

end aux_sym_7646.aux_sym_8701.AuxNs382
