import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace Arithmetic2.Hyperbolic

section ArtinGaloisNs2378

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private lemma integrable_deriv_norm_eq_lem {g : ℂ → E} {h : ℂ → ℝ} (hh : IntegrableOn h (ball 0 1))
    (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv g z‖ ^ 2 ≤ h z) :
    IntegrableOn (fun z => ‖deriv g z‖ ^ 2) (ball 0 1) := by
  refine Integrable.mono' hh ((aestronglyMeasurable_deriv g _).norm.pow 2) ?_
  refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact hle z hz

omit [CompleteSpace E] in
private lemma convex_measure_eq_lem_2134 (c : E) : ConvexMeasureAlgebraNs (fun _ : ℂ => c) := by
  refine ⟨continuousOn_const, differentiableOn_const c, ?_⟩
  simp only [deriv_const', norm_zero]
  exact integrableOn_zero.congr_fun (fun z _ => by simp) measurableSet_ball

omit [CompleteSpace E] in
private lemma ConvexMeasureAlgebraNs.norm_eq_lem_6 {f : ℂ → E} (hf : ConvexMeasureAlgebraNs f) (L : E →L[ℂ] F) : ConvexMeasureAlgebraNs (fun z => L (f z)) := by
  refine ⟨L.continuous.comp_continuousOn hf.1, L.differentiable.comp_differentiableOn hf.2.1, ?_⟩
  refine integrable_deriv_norm_eq_lem (hf.2.2.const_mul (‖L‖ ^ 2)) fun z hz => ?_
  have hd := (hf.2.1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have : HasDerivAt (fun w => L (f w)) (L (deriv f z)) z := L.hasFDerivAt.comp_hasDerivAt z hd
  rw [this.deriv, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2

private lemma convex_measure_le_lem_2074 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c ≤ a + b) (hc : 0 ≤ c) :
    c ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma ConvexMeasureAlgebraNs.add {f g : ℂ → E} (hf : ConvexMeasureAlgebraNs f) (hg : ConvexMeasureAlgebraNs g) : ConvexMeasureAlgebraNs (fun z => f z + g z) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  refine integrable_deriv_norm_eq_lem ((hf.2.2.const_mul 2).add (hg.2.2.const_mul 2)) fun z hz => ?_
  have hfz := hf.2.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have h_ne_zero_hyp_186 := hg.2.1.differentiableAt (isOpen_ball.mem_nhds hz)
  rw [show deriv (fun w => f w + g w) z = deriv f z + deriv g z from (hfz.hasDerivAt.add h_ne_zero_hyp_186.hasDerivAt).deriv]
  exact convex_measure_le_lem_2074 (norm_nonneg _) (norm_nonneg _) (norm_add_le _ _) (norm_nonneg _)

private lemma ConvexMeasureAlgebraNs.core_arithmetic_prop_lem_12 {f g : ℂ → E} (hf : ConvexMeasureAlgebraNs f) (hg : ConvexMeasureAlgebraNs g) : ConvexMeasureAlgebraNs (fun z => f z - g z) := by
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, ?_⟩
  refine integrable_deriv_norm_eq_lem ((hf.2.2.const_mul 2).add (hg.2.2.const_mul 2)) fun z hz => ?_
  have hfz := hf.2.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have h_ne_zero_hyp_186 := hg.2.1.differentiableAt (isOpen_ball.mem_nhds hz)
  rw [show deriv (fun w => f w - g w) z = deriv f z - deriv g z from (hfz.hasDerivAt.sub h_ne_zero_hyp_186.hasDerivAt).deriv]
  exact convex_measure_le_lem_2074 (norm_nonneg _) (norm_nonneg _) (norm_sub_le _ _) (norm_nonneg _)

private lemma ConvexMeasureAlgebraNs.convex_measure_eq_lem_12 {f : ℂ → E} (hf : ConvexMeasureAlgebraNs f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ConvexMeasureAlgebraNs (fun z => f (r * z)) := by
  rcases hr1.eq_or_lt with rfl | hr1
  · simpa using hf
  set s : Set ℂ := (fun z => (r : ℂ) * z) ⁻¹' ball 0 1 with h_step_hyp_21154
  have hs : IsOpen s := isOpen_ball.preimage (continuous_const.mul continuous_id)
  have hsub : closedBall (0 : ℂ) 1 ⊆ s := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    simp only [h_step_hyp_21154, mem_preimage, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    nlinarith [norm_nonneg z]
  have hd : DifferentiableOn ℂ (fun z => f (r * z)) s :=
    hf.2.1.comp ((differentiable_const _).mul differentiable_id).differentiableOn fun z hz => hz
  refine ⟨hd.continuousOn.mono hsub, hd.mono (ball_subset_closedBall.trans hsub), ?_⟩
  have hc : ContinuousOn (deriv fun z => f (r * z)) (closedBall 0 1) :=
    ((hd.contDiffOn (n := 1) hs).continuousOn_deriv_of_isOpen hs le_rfl).mono hsub
  exact ((hc.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

end ArtinGaloisNs2378

section Algebra

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private lemma ConvexMeasureAlgebraNs.mul {f g : ℂ → A} (hf : ConvexMeasureAlgebraNs f) (hg : ConvexMeasureAlgebraNs g) : ConvexMeasureAlgebraNs (fun z => f z * g z) := by
  refine ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1, ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.1
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.1
  refine integrable_deriv_norm_eq_lem
    ((hf.2.2.const_mul (2 * K ^ 2)).add (hg.2.2.const_mul (2 * M ^ 2))) fun z hz => ?_
  have hfz := hf.2.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have h_ne_zero_hyp_186 := hg.2.1.differentiableAt (isOpen_ball.mem_nhds hz)
  have deriv_card_coeff_prop_lem := ball_subset_closedBall hz
  have prop_fld_1538 : 0 ≤ M := (norm_nonneg _).trans (hM z deriv_card_coeff_prop_lem)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK z deriv_card_coeff_prop_lem)
  rw [show deriv (fun w => f w * g w) z = deriv f z * g z + f z * deriv g z from
    (hfz.hasDerivAt.mul h_ne_zero_hyp_186.hasDerivAt).deriv]
  have h1 : ‖deriv f z * g z‖ ≤ ‖deriv f z‖ * K :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hK z deriv_card_coeff_prop_lem) (norm_nonneg _))
  have h2 : ‖f z * deriv g z‖ ≤ M * ‖deriv g z‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hM z deriv_card_coeff_prop_lem) (norm_nonneg _))
  have := convex_measure_le_lem_2074 (mul_nonneg (norm_nonneg _) hK0) (mul_nonneg prop_fld_1538 (norm_nonneg _))
    ((norm_add_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _)
  have e1 : (‖deriv f z‖ * K) ^ 2 = K ^ 2 * ‖deriv f z‖ ^ 2 := by ring
  have e2 : (M * ‖deriv g z‖) ^ 2 = M ^ 2 * ‖deriv g z‖ ^ 2 := by ring
  simp only [Pi.add_apply]
  linarith

private lemma ConvexMeasureAlgebraNs.inverse {f : ℂ → A} (hf : ConvexMeasureAlgebraNs f) (hu : ∀ z ∈ closedBall (0 : ℂ) 1, IsUnit (f z)) :
    ConvexMeasureAlgebraNs (fun z => Ring.inverse (f z)) := by
  have hcont : ContinuousOn (fun z => Ring.inverse (f z)) (closedBall 0 1) := fun z hz => by
    obtain ⟨u, hu'⟩ := hu z hz
    have := NormedRing.inverse_continuousAt u
    rw [hu'] at this
    exact this.comp_continuousWithinAt (hf.1 z hz)
  have diff_deriv_eq_lem_12 : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun w => Ring.inverse (f w))
      (-(Ring.inverse (f z) * deriv f z * Ring.inverse (f z))) z := fun z hz => by
    obtain ⟨u, hu'⟩ := hu z (ball_subset_closedBall hz)
    have hd := (hf.2.1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h0 := hasFDerivAt_ringInverse (𝕜 := ℂ) u
    rw [← Ring.inverse_unit u, hu'] at h0
    exact (h0.comp_hasDerivAt z hd).congr_deriv (by simp [ContinuousLinearMap.mulLeftRight_apply])
  refine ⟨hcont, fun z hz => (diff_deriv_eq_lem_12 z hz).differentiableAt.differentiableWithinAt, ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
  refine integrable_deriv_norm_eq_lem (hf.2.2.const_mul (M ^ 4)) fun z hz => ?_
  have deriv_card_coeff_prop_lem := ball_subset_closedBall hz
  have prop_fld_1538 : 0 ≤ M := (norm_nonneg _).trans (hM z deriv_card_coeff_prop_lem)
  rw [(diff_deriv_eq_lem_12 z hz).deriv, norm_neg]
  have h : ‖Ring.inverse (f z) * deriv f z * Ring.inverse (f z)‖ ≤ M * ‖deriv f z‖ * M := by
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hM z deriv_card_coeff_prop_lem) (norm_nonneg _))) (hM z deriv_card_coeff_prop_lem) (norm_nonneg _) ?_)
    exact mul_nonneg prop_fld_1538 (norm_nonneg _)
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [h', sq_nonneg M, sq_nonneg (‖deriv f z‖)]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
private lemma convex_measure_eq_lem_5880 {p q : A} (hp : p * p = p) (hq : q * q = q) :
    q * (q * p + (1 - q) * (1 - p)) = (q * p + (1 - q) * (1 - p)) * p := by
  have hq' : q * (1 - q) = 0 := by rw [mul_sub, mul_one, hq, sub_self]
  have hp' : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have h1 : q * ((1 - q) * (1 - p)) = 0 := by rw [← mul_assoc, hq', zero_mul]
  have h2 : (1 - q) * (1 - p) * p = 0 := by rw [mul_assoc, hp', mul_zero]
  rw [mul_add, h1, add_mul, h2, ← mul_assoc, hq, mul_assoc, hp]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
private lemma convex_measure_eq_lem_7352 {p q : A} (hp : p * p = p) :
    q * p + (1 - q) * (1 - p) = 1 - (p - q) * (p + p - 1) := by
  have : (p - q) * (p + p - 1) = p * p + p * p - p - q * p - q * p + q := by noncomm_ring
  rw [this, hp]
  noncomm_ring

omit [NormedAlgebra ℂ A] in
private lemma convex_measure_prop_of_norm_lem {p q : A} (hp : p * p = p) {K : ℝ} (hK : 2 * ‖p‖ + ‖(1 : A)‖ ≤ K)
    (hpq : ‖p - q‖ * K < 1) : IsUnit (q * p + (1 - q) * (1 - p)) := by
  rw [convex_measure_eq_lem_7352 hp]
  have hle : ‖(p - q) * (p + p - 1)‖ < 1 := by
    refine lt_of_le_of_lt ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) hpq
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_add_le p p]
  exact ⟨Units.oneSub _ hle, Units.val_oneSub _ hle⟩

private def IsAbsMemPred22 (T : ℕ → ℂ → A) : ℕ → ℂ → A
  | 0 => fun _ => 1
  | i + 1 => fun z => T i z * IsAbsMemPred22 T i z

private theorem convex_measure_mem_lem_180 (P : ℂ → A) (hP : ConvexMeasureAlgebraNs P)
    (coreArithmeticDef_2274 : ∀ z ∈ closedBall (0 : ℂ) 1, P z * P z = P z) :
    ∃ U W : ℂ → A, ConvexMeasureAlgebraNs U ∧ ConvexMeasureAlgebraNs W ∧ ∀ z ∈ closedBall (0 : ℂ) 1, W z * U z = 1 ∧ P z * U z = U z * P 0 := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hP.1
  set K : ℝ := 2 * |M| + ‖(1 : A)‖ + 1 with h_step_hyp_22068
  have hK : 0 < K := by positivity
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hP.1) (1 / K) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm0 : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 1 / δ).trans hm
  have h_step_hyp_45270 : 1 / (m : ℝ) < δ := by
    rw [div_lt_iff₀ hm0]; rw [div_lt_iff₀ hδ] at hm; linarith
  set t : ℕ → ℝ := fun i => min (i / m) 1 with h_step_hyp_29808
  have matrix_linear_exists_lem_1318 : ∀ i, 0 ≤ t i := fun i => le_min (by positivity) zero_le_one
  have core_arithmetic_eq_lem_1284 : ∀ i, t i ≤ 1 := fun i => min_le_right _ _
  have h_abs_hyp_20 : ∀ i, |t (i + 1) - t i| ≤ 1 / m := fun i => by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp only [sub_self, abs_zero]
    rw [max_le_iff]
    refine ⟨le_of_eq ?_, by positivity⟩
    rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_pos (by positivity)]
  have hmem : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, (t i : ℂ) * z ∈ closedBall (0 : ℂ) 1 := fun i z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (matrix_linear_exists_lem_1318 i)]
    nlinarith [matrix_linear_exists_lem_1318 i, core_arithmetic_eq_lem_1284 i, norm_nonneg z]
  set Q : ℕ → ℂ → A := fun i z => P (t i * z) with h_step_hyp_17932
  set T : ℕ → ℂ → A := fun i z => Q (i + 1) z * Q i z + (1 - Q (i + 1) z) * (1 - Q i z)
  have h_step_hyp_34658 : ∀ i, ConvexMeasureAlgebraNs (Q i) := fun i => hP.convex_measure_eq_lem_12 (matrix_linear_exists_lem_1318 i) (core_arithmetic_eq_lem_1284 i)
  have h_mem_hyp_3374 : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, Q i z * Q i z = Q i z := fun i z hz => coreArithmeticDef_2274 _ (hmem i z hz)
  have h_step_hyp_25846 : ∀ i, ConvexMeasureAlgebraNs (T i) := fun i =>
    ((h_step_hyp_34658 (i + 1)).mul (h_step_hyp_34658 i)).add
      (((convex_measure_eq_lem_2134 1).core_arithmetic_prop_lem_12 (h_step_hyp_34658 (i + 1))).mul ((convex_measure_eq_lem_2134 1).core_arithmetic_prop_lem_12 (h_step_hyp_34658 i)))
  have h_mem_hyp_4104 : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, IsUnit (T i z) := fun i z hz => by
    refine convex_measure_prop_of_norm_lem (h_mem_hyp_3374 i z hz) (K := K) ?_ ?_
    · have := hM _ (hmem i z hz)
      simp only [h_step_hyp_17932, h_step_hyp_22068]
      linarith [le_abs_self M]
    · have hd : dist ((t (i + 1) : ℂ) * z) (t i * z) < δ := by
        rw [dist_eq_norm, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [mem_closedBall_zero_iff] at hz
        calc |t (i + 1) - t i| * ‖z‖ ≤ 1 / m * 1 :=
              mul_le_mul (h_abs_hyp_20 i) hz (norm_nonneg _) (by positivity)
          _ < δ := by rw [mul_one]; exact h_step_hyp_45270
      have := hunif _ (hmem (i + 1) z hz) _ (hmem i z hz) hd
      rw [dist_eq_norm, ← norm_neg, neg_sub] at this
      calc ‖Q i z - Q (i + 1) z‖ * K < 1 / K * K := mul_lt_mul_of_pos_right this hK
        _ = 1 := by field_simp
  have hchain : ∀ i, ConvexMeasureAlgebraNs (IsAbsMemPred22 T i) ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      IsUnit (IsAbsMemPred22 T i z) ∧ Q i z * IsAbsMemPred22 T i z = IsAbsMemPred22 T i z * P 0 := by
    intro i
    induction i with
    | zero =>
      refine ⟨convex_measure_eq_lem_2134 1, fun z _ => ⟨isUnit_one, ?_⟩⟩
      simp [IsAbsMemPred22, h_step_hyp_17932, h_step_hyp_29808]
    | succ i ih =>
      refine ⟨(h_step_hyp_25846 i).mul ih.1, fun z hz => ⟨(h_mem_hyp_4104 i z hz).mul (ih.2 z hz).1, ?_⟩⟩
      simp only [IsAbsMemPred22]
      rw [← mul_assoc, convex_measure_eq_lem_5880 (h_mem_hyp_3374 i z hz) (h_mem_hyp_3374 (i + 1) z hz), mul_assoc, (ih.2 z hz).2,
        mul_assoc]
  refine ⟨IsAbsMemPred22 T m, fun z => Ring.inverse (IsAbsMemPred22 T m z), (hchain m).1,
    (hchain m).1.inverse fun z hz => ((hchain m).2 z hz).1, fun z hz => ⟨?_, ?_⟩⟩
  · exact Ring.inverse_mul_cancel _ ((hchain m).2 z hz).1
  · have h := ((hchain m).2 z hz).2
    have htm : t m = 1 := by simp [h_step_hyp_29808, hm0.ne']
    simpa [h_step_hyp_17932, htm] using h

end Algebra

theorem matrix_eq_lem_1632 : IsMatrixExistsPred := by
  intro N P hP coreArithmeticDef_2274
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedAlgebra
  have : CompleteSpace (Matrix (Fin N) (Fin N) ℂ) := FiniteDimensional.complete ℂ _
  let e : (Fin N → Fin N → ℂ) →L[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℂ).toLinearMap
  let e' : Matrix (Fin N) (Fin N) ℂ →L[ℂ] (Fin N → Fin N → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℂ).symm.toLinearMap
  obtain ⟨U, W, hU, hW, h⟩ := convex_measure_mem_lem_180 (fun z => e (P z)) (hP.norm_eq_lem_6 e) coreArithmeticDef_2274
  exact ⟨fun z => e' (U z), fun z => e' (W z), hU.norm_eq_lem_6 e', hW.norm_eq_lem_6 e', h⟩

end Arithmetic2.Hyperbolic
