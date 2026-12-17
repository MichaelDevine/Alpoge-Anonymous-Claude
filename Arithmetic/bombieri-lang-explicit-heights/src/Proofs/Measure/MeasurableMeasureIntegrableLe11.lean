import Proofs.General.AuxLemmas407
import Proofs.Calculus.InnerProdDerivNhdsEq

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff
open aux_sym_5167.AuxNs5459.AuxNs2360.AuxNs1311

namespace aux_sym_5167.AuxNs5459

variable {n : ℕ}

private lemma AuxNs4801.aux_le_lem_3802 {Ω K : Set (AuxStruct22 n)} {w : AuxStruct22 n → ℝ} (hw : AuxNs4801 Ω w)
    (hK : IsCompact K) (h_step_5514 : K ⊆ Ω) : ∃ b, ∀ z ∈ K, |w z| ≤ b := by
  obtain ⟨B, hB⟩ := (hw.1.mono h_step_5514).bddAbove_of_isCompact hK
  choose! β hβ using hw.2
  obtain ⟨t, aux_sym_9582, hcover⟩ := hK.elim_nhds_subcover (fun y => {z | β y ≤ w z})
    (fun y hy => hβ y (h_step_5514 hy))
  refine ⟨max B (∑ y ∈ t, |β y|), fun z hz => abs_le.2 ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hcover hz)
    have h1 : |β y| ≤ ∑ y ∈ t, |β y| := Finset.single_le_sum (fun y _ => abs_nonneg (β y)) hy
    have h2 : -|β y| ≤ β y := neg_abs_le _
    have h3 : β y ≤ w z := hzy
    linarith [le_max_right B (∑ y ∈ t, |β y|)]
  · exact (hB ⟨z, hz, rfl⟩).trans (le_max_left _ _)

private lemma AuxNs4801.measurable_indicator_lem {Ω K : Set (AuxStruct22 n)} {w : AuxStruct22 n → ℝ} (hw : AuxNs4801 Ω w)
    (hK : IsClosed K) (h_step_5514 : K ⊆ Ω) : Measurable (K.indicator w) := by
  refine measurable_of_Iio fun a => ?_
  obtain ⟨u, hu, hua⟩ := upperSemicontinuousOn_iff_preimage_Iio.1 (hw.1.mono h_step_5514) a
  have : K.indicator w ⁻¹' Iio a = (K ∩ u) ∪ (Kᶜ ∩ {_x | 0 < a}) := by
    ext x
    by_cases hx : x ∈ K
    · have := congrArg (x ∈ ·) hua
      simp only [mem_inter_iff, mem_preimage, mem_Iio, hx, true_and, eq_iff_iff] at this
      simp [hx, this]
    · simp [hx]
  rw [this]
  exact (hK.measurableSet.inter hu.measurableSet).union
    (hK.measurableSet.compl.inter (MeasurableSet.const _))

private lemma of_measurable_lem {ρ W : AuxStruct22 n → ℝ} {s b : ℝ} (hρ : AuxNs1583 ρ) (hs : 0 < s)
    (hW : Measurable W) (hb : ∀ z, |W z| ≤ b) : ContDiff ℝ 3 (aux_sym_3757 ρ s W) := by
  set g : AuxStruct22 n → ℝ := fun t => (s ^ Module.finrank ℝ (AuxStruct22 n))⁻¹ * ρ ((-s⁻¹) • t) with hg
  have h_step_43467 : HasCompactSupport ρ :=
    (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  have aux_sym_8786 : HasCompactSupport g :=
    (h_step_43467.comp_smul (neg_ne_zero.2 (inv_ne_zero hs.ne'))).mul_left
  have hgd : ContDiff ℝ 3 g :=
    contDiff_const.mul ((hρ.1.of_le (by simp)).comp (contDiff_const_smul _))
  have hWl : LocallyIntegrable W volume :=
    (locallyIntegrable_const b).mono hW.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using (hb x).trans (le_abs_self b))
  have hconv : aux_sym_3757 ρ s W = convolution g W (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    funext x
    rw [convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hg, mul_assoc]
    rw [integral_const_mul]
    have h1 := Measure.integral_comp_smul (μ := (volume : Measure (AuxStruct22 n)))
      (fun t => ρ ((-s⁻¹) • t) * W (x - t)) s
    have h2 : ∀ u : AuxStruct22 n, (-s⁻¹) • s • u = -u := fun u => by
      rw [smul_smul, neg_mul, inv_mul_cancel₀ hs.ne', neg_one_smul]
    simp only [h2] at h1
    have h3 := integral_neg_eq_self (fun u : AuxStruct22 n => ρ u * W (x + s • u)) (volume : Measure (AuxStruct22 n))
    simp only [smul_neg, ← sub_eq_add_neg] at h3
    rw [aux_sym_3757, ← h3, h1, smul_eq_mul, abs_of_pos (by positivity)]
  rw [hconv]
  exact_mod_cast aux_sym_8786.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (n := 3) hgd hWl


private lemma euclidean_dist_le_of_measurable_lem {d : ℕ} {ρ W : AuxStruct22 n → ℝ} {s b c₀ : ℝ} (hρ : AuxNs1583 ρ)
    (hW : Measurable W) (hb : ∀ z, |W z| ≤ b) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] AuxStruct22 n) (y : AuxStruct22 n)
    (h : ∀ ζ ∈ tsupport ρ, W (y + s • ζ) ≤
      ⨍ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, (W (y + s • ζ + L x) - c₀ * ‖x‖ ^ 2)) :
    aux_sym_3757 ρ s W y ≤ ⨍ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, (aux_sym_3757 ρ s W (y + L x) - c₀ * ‖x‖ ^ 2) := by
  set B := ball (0 : EuclideanSpace ℝ (Fin d)) 1
  set ν := volume.restrict B
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have h_step_31008 : Integrable ρ := hρ.1.continuous.integrable_of_hasCompactSupport
    ((isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall))
  have hq : Integrable (fun x : EuclideanSpace ℝ (Fin d) => c₀ * ‖x‖ ^ 2) ν :=
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) => c₀ * ‖x‖ ^ 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have h_step_39649 : ∀ z, ‖W z‖ ≤ b := fun z => by simpa [Real.norm_eq_abs] using hb z
  have hH : Integrable (fun p : AuxStruct22 n × EuclideanSpace ℝ (Fin d) => W (y + s • p.1 + L p.2) * (ρ p.1 * 1))
      (volume.prod ν) :=
    (h_step_31008.mul_prod (integrable_const (1 : ℝ))).bdd_mul
      (hW.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun p => h_step_39649 _)
  have hK : Integrable (fun p : AuxStruct22 n × EuclideanSpace ℝ (Fin d) => ρ p.1 * (c₀ * ‖p.2‖ ^ 2))
      (volume.prod ν) := h_step_31008.mul_prod hq
  set F : AuxStruct22 n → EuclideanSpace ℝ (Fin d) → ℝ := fun ζ x => ρ ζ * (W (y + s • ζ + L x) - c₀ * ‖x‖ ^ 2)
  have hF : Integrable (Function.uncurry F) (volume.prod ν) := by
    refine (hH.sub hK).congr (Eventually.of_forall fun p => ?_)
    simp only [F, Function.uncurry, mul_one, Pi.sub_apply]; ring
  have hinner : ∀ x, ∫ ζ, F ζ x = aux_sym_3757 ρ s W (y + L x) - c₀ * ‖x‖ ^ 2 := by
    intro x
    have h1 : Integrable (fun ζ => ρ ζ * W (y + L x + s • ζ)) := by
      simpa [mul_comm] using h_step_31008.bdd_mul (hW.comp (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun ζ => h_step_39649 (y + L x + s • ζ))
    simp only [F, mul_sub]
    rw [integral_sub (by simpa only [add_right_comm] using h1) (h_step_31008.mul_const _), integral_mul_const,
      hρ.2.2.2.1, one_mul, aux_sym_3757]
    simp only [add_right_comm]
  have hV : ∀ ζ, ρ ζ * ⨍ x in B, (W (y + s • ζ + L x) - c₀ * ‖x‖ ^ 2) =
      (volume.real B)⁻¹ * ∫ x, F ζ x ∂ν := by
    intro ζ
    rw [setAverage_eq, smul_eq_mul, integral_const_mul]; ring
  calc aux_sym_3757 ρ s W y = ∫ ζ, ρ ζ * W (y + s • ζ) := rfl
    _ ≤ ∫ ζ, (volume.real B)⁻¹ * ∫ x, F ζ x ∂ν := by
        refine integral_mono ?_ (hF.integral_prod_left.const_mul _) fun ζ => ?_
        · simpa [mul_comm] using h_step_31008.bdd_mul (hW.comp (by fun_prop)).aestronglyMeasurable
            (Eventually.of_forall fun ζ => h_step_39649 (y + s • ζ))
        · rw [← hV]
          by_cases hζ : ζ ∈ tsupport ρ
          · exact mul_le_mul_of_nonneg_left (h ζ hζ) (hρ.2.1 ζ)
          · simp [image_eq_zero_of_notMem_tsupport hζ]
    _ = ⨍ x in B, (aux_sym_3757 ρ s W (y + L x) - c₀ * ‖x‖ ^ 2) := by
        rw [integral_const_mul, integral_integral_swap hF, setAverage_eq, smul_eq_mul]
        simp only [hinner]; rfl

private lemma euclidean_dist_lt_lem {d : ℕ} (hd : 0 < d) :
    0 < ⨍ x in ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖x‖ ^ 2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, 0, fun h => by simpa using congrArg (fun v => v ⟨0, hd⟩) h⟩⟩
  have hB0 : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := measure_ball_pos _ _ one_pos
  rw [setAverage_eq, smul_eq_mul]
  refine mul_pos (inv_pos.mpr (ENNReal.toReal_pos hB0.ne' measure_ball_lt_top.ne)) ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
    (((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall)]
  refine hB0.trans_le (le_of_eq ?_)
  have : Function.support (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) ∩ ball 0 1 = ball 0 1 \ {0} := by
    ext x; simp [and_comm]
  rw [this, measure_sdiff_null (measure_singleton 0)]


private def matrixComplexDef_54 (M : Matrix (Fin n) (Fin n) ℂ) (p : Fin n × Fin 2) : AuxStruct22 n :=
  ![(1 : ℂ), I] p.2 • M p.1

private def sumDef_37 (M : Matrix (Fin n) (Fin n) ℂ) : EuclideanSpace ℝ (Fin (n * 2)) →L[ℝ] AuxStruct22 n :=
  ∑ k, (EuclideanSpace.proj k).smulRight (matrixComplexDef_54 M (finProdFinEquiv.symm k))

private lemma euclidean_eq_of_matrix_complex_lem (M : Matrix (Fin n) (Fin n) ℂ) (k : Fin (n * 2)) :
    sumDef_37 M (EuclideanSpace.single k 1) = matrixComplexDef_54 M (finProdFinEquiv.symm k) := by
  simp [sumDef_37]

private lemma euclidean_deriv_of_matrix_lem (M : Matrix (Fin n) (Fin n) ℂ) (f : AuxStruct22 n → ℝ) (z : AuxStruct22 n) :
    ∑ k, fderiv ℝ (fderiv ℝ f) z (sumDef_37 M (EuclideanSpace.single k 1)) (sumDef_37 M (EuclideanSpace.single k 1)) =
      4 * ∑ j, aux_sym_3547 f z (M j) := by
  simp only [euclidean_eq_of_matrix_complex_lem]
  rw [finProdFinEquiv.symm.sum_comp (fun p => fderiv ℝ (fderiv ℝ f) z (matrixComplexDef_54 M p) (matrixComplexDef_54 M p)),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Fin.sum_univ_two, matrixComplexDef_54, aux_sym_3547]
  ring

private lemma matrix_complex_eq_of_euclidean_lem (M : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℝ (Fin (n * 2))) :
    sumDef_37 M x = Matrix.vecMul (fun j => (x (finProdFinEquiv (j, 0)) : ℂ) + x (finProdFinEquiv (j, 1)) * I) M := by
  simp only [sumDef_37, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
  rw [← finProdFinEquiv.sum_comp]
  ext i
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, matrixComplexDef_54, Matrix.vecMul, dotProduct, Finset.sum_apply,
    Complex.real_smul, add_mul, Finset.sum_add_distrib, mul_assoc, mul_comm I]

private lemma euclidean_eq_of_matrix_det_lem (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) :
    ∃ P : AuxStruct22 n →L[ℝ] EuclideanSpace ℝ (Fin (n * 2)), (∀ x, P (sumDef_37 M x) = x) ∧ ∀ z, sumDef_37 M (P z) = z := by
  have hinj : Function.Injective (sumDef_37 M : EuclideanSpace ℝ (Fin (n * 2)) →ₗ[ℝ] AuxStruct22 n) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have aux_sym_6589 := congrArg (fun v => Matrix.vecMul v M⁻¹) ((matrix_complex_eq_of_euclidean_lem M x).symm.trans hx)
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM), Matrix.vecMul_one,
      Matrix.zero_vecMul] at aux_sym_6589
    ext k
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    have h := congrFun aux_sym_6589 j
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp at h0 h1
    fin_cases i <;> simpa
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n * 2))) = Module.finrank ℝ (AuxStruct22 n) := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  have hbij : Function.Bijective (sumDef_37 M : EuclideanSpace ℝ (Fin (n * 2)) →ₗ[ℝ] AuxStruct22 n) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  let e := (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
  exact ⟨e.symm, fun x => e.symm_apply_apply x, fun z => e.apply_symm_apply z⟩


private lemma euclidean_dist_le_of_matrix_lem (h_step_5568 : AuxNs1764) {Ω : Set (AuxStruct22 n)} {w : AuxStruct22 n → ℝ} {c : ℝ}
    (hw : AuxNs4801 Ω w) (h_step_7366 : auxDef_2736 Ω c w) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : 1 < c * ‖M.det‖ ^ 2) (z : AuxStruct22 n) {r : ℝ} (hr : 0 < r)
    (hz : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n * 2))) 1, z + r • sumDef_37 M x ∈ Ω) :
    w z ≤ ⨍ x in ball (0 : EuclideanSpace ℝ (Fin (n * 2))) 1,
      (w (z + r • sumDef_37 M x) - r ^ 2 * ‖x‖ ^ 2) := by
  have aux_sym_6395 : M.det ≠ 0 := by
    intro h
    rw [h, norm_zero] at hM
    norm_num at hM
  obtain ⟨P, hPL, hLP⟩ := euclidean_eq_of_matrix_det_lem M aux_sym_6395
  have hA : Continuous fun x : EuclideanSpace ℝ (Fin (n * 2)) => z + r • sumDef_37 M x := by fun_prop
  obtain ⟨b, hb⟩ := hw.aux_le_lem_3802 ((isCompact_closedBall 0 1).image hA)
    (by rintro _ ⟨x, hx, rfl⟩; exact hz x hx)
  have key := h_step_5568 (n * 2) (fun x => w (z + r • sumDef_37 M x) - r ^ 2 * ‖x‖ ^ 2) (-b - r ^ 2) ?_ ?_ ?_
  · simpa using key
  · have h1 : UpperSemicontinuousOn (fun x => w (z + r • sumDef_37 M x)) (closedBall 0 1) :=
      hw.1.comp hA.continuousOn (fun x hx => hz x hx)
    have h2 : UpperSemicontinuousOn (fun x : EuclideanSpace ℝ (Fin (n * 2)) => -(r ^ 2 * ‖x‖ ^ 2))
        (closedBall 0 1) := (by fun_prop : Continuous _).continuousOn.upperSemicontinuousOn
    simpa [sub_eq_add_neg] using h1.add h2
  · intro x hx
    have h1 := abs_le.mp (hb _ ⟨x, hx, rfl⟩)
    have h2 : ‖x‖ ≤ 1 := by simpa using hx
    have h3 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    nlinarith [sq_nonneg r]
  · intro x₀ hx₀ ψ hψ hmax
    set K : AuxStruct22 n →L[ℝ] EuclideanSpace ℝ (Fin (n * 2)) := r⁻¹ • P with hK
    set a : EuclideanSpace ℝ (Fin (n * 2)) := -K z with ha
    have h_step_14939 : ∀ x, a + K (z + r • sumDef_37 M x) = x := by
      intro x
      simp [a, K, map_add, map_smul, hPL, smul_smul, hr.ne']
    have h_step_1238 : ∀ z', z + r • sumDef_37 M (a + K z') = z' := by
      intro z'
      simp [a, K, map_add, map_neg, map_smul, hLP, smul_smul, hr.ne']
    have hχ : ContDiff ℝ ∞ fun x => ψ x + r ^ 2 * ‖x‖ ^ 2 :=
      hψ.add (contDiff_const.mul (contDiff_norm_sq ℝ))
    have hΨ : ContDiff ℝ ∞ fun z' => ψ (a + K z') + r ^ 2 * ‖a + K z'‖ ^ 2 :=
      hχ.comp (contDiff_const.add K.contDiff)
    have hloc : IsLocalMax (w - fun z' => ψ (a + K z') + r ^ 2 * ‖a + K z'‖ ^ 2) (z + r • sumDef_37 M x₀) := by
      have hg : ContinuousAt (fun z' => a + K z') (z + r • sumDef_37 M x₀) := by fun_prop
      have h_step_5434 : IsLocalMax ((fun x => w (z + r • sumDef_37 M x) - r ^ 2 * ‖x‖ ^ 2) - ψ)
          (a + K (z + r • sumDef_37 M x₀)) := by
        rw [h_step_14939]; exact hmax
      have h := IsLocalMax.comp_continuous (g := fun z' => a + K z') h_step_5434 hg
      have heq : (w - fun z' => ψ (a + K z') + r ^ 2 * ‖a + K z'‖ ^ 2) =
          ((fun x => w (z + r • sumDef_37 M x) - r ^ 2 * ‖x‖ ^ 2) - ψ) ∘ (fun z' => a + K z') := by
        funext z'
        simp only [Pi.sub_apply, Function.comp_apply, h_step_1238]
        ring
      rw [heq]
      exact h
    have h_step_21314 := h_step_7366 _ (hz x₀ (ball_subset_closedBall hx₀)) _ hΨ hloc M hM
    have hsum := euclidean_deriv_of_matrix_lem M (fun z' => ψ (a + K z') + r ^ 2 * ‖a + K z'‖ ^ 2)
      (z + r • sumDef_37 M x₀)
    have h_step_12338 : ∀ k, fderiv ℝ (fderiv ℝ fun z' => ψ (a + K z') + r ^ 2 * ‖a + K z'‖ ^ 2)
        (z + r • sumDef_37 M x₀) (sumDef_37 M (EuclideanSpace.single k 1)) (sumDef_37 M (EuclideanSpace.single k 1)) =
        r⁻¹ * r⁻¹ * (fderiv ℝ (fderiv ℝ ψ) x₀ (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) +
          2 * r ^ 2) := by
      intro k
      have h1 := deriv_eq_lem_4 (χ := fun x => ψ x + r ^ 2 * ‖x‖ ^ 2) a K
        (x := z + r • sumDef_37 M x₀) (by rw [h_step_14939]; exact hχ.contDiffAt.of_le (by norm_num))
        (sumDef_37 M (EuclideanSpace.single k 1)) (sumDef_37 M (EuclideanSpace.single k 1))
      have hKL : K (sumDef_37 M (EuclideanSpace.single k 1)) = r⁻¹ • EuclideanSpace.single k 1 := by
        simp [K, hPL]
      rw [h_step_14939, hKL] at h1
      rw [h1]
      have h2 := deriv_lem_15 (f := ψ) (g := fun x => r ^ 2 * ‖x‖ ^ 2) (x := x₀)
        (hψ.contDiffAt.of_le (by norm_num))
        ((contDiff_const.mul (contDiff_norm_sq ℝ) :
          ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin (n * 2)) => r ^ 2 * ‖x‖ ^ 2).contDiffAt.of_le (by norm_num))
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
      simp only [map_smul, smul_apply, smul_eq_mul] at h2 ⊢
      rw [h2, deriv_norm_eq_lem]
      simp
      ring
    simp_rw [h_step_12338, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    have hS : 4 * (n : ℝ) ≤ r⁻¹ * r⁻¹ * (∑ k, fderiv ℝ (fderiv ℝ ψ) x₀ (EuclideanSpace.single k 1)
        (EuclideanSpace.single k 1)) + 4 * n := by
      have : r⁻¹ * r⁻¹ * ((∑ k : Fin (n * 2), fderiv ℝ (fderiv ℝ ψ) x₀ (EuclideanSpace.single k 1)
          (EuclideanSpace.single k 1)) + ∑ _k : Fin (n * 2), 2 * r ^ 2) = r⁻¹ * r⁻¹ * (∑ k,
          fderiv ℝ (fderiv ℝ ψ) x₀ (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) + 4 * n := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring
      linarith
    have h0 : 0 ≤ r⁻¹ * r⁻¹ * ∑ k, fderiv ℝ (fderiv ℝ ψ) x₀ (EuclideanSpace.single k 1)
        (EuclideanSpace.single k 1) := by linarith
    exact (mul_nonneg_iff_of_pos_left (by positivity)).mp h0

theorem aux_lem_27722 : AuxNs2360 := by
  intro _ h_step_5568 n Ω w ρ c _ hw h_step_7366 hρ s hs y aux_sym_3988 M hM
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨b, hb⟩ := hw.aux_le_lem_3802 (isCompact_closedBall y s) aux_sym_3988
  set W := (closedBall y s).indicator w with h_step_33335
  have h_step_52881 : Measurable W := hw.measurable_indicator_lem isClosed_closedBall aux_sym_3988
  have aux_sym_989 : 0 ≤ b := (abs_nonneg _).trans (hb y (mem_closedBall_self hs.le))
  have h_step_39649 : ∀ z, |W z| ≤ b := by
    intro z
    by_cases hz : z ∈ closedBall y s
    · simpa [W, hz] using hb z hz
    · simpa [W, hz] using aux_sym_989
  obtain ⟨a₀, ha₁, h_step_46347⟩ := exists_lt_subset_ball (isClosed_tsupport ρ) hρ.2.2.1
  set a := max a₀ 0 with ha
  have ha0 : 0 ≤ a := le_max_right _ _
  have aux_sym_4153 : a < 1 := max_lt ha₁ one_pos
  have h_step_30364 : tsupport ρ ⊆ ball 0 a := h_step_46347.trans (ball_subset_ball (le_max_left _ _))
  have hsa : 0 < s * (1 - a) := by nlinarith
  set G := aux_sym_3757 ρ s W with h_step_15761
  have hG : ContDiff ℝ 3 G := of_measurable_lem hρ hs h_step_52881 h_step_39649
  have h_step_42453 : ∀ y', dist y' y < s * (1 - a) → ∀ ζ ∈ tsupport ρ, y' + s • ζ ∈ ball y s := by
    intro y' hy' ζ hζ
    have h_step_29215 : ‖ζ‖ < a := by simpa using h_step_30364 hζ
    rw [mem_ball, dist_eq_norm]
    calc ‖y' + s • ζ - y‖ ≤ ‖y' - y‖ + ‖s • ζ‖ := by rw [add_sub_right_comm]; exact norm_add_le _ _
      _ ≤ ‖y' - y‖ + s * a := by
        rw [norm_smul, Real.norm_of_nonneg hs.le]; gcongr
      _ < s * (1 - a) + s * a := by rw [← dist_eq_norm]; linarith
      _ = s := by ring
  have aux_sym_398 : aux_sym_3757 ρ s w =ᶠ[𝓝 y] G := by
    filter_upwards [ball_mem_nhds y hsa] with y' hy'
    simp only [G, aux_sym_3757]
    congr 1
    funext ζ
    by_cases hζ : ζ ∈ tsupport ρ
    · simp [W, indicator_of_mem (ball_subset_closedBall (h_step_42453 y' hy' ζ hζ))]
    · simp [image_eq_zero_of_notMem_tsupport hζ]
  have h_step_2902 : ∀ v, aux_sym_3547 (aux_sym_3757 ρ s w) y v = aux_sym_3547 G y v := by
    intro v
    simp only [aux_sym_3547, aux_sym_398.fderiv.fderiv_eq]
  simp only [h_step_2902]
  by_contra hlt
  push Not at hlt
  set L := sumDef_37 M with hL
  have hD : Continuous (fderiv ℝ (fderiv ℝ G)) :=
    (hG.fderiv_right (m := 2) (by norm_num)).continuous_fderiv (by norm_num)
  set Φ : EuclideanSpace ℝ (Fin (n * 2)) → ℝ := fun x => ∑ k, fderiv ℝ (fderiv ℝ G) (y + L x)
    (L (EuclideanSpace.single k 1)) (L (EuclideanSpace.single k 1)) with hΦ
  have h_step_6692 : Φ 0 = 4 * ∑ j, aux_sym_3547 G y (M j) := by
    simp [Φ, L, euclidean_deriv_of_matrix_lem]
  have h_step_7858 : Continuous Φ := by
    refine continuous_finsetSum _ fun k _ => ?_
    exact ((hD.comp (continuous_const.add L.continuous)).clm_apply continuous_const).clm_apply
      continuous_const
  set β : ℝ := (Φ 0 + 4 * n) / (8 * n) with hβ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h_step_10953 : β < 1 := by
    rw [hβ, div_lt_one (by positivity)]; linarith
  have h_step_27111 : Φ 0 < 4 * n * β := by
    rw [hβ]; field_simp; linarith
  obtain ⟨δ, hδ, h_step_31988⟩ : ∃ δ > 0, ∀ x, dist x 0 < δ → Φ x < 4 * n * β :=
    Metric.eventually_nhds_iff.mp (h_step_7858.continuousAt.eventually (gt_mem_nhds h_step_27111))
  set r := min (δ / 2) (s * (1 - a) / (2 * (‖L‖ + 1))) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have h_step_54832 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n * 2))) 1, ‖r • L x‖ < s * (1 - a) := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := by simpa using hx
    have h1 : ‖L x‖ ≤ ‖L‖ := by simpa using L.le_opNorm_of_le hx1
    have h2 : r ≤ s * (1 - a) / (2 * (‖L‖ + 1)) := min_le_right _ _
    have h3 : r * (2 * (‖L‖ + 1)) ≤ s * (1 - a) := by
      rwa [le_div_iff₀ (by positivity)] at h2
    rw [norm_smul, Real.norm_of_nonneg hr0.le]
    nlinarith [norm_nonneg (L x), norm_nonneg L]
  have h_step_31760 : ∀ ζ ∈ tsupport ρ, W (y + s • ζ) ≤ ⨍ x in ball (0 : EuclideanSpace ℝ (Fin (n * 2))) 1,
      (W (y + s • ζ + (r • L) x) - r ^ 2 * ‖x‖ ^ 2) := by
    intro ζ hζ
    have aux_sym_7472 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n * 2))) 1, y + s • ζ + r • L x ∈ ball y s := by
      intro x hx
      have := h_step_42453 (y + r • L x) (by simpa [dist_eq_norm] using h_step_54832 x hx) ζ hζ
      simpa [add_right_comm] using this
    have h1 := euclidean_dist_le_of_matrix_lem h_step_5568 hw h_step_7366 M hM (y + s • ζ) hr0
      (fun x hx => aux_sym_3988 (ball_subset_closedBall (aux_sym_7472 x hx)))
    have aux_sym_6200 : W (y + s • ζ) = w (y + s • ζ) :=
      indicator_of_mem (ball_subset_closedBall (by simpa using aux_sym_7472 0 (by simp))) w
    rw [aux_sym_6200]
    refine h1.trans (le_of_eq ?_)
    refine setAverage_congr_fun measurableSet_ball (Eventually.of_forall fun x hx => ?_)
    simp only [smul_apply]
    congr 1
    exact (indicator_of_mem (ball_subset_closedBall (aux_sym_7472 x (ball_subset_closedBall hx))) w).symm
  have h_step_48856 := euclidean_dist_le_of_measurable_lem hρ h_step_52881 h_step_39649 (r • L) y h_step_31760
  have h_step_21754 : Continuous fun x : EuclideanSpace ℝ (Fin (n * 2)) => G (y + (r • L) x) :=
    hG.continuous.comp (by fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n * 2))) 1).exists_bound_of_continuousOn
    ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin (n * 2)) => β * r ^ 2 * ‖x‖ ^ 2).sub
      h_step_21754).continuousOn
  have h_step_40778 := h_step_5568 (n * 2) (fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) (-C) ?_ ?_ ?_
  rotate_left
  · exact ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin (n * 2)) => β * r ^ 2 * ‖x‖ ^ 2).sub
      h_step_21754).continuousOn.upperSemicontinuousOn
  · intro x hx
    have := hC x hx
    simp only [Pi.sub_apply, Real.norm_eq_abs] at this
    beta_reduce
    linarith [neg_abs_le (β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x))]
  · intro x₀ hx₀ ψ hψ hmax
    have h_step_5078 : ContDiffAt ℝ 2 (fun x => G (y + (r • L) x)) x₀ :=
      (hG.comp (contDiff_const.add (r • L).contDiff)).contDiffAt.of_le (by norm_num)
    have hQ : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin (n * 2)) => β * r ^ 2 * ‖x‖ ^ 2) x₀ :=
      ((contDiff_const.mul (contDiff_norm_sq ℝ) :
        ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin (n * 2)) => β * r ^ 2 * ‖x‖ ^ 2)).contDiffAt.of_le
        (by norm_num)
    have hu : ContDiffAt ℝ 2 (fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) x₀ := hQ.sub h_step_5078
    have h_step_5535 : ContDiffAt ℝ 2 ψ x₀ := hψ.contDiffAt.of_le (by norm_num)
    have h_step_12338 : ∀ k, fderiv ℝ (fderiv ℝ fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) x₀
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) ≤
        fderiv ℝ (fderiv ℝ ψ) x₀ (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) := by
      intro k
      have h1 := deriv_le_lem_4 (hu.sub h_step_5535) hmax (EuclideanSpace.single k 1)
      have h2 := deriv_lem_29 (f := fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) (g := ψ)
        hu h_step_5535 (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
      rw [h2] at h1
      linarith
    have aux_sym_1515 : ∀ k, fderiv ℝ (fderiv ℝ fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) x₀
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) =
        2 * β * r ^ 2 - r * r * fderiv ℝ (fderiv ℝ G) (y + L (r • x₀)) (L (EuclideanSpace.single k 1))
          (L (EuclideanSpace.single k 1)) := by
      intro k
      rw [deriv_lem_29 hQ h_step_5078, deriv_norm_eq_lem,
        deriv_eq_lem_4 (χ := G) y (r • L) (hG.contDiffAt.of_le (by norm_num))]
      simp [map_smul]
      ring
    have h_step_41736 : Φ (r • x₀) < 4 * n * β := by
      apply h_step_31988
      have hx1 : ‖x₀‖ < 1 := by simpa using hx₀
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr0.le]
      have : r ≤ δ / 2 := min_le_left _ _
      nlinarith [norm_nonneg x₀]
    have hsum : ∑ k, fderiv ℝ (fderiv ℝ fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) x₀
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) = 4 * n * β * r ^ 2 - r * r * Φ (r • x₀) := by
      simp only [aux_sym_1515, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Φ]
      push_cast
      ring
    have hpos : 0 ≤ ∑ k, fderiv ℝ (fderiv ℝ fun x => β * r ^ 2 * ‖x‖ ^ 2 - G (y + (r • L) x)) x₀
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) := by
      rw [hsum]
      nlinarith [mul_pos hr0 hr0]
    exact hpos.trans (Finset.sum_le_sum fun k _ => h_step_12338 k)
  have hint : ∀ f : EuclideanSpace ℝ (Fin (n * 2)) → ℝ, Continuous f →
      IntegrableOn f (ball (0 : EuclideanSpace ℝ (Fin (n * 2))) 1) :=
    fun f hf => (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have hsq : Continuous fun x : EuclideanSpace ℝ (Fin (n * 2)) => ‖x‖ ^ 2 := by fun_prop
  have hm := euclidean_dist_lt_lem (d := n * 2) (by omega)
  simp only [setAverage_eq, smul_eq_mul] at h_step_48856 h_step_40778 hm
  rw [integral_sub (hint _ h_step_21754) ((hint _ hsq).const_mul _), integral_const_mul] at h_step_48856
  rw [integral_sub ((hint _ hsq).const_mul _) (hint _ h_step_21754), integral_const_mul] at h_step_40778
  simp only [map_zero, add_zero, norm_zero] at h_step_40778
  have hpos := mul_pos (mul_pos hr0 hr0) hm
  nlinarith

end aux_sym_5167.AuxNs5459
