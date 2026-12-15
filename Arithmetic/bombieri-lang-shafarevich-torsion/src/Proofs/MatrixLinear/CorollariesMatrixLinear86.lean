module
public import Proofs.AbelianHeights.CorollariesNumberFieldTwoCubic

public section

namespace Corollaries

open MeasureTheory Complex Set

variable (L : PeriodPair)

private noncomputable def matrixLinearDef_86 : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight L.ω₁ + imCLM.smulRight L.ω₂

private lemma matrix_linear_eq_lem_10248 (w : ℂ) :
    matrixLinearDef_86 L w = (w.re : ℂ) * L.ω₁ + (w.im : ℂ) * L.ω₂ := by
  simp [matrixLinearDef_86, Complex.real_smul]

private lemma inj_eq_lem_354 : Function.Injective (matrixLinearDef_86 L) := by
  intro a b h
  rw [matrix_linear_eq_lem_10248, matrix_linear_eq_lem_10248] at h
  have := LinearIndependent.pair_iff.1 L.indep (a.re - b.re) (a.im - b.im)
    (by simp only [Complex.real_smul]; push_cast; linear_combination h)
  exact Complex.ext (sub_eq_zero.1 this.1) (sub_eq_zero.1 this.2)

private lemma surj_eq_lem_60 : Function.Surjective (matrixLinearDef_86 L) :=
  (LinearMap.injective_iff_surjective (f := (matrixLinearDef_86 L : ℂ →ₗ[ℝ] ℂ))).1 (inj_eq_lem_354 L)

private lemma det_eq_lem_180 :
    (matrixLinearDef_86 L).det = L.ω₁.re * L.ω₂.im - L.ω₂.re * L.ω₁.im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, matrix_linear_eq_lem_10248]

private lemma matrix_linear_eq_lem_13192 {w : ℂ} {m n : ℤ}
    (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = matrixLinearDef_86 L w) : w.re = m ∧ w.im = n := by
  have : w = ⟨m, n⟩ := inj_eq_lem_354 L (by rw [← h, matrix_linear_eq_lem_10248]; simp)
  rw [this]
  exact ⟨rfl, rfl⟩

private def IsAbsLtPred26 : Set ℂ := {w | 0 < w.re ∧ w.re < 1 ∧ 0 < w.im ∧ w.im < 1 / 2}

private def IsAbsLePred128 : Set ℂ := {w | 0 ≤ w.re ∧ w.re ≤ 1 ∧ 0 ≤ w.im ∧ w.im ≤ 1 / 2}

private lemma matrix_linear_eq_lem_5196 : IsOpen IsAbsLtPred26 :=
  (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re continuous_const).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))

private lemma matrix_linear_eq_lem_740 : volume.real IsAbsLtPred26 = 1 / 2 := by
  have : IsAbsLtPred26 = measurableEquivRealProd ⁻¹' (Ioo 0 1 ×ˢ Ioo 0 (1 / 2)) := by
    ext w
    simp [IsAbsLtPred26, measurableEquivRealProd, and_assoc]
  rw [this, measureReal_def, volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma matrix_linear_eq_zero_lem_1710 : volume (IsAbsLePred128 \ IsAbsLtPred26) = 0 := by
  have hsub : IsAbsLePred128 \ IsAbsLtPred26 ⊆ measurableEquivRealProd ⁻¹'
      (({0, 1} : Set ℝ) ×ˢ univ ∪ univ ×ˢ ({0, 1 / 2} : Set ℝ)) := by
    rintro w ⟨⟨h1, h2, h3, h4⟩, h5⟩
    simp only [IsAbsLtPred26, mem_ofPred_eq, not_and_or, not_lt] at h5
    simp only [measurableEquivRealProd, mem_preimage, mem_union, mem_prod, mem_insert_iff,
      mem_singleton_iff, mem_univ, and_true, true_and]
    rcases h5 with h | h | h | h
    · exact Or.inl (Or.inl (show w.re = 0 by linarith))
    · exact Or.inl (Or.inr (show w.re = 1 by linarith))
    · exact Or.inr (Or.inl (show w.im = 0 by linarith))
    · exact Or.inr (Or.inr (show w.im = 1 / 2 by linarith))
  refine measure_mono_null hsub ?_
  rw [volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod]
  refine measure_union_null ?_ ?_
  · rw [Measure.prod_prod, (Set.toFinite ({0, 1} : Set ℝ)).measure_zero, zero_mul]
  · rw [Measure.prod_prod, (Set.toFinite ({0, 1 / 2} : Set ℝ)).measure_zero, mul_zero]

private noncomputable def derivDef_118 (W : WeierstrassCurve ℂ) (w : ℂ) : ℂ :=
  L.weierstrassP (matrixLinearDef_86 L w) - W.b₂ / 12

private lemma deriv_eq_lem_618 {W : WeierstrassCurve ℂ} (hL : IsAbelianHeightsEqPred336 W L) {w : ℂ}
    (hw : matrixLinearDef_86 L w ∉ L.lattice) :
    twoCubic W (derivDef_118 L W w) = L.derivWeierstrassP (matrixLinearDef_86 L w) ^ 2 := by
  rw [L.derivWeierstrassP_sq _ hw, derivDef_118, twoCubic, hL.1, hL.2]
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private lemma cont_deriv_prop_lem_6 (W : WeierstrassCurve ℂ) {w : ℂ}
    (hw : matrixLinearDef_86 L w ∉ L.lattice) :
    HasFDerivAt (derivDef_118 L W)
      ((L.derivWeierstrassP (matrixLinearDef_86 L w) • ContinuousLinearMap.id ℝ ℂ).comp (matrixLinearDef_86 L))
      w := by
  have hd : HasDerivAt L.weierstrassP (L.derivWeierstrassP (matrixLinearDef_86 L w)) (matrixLinearDef_86 L w) := by
    have := (L.differentiableOn_weierstrassP.differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds hw)).hasDerivAt
    rwa [L.deriv_weierstrassP] at this
  have h2 := ((hd.hasFDerivAt.restrictScalars ℝ).comp w
    (matrixLinearDef_86 L).hasFDerivAt).sub_const (W.b₂ / 12)
  exact h2.congr_fderiv (ContinuousLinearMap.ext fun x => by simp [mul_comm])

private lemma cont_det_norm_eq_lem_4 (p : ℂ) :
    |((p • ContinuousLinearMap.id ℝ ℂ).comp (matrixLinearDef_86 L)).det| =
      ‖p‖ ^ 2 * |(matrixLinearDef_86 L).det| := by
  have h : ((p • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ p :=
    LinearMap.ext fun x => by simp
  change |LinearMap.det (((p • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
    (matrixLinearDef_86 L : ℂ →ₗ[ℝ] ℂ))| = _
  rw [LinearMap.det_comp, h,
    ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, abs_mul,
    abs_of_nonneg (by positivity)]

private lemma matrix_linear_eq_lem_3094 {w : ℂ} (hw : w ∈ IsAbsLtPred26) : matrixLinearDef_86 L w ∉ L.lattice := by
  intro h
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
  obtain ⟨-, hn⟩ := matrix_linear_eq_lem_13192 L hmn
  obtain ⟨-, -, h3, h4⟩ := hw
  rw [hn] at h3 h4
  have : (0 : ℤ) < n := by exact_mod_cast h3
  have : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
  omega

private lemma matrix_linear_prop_lem_1940 (hF : IsAbelianHeightsExistsPred152) (W : WeierstrassCurve ℂ) :
    InjOn (derivDef_118 L W) IsAbsLtPred26 := by
  intro a ha b hb hab
  have he : L.weierstrassP (matrixLinearDef_86 L a) = L.weierstrassP (matrixLinearDef_86 L b) := by
    simpa [derivDef_118] using hab
  have ha' := matrix_linear_eq_lem_3094 L ha
  have hb' := matrix_linear_eq_lem_3094 L hb
  obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406, polynomial_rings_eq_lem_5864, ha4⟩ := ha
  obtain ⟨hb1, hb2, h_mem_hyp_4052, h_step_hyp_38566⟩ := hb
  rcases (hF L).2 _ ha' _ hb' he with h | h
  · rw [← map_sub] at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    obtain ⟨hm, hn⟩ := matrix_linear_eq_lem_13192 L hmn
    simp only [sub_re, sub_im] at hm hn
    have h1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
    have h2 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
    have h3 : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
    have h4 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    have hm0 : m = 0 := by omega
    have core_arithmetic_le_lem_1142 : n = 0 := by omega
    subst hm0 core_arithmetic_le_lem_1142
    push_cast at hm hn
    exact Complex.ext (by linarith) (by linarith)
  · rw [← map_add] at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    obtain ⟨-, hn⟩ := matrix_linear_eq_lem_13192 L hmn
    simp only [add_im] at hn
    have h3 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
    have h4 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    omega

private lemma abs_mem_lem_120 (hF : IsAbelianHeightsExistsPred152) (W : WeierstrassCurve ℂ) :
    (derivDef_118 L W '' IsAbsLtPred26)ᶜ ⊆
      derivDef_118 L W '' {w | w ∈ IsAbsLePred128 \ IsAbsLtPred26 ∧ matrixLinearDef_86 L w ∉ L.lattice} := by
  intro x hx
  obtain ⟨z, hz, hzx⟩ := (hF L).1 (x + W.b₂ / 12)
  obtain ⟨w, rfl⟩ := surj_eq_lem_60 L z
  have key : ∀ v : ℂ, v ∈ IsAbsLePred128 → matrixLinearDef_86 L v ∉ L.lattice →
      L.weierstrassP (matrixLinearDef_86 L v) = L.weierstrassP (matrixLinearDef_86 L w) →
      x ∈ derivDef_118 L W '' {w | w ∈ IsAbsLePred128 \ IsAbsLtPred26 ∧ matrixLinearDef_86 L w ∉ L.lattice} := by
    intro v core_arithmetic_eq_lem_15176 h_step_hyp_914 hvp
    have hxv : derivDef_118 L W v = x := by rw [derivDef_118, hvp, hzx]; ring
    exact ⟨v, ⟨⟨core_arithmetic_eq_lem_15176, fun h_mem_hyp_3984 => hx ⟨v, h_mem_hyp_3984, hxv⟩⟩, h_step_hyp_914⟩, hxv⟩
  have hl : (⌊w.re⌋ : ℂ) * L.ω₁ + (⌊w.im⌋ : ℂ) * L.ω₂ ∈ L.lattice :=
    PeriodPair.mem_lattice.2 ⟨_, _, rfl⟩
  set u := matrixLinearDef_86 L w - ((⌊w.re⌋ : ℂ) * L.ω₁ + (⌊w.im⌋ : ℂ) * L.ω₂) with hu
  have hpu : L.weierstrassP u = L.weierstrassP (matrixLinearDef_86 L w) :=
    L.weierstrassP_sub_coe _ ⟨_, hl⟩
  have hnot : u ∉ L.lattice := fun h => hz (by simpa [hu] using L.lattice.add_mem h hl)
  have ha0 := Int.fract_nonneg w.re
  have polynomial_rings_lt_lem_106 := Int.fract_lt_one w.re
  have polynomial_rings_eq_lem_496 := Int.fract_nonneg w.im
  have hb1 := Int.fract_lt_one w.im
  by_cases hb : Int.fract w.im ≤ 1 / 2
  · have core_arithmetic_eq_lem_15176 : matrixLinearDef_86 L ⟨Int.fract w.re, Int.fract w.im⟩ = u := by
      rw [hu, matrix_linear_eq_lem_10248, matrix_linear_eq_lem_10248, ← Int.self_sub_floor, ← Int.self_sub_floor]
      push_cast
      ring
    refine key ⟨Int.fract w.re, Int.fract w.im⟩ ⟨ha0, polynomial_rings_lt_lem_106.le, polynomial_rings_eq_lem_496, hb⟩ ?_ ?_ <;> rw [core_arithmetic_eq_lem_15176]
    · exact hnot
    · exact hpu
  · have hω : L.ω₁ + L.ω₂ ∈ L.lattice := L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
    have core_arithmetic_eq_lem_15176 : matrixLinearDef_86 L ⟨1 - Int.fract w.re, 1 - Int.fract w.im⟩ = -u + (L.ω₁ + L.ω₂) := by
      rw [hu, matrix_linear_eq_lem_10248, matrix_linear_eq_lem_10248, ← Int.self_sub_floor, ← Int.self_sub_floor]
      push_cast
      ring
    refine key ⟨1 - Int.fract w.re, 1 - Int.fract w.im⟩
      ⟨show (0 : ℝ) ≤ 1 - Int.fract w.re by linarith, show 1 - Int.fract w.re ≤ (1 : ℝ) by linarith,
        show (0 : ℝ) ≤ 1 - Int.fract w.im by linarith,
        show 1 - Int.fract w.im ≤ (1 / 2 : ℝ) by linarith⟩ ?_ ?_ <;> rw [core_arithmetic_eq_lem_15176]
    · intro h
      exact hnot (by simpa using L.lattice.sub_mem hω h)
    · rw [L.weierstrassP_add_coe (-u) ⟨_, hω⟩, L.weierstrassP_neg, hpu]

private lemma abs_eq_zero_lem_304 (W : WeierstrassCurve ℂ) :
    {x | twoCubic W x = 0}.Finite := by
  let P : Cubic ℂ := ⟨4, W.b₂, 2 * W.b₄, W.b₆⟩
  refine (Polynomial.finite_setOfPred_isRoot
    (Cubic.ne_zero_of_a_ne_zero (P := P) (by norm_num))).subset fun x hx => ?_
  simp only [mem_ofPred_eq, Polynomial.IsRoot, Cubic.toPoly, P, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← hx.out, twoCubic]

private lemma deriv_abs_eq_zero_lem (hF : IsAbelianHeightsExistsPred152) {W : WeierstrassCurve ℂ}
    (hL : IsAbelianHeightsEqPred336 W L) :
    {w | w ∈ IsAbsLtPred26 ∧ L.derivWeierstrassP (matrixLinearDef_86 L w) = 0}.Finite := by
  refine Set.Finite.of_finite_image ((abs_eq_zero_lem_304 W).subset ?_)
    ((matrix_linear_prop_lem_1940 L hF W).mono fun w hw => hw.1)
  rintro _ ⟨w, ⟨h_step_hyp_28538, hw0⟩, rfl⟩
  simp [deriv_eq_lem_618 L hL (matrix_linear_eq_lem_3094 L h_step_hyp_28538), hw0]

theorem matrix_linear_eq_zero_lem_140 : IsAbelianHeightsEqPred652 := by
  intro hF W L hL
  have h_step_hyp_34084 : volume (derivDef_118 L W '' IsAbsLtPred26)ᶜ = 0 :=
    measure_mono_null (abs_mem_lem_120 L hF W)
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun w hw => (cont_deriv_prop_lem_6 L W hw.2).differentiableAt.differentiableWithinAt)
        (measure_mono_null (fun w hw => hw.1) matrix_linear_eq_zero_lem_1710))
  have h1 : ∫ x, ‖twoCubic W x‖⁻¹ = ∫ x in derivDef_118 L W '' IsAbsLtPred26, ‖twoCubic W x‖⁻¹ := by
    rw [← setIntegral_univ]
    exact setIntegral_congr_set (ae_eq_univ.2 h_step_hyp_34084).symm
  rw [curveArea, h1, integral_image_eq_integral_abs_det_fderiv_smul volume
    matrix_linear_eq_lem_5196.measurableSet
    (fun w hw => (cont_deriv_prop_lem_6 L W (matrix_linear_eq_lem_3094 L hw)).hasFDerivWithinAt)
    (matrix_linear_prop_lem_1940 L hF W)]
  have IsConvexMeasureExistsPred82 := (deriv_abs_eq_zero_lem L hF hL).measure_zero volume
  rw [setIntegral_congr_ae (g := fun _ => |(matrixLinearDef_86 L).det|) matrix_linear_eq_lem_5196.measurableSet ?_]
  · rw [setIntegral_const, matrix_linear_eq_lem_740, absDef_354, det_eq_lem_180, smul_eq_mul,
      show (L.ω₁ * (starRingEnd ℂ) L.ω₂).im = -(L.ω₁.re * L.ω₂.im - L.ω₂.re * L.ω₁.im) by
        simp [Complex.mul_im]; ring, abs_neg]
    ring
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 IsConvexMeasureExistsPred82] with w hw h_step_hyp_28538
    have hp : L.derivWeierstrassP (matrixLinearDef_86 L w) ≠ 0 := fun h => hw ⟨h_step_hyp_28538, h⟩
    rw [cont_det_norm_eq_lem_4, deriv_eq_lem_618 L hL (matrix_linear_eq_lem_3094 L h_step_hyp_28538), smul_eq_mul, norm_pow]
    field_simp

end Corollaries
