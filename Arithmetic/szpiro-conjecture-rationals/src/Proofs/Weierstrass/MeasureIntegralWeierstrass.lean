module
public import Proofs.Weierstrass.MeasureIntegrableIntegral

public section

namespace AuxNs3019

open MeasureTheory Complex Set

variable (L : PeriodPair)

private noncomputable def complexDef_26 : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight L.ω₁ + imCLM.smulRight L.ω₂

private lemma complex_eq_lem_547 (w : ℂ) :
    complexDef_26 L w = (w.re : ℂ) * L.ω₁ + (w.im : ℂ) * L.ω₂ := by
  simp [complexDef_26, Complex.real_smul]

private lemma aux_injective_lem_261 : Function.Injective (complexDef_26 L) := by
  intro a b h
  rw [complex_eq_lem_547, complex_eq_lem_547] at h
  have := LinearIndependent.pair_iff.1 L.indep (a.re - b.re) (a.im - b.im)
    (by simp only [Complex.real_smul]; push_cast; linear_combination h)
  exact Complex.ext (sub_eq_zero.1 this.1) (sub_eq_zero.1 this.2)

private lemma aux_surjective_lem_62 : Function.Surjective (complexDef_26 L) :=
  (LinearMap.injective_iff_surjective (f := (complexDef_26 L : ℂ →ₗ[ℝ] ℂ))).1 (aux_injective_lem_261 L)

private lemma det_eq_lem_34 :
    (complexDef_26 L).det = L.ω₁.re * L.ω₂.im - L.ω₂.re * L.ω₁.im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, complex_eq_lem_547]

private lemma eq_of_complex_lem_1047 {w : ℂ} {m n : ℤ}
    (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = complexDef_26 L w) : w.re = m ∧ w.im = n := by
  have : w = ⟨m, n⟩ := aux_injective_lem_261 L (by rw [← h, complex_eq_lem_547]; simp)
  rw [this]
  exact ⟨rfl, rfl⟩

private def complexDef_450 : Set ℂ := {w | 0 < w.re ∧ w.re < 1 ∧ 0 < w.im ∧ w.im < 1 / 2}

private def complexDef_421 : Set ℂ := {w | 0 ≤ w.re ∧ w.re ≤ 1 ∧ 0 ≤ w.im ∧ w.im ≤ 1 / 2}

private lemma aux_lem_12376 : IsOpen complexDef_450 :=
  (isOpen_lt continuous_const continuous_re).inter ((isOpen_lt continuous_re continuous_const).inter
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)))

private lemma measure_eq_lem : volume.real complexDef_450 = 1 / 2 := by
  have : complexDef_450 = measurableEquivRealProd ⁻¹' (Ioo 0 1 ×ˢ Ioo 0 (1 / 2)) := by
    ext w
    simp [complexDef_450, measurableEquivRealProd, and_assoc]
  rw [this, measureReal_def, volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private lemma measure_eq_zero_lem_3 : volume (complexDef_421 \ complexDef_450) = 0 := by
  have hsub : complexDef_421 \ complexDef_450 ⊆ measurableEquivRealProd ⁻¹'
      (({0, 1} : Set ℝ) ×ˢ univ ∪ univ ×ˢ ({0, 1 / 2} : Set ℝ)) := by
    rintro w ⟨⟨h1, h2, h3, h4⟩, h5⟩
    simp only [complexDef_450, mem_ofPred_eq, not_and_or, not_lt] at h5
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

private noncomputable def weierstrassComplexDef_32 (W : WeierstrassCurve ℂ) (w : ℂ) : ℂ :=
  L.weierstrassP (complexDef_26 L w) - W.b₂ / 12

private lemma eq_of_weierstrass_complex_lem_11 {W : WeierstrassCurve ℂ} (hL : weierstrassComplexDef_10 W L) {w : ℂ}
    (hw : complexDef_26 L w ∉ L.lattice) :
    aux_sym_6085 W (weierstrassComplexDef_32 L W w) = L.derivWeierstrassP (complexDef_26 L w) ^ 2 := by
  rw [L.derivWeierstrassP_sq _ hw, weierstrassComplexDef_32, aux_sym_6085, hL.1, hL.2]
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private lemma complex_deriv_of_weierstrass_lem (W : WeierstrassCurve ℂ) {w : ℂ}
    (hw : complexDef_26 L w ∉ L.lattice) :
    HasFDerivAt (weierstrassComplexDef_32 L W)
      ((L.derivWeierstrassP (complexDef_26 L w) • ContinuousLinearMap.id ℝ ℂ).comp (complexDef_26 L))
      w := by
  have hd : HasDerivAt L.weierstrassP (L.derivWeierstrassP (complexDef_26 L w)) (complexDef_26 L w) := by
    have := (L.differentiableOn_weierstrassP.differentiableAt
      (L.isClosed_lattice.isOpen_compl.mem_nhds hw)).hasDerivAt
    rwa [L.deriv_weierstrassP] at this
  have h2 := ((hd.hasFDerivAt.restrictScalars ℝ).comp w
    (complexDef_26 L).hasFDerivAt).sub_const (W.b₂ / 12)
  exact h2.congr_fderiv (ContinuousLinearMap.ext fun x => by simp [mul_comm])

private lemma det_complex_lem_3 (p : ℂ) :
    |((p • ContinuousLinearMap.id ℝ ℂ).comp (complexDef_26 L)).det| =
      ‖p‖ ^ 2 * |(complexDef_26 L).det| := by
  have h : ((p • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ p :=
    LinearMap.ext fun x => by simp
  change |LinearMap.det (((p • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
    (complexDef_26 L : ℂ →ₗ[ℝ] ℂ))| = _
  rw [LinearMap.det_comp, h,
    ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, abs_mul,
    abs_of_nonneg (by positivity)]

private lemma of_complex_lem_193 {w : ℂ} (hw : w ∈ complexDef_450) : complexDef_26 L w ∉ L.lattice := by
  intro h
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
  obtain ⟨-, hn⟩ := eq_of_complex_lem_1047 L hmn
  obtain ⟨-, -, h3, h4⟩ := hw
  rw [hn] at h3 h4
  have : (0 : ℤ) < n := by exact_mod_cast h3
  have : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
  omega

private lemma of_weierstrass_complex_lem_5 (hF : weierstrassComplexDef_18) (W : WeierstrassCurve ℂ) :
    InjOn (weierstrassComplexDef_32 L W) complexDef_450 := by
  intro a ha b hb hab
  have he : L.weierstrassP (complexDef_26 L a) = L.weierstrassP (complexDef_26 L b) := by
    simpa [weierstrassComplexDef_32] using hab
  have ha' := of_complex_lem_193 L ha
  have hb' := of_complex_lem_193 L hb
  obtain ⟨aux_sym_4153, aux_sym_2090, aux_sym_8664, ha4⟩ := ha
  obtain ⟨hb1, hb2, h_step_52102, h_step_34045⟩ := hb
  rcases (hF L).2 _ ha' _ hb' he with h | h
  · rw [← map_sub] at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    obtain ⟨hm, hn⟩ := eq_of_complex_lem_1047 L hmn
    simp only [sub_re, sub_im] at hm hn
    have h1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
    have h2 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
    have h3 : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
    have h4 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    have hm0 : m = 0 := by omega
    have aux_sym_1930 : n = 0 := by omega
    subst hm0 aux_sym_1930
    push_cast at hm hn
    exact Complex.ext (by linarith) (by linarith)
  · rw [← map_add] at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    obtain ⟨-, hn⟩ := eq_of_complex_lem_1047 L hmn
    simp only [add_im] at hn
    have h3 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
    have h4 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    omega

private lemma mem_of_weierstrass_complex_lem_3 (hF : weierstrassComplexDef_18) (W : WeierstrassCurve ℂ) :
    (weierstrassComplexDef_32 L W '' complexDef_450)ᶜ ⊆
      weierstrassComplexDef_32 L W '' {w | w ∈ complexDef_421 \ complexDef_450 ∧ complexDef_26 L w ∉ L.lattice} := by
  intro x hx
  obtain ⟨z, hz, hzx⟩ := (hF L).1 (x + W.b₂ / 12)
  obtain ⟨w, rfl⟩ := aux_surjective_lem_62 L z
  have key : ∀ v : ℂ, v ∈ complexDef_421 → complexDef_26 L v ∉ L.lattice →
      L.weierstrassP (complexDef_26 L v) = L.weierstrassP (complexDef_26 L w) →
      x ∈ weierstrassComplexDef_32 L W '' {w | w ∈ complexDef_421 \ complexDef_450 ∧ complexDef_26 L w ∉ L.lattice} := by
    intro v aux_sym_6589 h_step_756 hvp
    have hxv : weierstrassComplexDef_32 L W v = x := by rw [weierstrassComplexDef_32, hvp, hzx]; ring
    exact ⟨v, ⟨⟨aux_sym_6589, fun h_step_51284 => hx ⟨v, h_step_51284, hxv⟩⟩, h_step_756⟩, hxv⟩
  have hl : (⌊w.re⌋ : ℂ) * L.ω₁ + (⌊w.im⌋ : ℂ) * L.ω₂ ∈ L.lattice :=
    PeriodPair.mem_lattice.2 ⟨_, _, rfl⟩
  set u := complexDef_26 L w - ((⌊w.re⌋ : ℂ) * L.ω₁ + (⌊w.im⌋ : ℂ) * L.ω₂) with hu
  have hpu : L.weierstrassP u = L.weierstrassP (complexDef_26 L w) :=
    L.weierstrassP_sub_coe _ ⟨_, hl⟩
  have hnot : u ∉ L.lattice := fun h => hz (by simpa [hu] using L.lattice.add_mem h hl)
  have ha0 := Int.fract_nonneg w.re
  have aux_sym_4153 := Int.fract_lt_one w.re
  have aux_sym_989 := Int.fract_nonneg w.im
  have hb1 := Int.fract_lt_one w.im
  by_cases hb : Int.fract w.im ≤ 1 / 2
  · have aux_sym_6589 : complexDef_26 L ⟨Int.fract w.re, Int.fract w.im⟩ = u := by
      rw [hu, complex_eq_lem_547, complex_eq_lem_547, ← Int.self_sub_floor, ← Int.self_sub_floor]
      push_cast
      ring
    refine key ⟨Int.fract w.re, Int.fract w.im⟩ ⟨ha0, aux_sym_4153.le, aux_sym_989, hb⟩ ?_ ?_ <;> rw [aux_sym_6589]
    · exact hnot
    · exact hpu
  · have hω : L.ω₁ + L.ω₂ ∈ L.lattice := L.lattice.add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice
    have aux_sym_6589 : complexDef_26 L ⟨1 - Int.fract w.re, 1 - Int.fract w.im⟩ = -u + (L.ω₁ + L.ω₂) := by
      rw [hu, complex_eq_lem_547, complex_eq_lem_547, ← Int.self_sub_floor, ← Int.self_sub_floor]
      push_cast
      ring
    refine key ⟨1 - Int.fract w.re, 1 - Int.fract w.im⟩
      ⟨show (0 : ℝ) ≤ 1 - Int.fract w.re by linarith, show 1 - Int.fract w.re ≤ (1 : ℝ) by linarith,
        show (0 : ℝ) ≤ 1 - Int.fract w.im by linarith,
        show 1 - Int.fract w.im ≤ (1 / 2 : ℝ) by linarith⟩ ?_ ?_ <;> rw [aux_sym_6589]
    · intro h
      exact hnot (by simpa using L.lattice.sub_mem hω h)
    · rw [L.weierstrassP_add_coe (-u) ⟨_, hω⟩, L.weierstrassP_neg, hpu]

private lemma eq_zero_of_weierstrass_complex_lem_3 (W : WeierstrassCurve ℂ) :
    {x | aux_sym_6085 W x = 0}.Finite := by
  let P : Cubic ℂ := ⟨4, W.b₂, 2 * W.b₄, W.b₆⟩
  refine (Polynomial.finite_setOfPred_isRoot
    (Cubic.ne_zero_of_a_ne_zero (P := P) (by norm_num))).subset fun x hx => ?_
  simp only [mem_ofPred_eq, Polynomial.IsRoot, Cubic.toPoly, P, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← hx.out, aux_sym_6085]

private lemma aux_sym_8168 (hF : weierstrassComplexDef_18) {W : WeierstrassCurve ℂ}
    (hL : weierstrassComplexDef_10 W L) :
    {w | w ∈ complexDef_450 ∧ L.derivWeierstrassP (complexDef_26 L w) = 0}.Finite := by
  refine Set.Finite.of_finite_image ((eq_zero_of_weierstrass_complex_lem_3 W).subset ?_)
    ((of_weierstrass_complex_lem_5 L hF W).mono fun w hw => hw.1)
  rintro _ ⟨w, ⟨h_step_25227, hw0⟩, rfl⟩
  simp [eq_of_weierstrass_complex_lem_11 L hL (of_complex_lem_193 L h_step_25227), hw0]

theorem aux_lem_3706 : auxDef_7671 := by
  intro hF W L hL
  have h_step_30039 : volume (weierstrassComplexDef_32 L W '' complexDef_450)ᶜ = 0 :=
    measure_mono_null (mem_of_weierstrass_complex_lem_3 L hF W)
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (fun w hw => (complex_deriv_of_weierstrass_lem L W hw.2).differentiableAt.differentiableWithinAt)
        (measure_mono_null (fun w hw => hw.1) measure_eq_zero_lem_3))
  have h1 : ∫ x, ‖aux_sym_6085 W x‖⁻¹ = ∫ x in weierstrassComplexDef_32 L W '' complexDef_450, ‖aux_sym_6085 W x‖⁻¹ := by
    rw [← setIntegral_univ]
    exact setIntegral_congr_set (ae_eq_univ.2 h_step_30039).symm
  rw [curveArea_2, h1, integral_image_eq_integral_abs_det_fderiv_smul volume
    aux_lem_12376.measurableSet
    (fun w hw => (complex_deriv_of_weierstrass_lem L W (of_complex_lem_193 L hw)).hasFDerivWithinAt)
    (of_weierstrass_complex_lem_5 L hF W)]
  have aux_sym_5944 := (aux_sym_8168 L hF hL).measure_zero volume
  rw [setIntegral_congr_ae (g := fun _ => |(complexDef_26 L).det|) aux_lem_12376.measurableSet ?_]
  · rw [setIntegral_const, measure_eq_lem, complexDef_387, det_eq_lem_34, smul_eq_mul,
      show (L.ω₁ * (starRingEnd ℂ) L.ω₂).im = -(L.ω₁.re * L.ω₂.im - L.ω₂.re * L.ω₁.im) by
        simp [Complex.mul_im]; ring, abs_neg]
    ring
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 aux_sym_5944] with w hw h_step_25227
    have hp : L.derivWeierstrassP (complexDef_26 L w) ≠ 0 := fun h => hw ⟨h_step_25227, h⟩
    rw [det_complex_lem_3, eq_of_weierstrass_complex_lem_11 L hL (of_complex_lem_193 L h_step_25227), smul_eq_mul, norm_pow]
    field_simp

end AuxNs3019
