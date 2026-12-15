import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace ConvexMeasureNs1944

open MeasureTheory Set Module IntermediateField
open scoped ENNReal

lemma matrix_det_norm_eq_lem_4 (a : ℂ) :
    (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ : ℂ →L[ℝ] ℂ)).det
      = ‖a‖ ^ 2 := by
  rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
    Complex.normSq_eq_norm_sq]

lemma cont_prop_of_has_deriv_lem_2 {f : ℂ → ℂ} {a z : ℂ} (M : Set ℂ) (h : HasDerivAt f a z) :
    HasFDerivWithinAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ : ℂ →L[ℝ] ℂ) M z :=
  (h.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

lemma convex_measure_eq_of_sum_lem {M : Set ℂ} {g : ℂ → ℂ} (hg : InjOn g M) (c : ℂ → ℝ≥0∞) {x : ℂ}
    (hx : x ∈ M) : ∑' z : M, (if g z = g x then c z else 0) = c x := by
  rw [tsum_eq_single ⟨x, hx⟩]
  · simp
  · intro z hz
    rw [ite_eq_right_iff]
    intro h
    exact absurd (Subtype.ext (hg z.2 hx h)) hz

lemma convex_measure_eq_zero_of_sum_lem {M : Set ℂ} (g : ℂ → ℂ) (c : ℂ → ℝ≥0∞) {U : ℂ} (hU : U ∉ g '' M) :
    ∑' z : M, (if g z = U then c z else 0) = 0 := by
  refine ENNReal.tsum_eq_zero.2 fun z => ?_
  rw [ite_eq_right_iff]
  exact fun h => absurd ⟨z, z.2, h⟩ hU

lemma sum_eq_lem_170 {M : Set ℂ} {g : ℂ → ℂ} (hg : InjOn g M) (c : ℂ → ℝ≥0∞) :
    (fun U => ∑' z : M, (if g z = U then c z else 0)) =
      Function.extend (fun z : M => g z) (fun z : M => c z) 0 := by
  funext U
  by_cases hU : U ∈ g '' M
  · obtain ⟨x, hx, rfl⟩ := hU
    rw [convex_measure_eq_of_sum_lem hg c hx]
    have hinj : Function.Injective (fun z : M => g z) :=
      fun a b h => Subtype.ext (hg a.2 b.2 h)
    exact (hinj.extend_apply (fun z : M => c z) 0 ⟨x, hx⟩).symm
  · rw [convex_measure_eq_zero_of_sum_lem g c hU, Function.extend_apply']
    · rfl
    · rintro ⟨z, hz⟩
      exact hU ⟨z, z.2, hz⟩

lemma measurable_sum_eq_of_has_deriv_lem {M : Set ℂ} (hM : MeasurableSet M) {f f' : ℂ → ℂ}
    (hinj : InjOn f M) (hd : ∀ z ∈ M, HasDerivAt f (f' z) z) (c : ℂ → ℝ≥0∞)
    (hc : Measurable fun z : M => c z) :
    Measurable (fun U => ∑' z : M, (if f z = U then c z else 0)) := by
  rw [sum_eq_lem_170 hinj c]
  have hE := measurableEmbedding_of_fderivWithin hM (fun z hz => cont_prop_of_has_deriv_lem_2 M (hd z hz)) hinj
  exact hE.measurable_extend hc measurable_const

lemma deriv_sum_eq_of_analytic_lem {M : Set ℂ} (hM : MeasurableSet M) {f f' : ℂ → ℂ} (k : ℂ → ℝ≥0∞)
    (hinj : InjOn f M) (hd : ∀ z ∈ M, HasDerivAt f (f' z) z) :
    ∫⁻ U, ∑' z : M, (if f z = U then k z else 0) =
      ∫⁻ T, ∑' z : M, (if (z : ℂ) = T then k z * ‖f' z‖ₑ ^ 2 else 0) := by
  have hf' : ∀ x ∈ M, HasFDerivWithinAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (f' x)).restrictScalars ℝ
        : ℂ →L[ℝ] ℂ) M x := fun x hx => cont_prop_of_has_deriv_lem_2 M (hd x hx)
  have hI := measurable_image_of_fderivWithin hM hf' hinj
  have h1 : (fun U => ∑' z : M, (if f z = U then k z else 0)) =
      (f '' M).indicator (fun U => ∑' z : M, (if f z = U then k z else 0)) := by
    funext U
    by_cases hU : U ∈ f '' M
    · rw [indicator_of_mem hU]
    · rw [indicator_of_notMem hU, convex_measure_eq_zero_of_sum_lem f k hU]
  have h2 : (fun T => ∑' z : M, (if (z : ℂ) = T then k z * ‖f' z‖ₑ ^ 2 else 0)) =
      M.indicator (fun T => ∑' z : M, (if (z : ℂ) = T then k z * ‖f' z‖ₑ ^ 2 else 0)) := by
    funext T
    by_cases hT : T ∈ M
    · rw [indicator_of_mem hT]
    · rw [indicator_of_notMem hT]
      exact convex_measure_eq_zero_of_sum_lem (fun z : ℂ => z) (fun z => k z * ‖f' z‖ₑ ^ 2) (by simpa using hT)
  rw [h1, h2, lintegral_indicator hI, lintegral_indicator hM,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hM hf' hinj]
  refine setLIntegral_congr_fun hM fun x hx => ?_
  have h3 := convex_measure_eq_of_sum_lem (g := fun z : ℂ => z) (fun a _ b _ h => h) (fun z => k z * ‖f' z‖ₑ ^ 2) hx
  beta_reduce at h3
  rw [convex_measure_eq_of_sum_lem hinj k hx, h3, matrix_det_norm_eq_lem_4, abs_of_nonneg
    (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, mul_comm]

lemma tensor_liouville_eq_of_matrix_lem {E : Type*} {M : ℕ → Set ℂ} (e : E ≃ Σ n, M n) (a : E → ℂ) (w : E → ℝ≥0∞)
    (T : ℂ) : ∑' χ : {χ // a χ = T}, w χ.1 =
      ∑' n, ∑' z : M n, (if a (e.symm ⟨n, z⟩) = T then w (e.symm ⟨n, z⟩) else 0) := by
  have h1 : ∑' χ : {χ // a χ = T}, w χ.1 = ∑' χ, {χ | a χ = T}.indicator w χ :=
    tsum_subtype {χ | a χ = T} w
  rw [h1, ← e.symm.tsum_eq, ENNReal.tsum_sigma']
  rfl

lemma convex_measure_prop_lem_1708 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (hK : IsFunctionField F K) (hsep : SchemesCurvesNs322) {t u d : K} (ht : Transcendental F t)
    (hd : d ≠ 0) (hD : KaehlerDifferential.D F K u = d • KaehlerDifferential.D F K t) :
    Transcendental F u := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨hfin, -, hbij⟩ := hsep F K hK.1
  have := hfin t ht
  have : Algebra.IsSeparable F⟮t⟯ K := Algebra.IsSeparable.of_integral F⟮t⟯ K
  have primeSpectrumIdealPrimeDef : IsDerivCoeffExistsPred2 F t := ⟨ht, inferInstance⟩
  have h_step_hyp_24056 : KaehlerDifferential.D F K t ≠ 0 := by
    intro h0
    have h1 := (hbij t primeSpectrumIdealPrimeDef).1 (a₁ := 1) (a₂ := 0) (by simp [h0])
    exact one_ne_zero h1
  intro halg
  apply h_step_hyp_24056
  have hint := halg.isIntegral
  have h_separable_eq_hyp_6 : (minpoly F u).Separable := (minpoly.irreducible hint).separable
  have h1 : KaehlerDifferential.D F K u = 0 := by
    have h := (KaehlerDifferential.D F K).map_aeval (minpoly F u) u
    rw [minpoly.aeval, map_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (h_separable_eq_hyp_6.aeval_derivative_ne_zero (minpoly.aeval F u))
  rw [h1] at hD
  exact (smul_eq_zero.mp hD.symm).resolve_left hd

lemma card_le_of_matrix_lem_2 {F K : Type} [Field F] [Field K] [Algebra F K] (σ : F →+* ℂ) (u : K)
    [FiniteDimensional F⟮u⟯ K] (U : ℂ) :
    ENat.card {χ : AbelianHeightsNs2 K σ // χ.1 u = U} ≤ finrank F⟮u⟯ K := by
  rcases isEmpty_or_nonempty {χ : AbelianHeightsNs2 K σ // χ.1 u = U} with hS | hS
  · rw [(ENat.card_eq_zero_iff_empty _).mpr hS]
    exact bot_le
  obtain ⟨χ₀⟩ := hS
  let _ : Algebra F ℂ := σ.toAlgebra
  let toF : AbelianHeightsNs2 K σ → (K →ₐ[F] ℂ) := fun χ =>
    { toRingHom := χ.1, commutes' := fun c => (RingHom.congr_fun χ.2 c :) }
  have hres : ∀ χ : {χ : AbelianHeightsNs2 K σ // χ.1 u = U},
      (toF χ.1).comp (IsScalarTower.toAlgHom F F⟮u⟯ K) =
        (toF χ₀.1).comp (IsScalarTower.toAlgHom F F⟮u⟯ K) := by
    intro χ
    refine IntermediateField.algHom_ext_of_eq_adjoin F (S := F⟮u⟯) (s := {u}) rfl ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simp [toF, χ.2, χ₀.2]
  let _ : Algebra F⟮u⟯ ℂ := (χ₀.1.1.comp (algebraMap F⟮u⟯ K)).toAlgebra
  let G : {χ : AbelianHeightsNs2 K σ // χ.1 u = U} → (K →ₐ[F⟮u⟯] ℂ) := fun χ =>
    { toRingHom := χ.1.1, commutes' := fun x =>
        (congrArg (fun g : F⟮u⟯ →ₐ[F] ℂ => g x) (hres χ) :) }
  have hG : Function.Injective G := by
    intro a b h
    refine Subtype.ext (Subtype.ext (RingHom.ext fun x => ?_))
    exact congrArg (fun g : K →ₐ[F⟮u⟯] ℂ => g x) h
  have : Finite (K →ₐ[F⟮u⟯] ℂ) := by
    have h1 := cardinalMk_algHom_le_rank F⟮u⟯ K ℂ
    have h2 : Cardinal.lift.{0} (Module.rank F⟮u⟯ K) < Cardinal.aleph0 :=
      Cardinal.lift_lt_aleph0.mpr (Module.rank_lt_aleph0 F⟮u⟯ K)
    exact Cardinal.mk_lt_aleph0_iff.mp (lt_of_le_of_lt h1 h2)
  have : Finite {χ : AbelianHeightsNs2 K σ // χ.1 u = U} := Finite.of_injective G hG
  rw [ENat.card_eq_coe_natCard]
  exact_mod_cast (Nat.card_le_card_of_injective G hG).trans (card_algHom_le_finrank F⟮u⟯ K ℂ)

end ConvexMeasureNs1944

theorem ConvexMeasureNs1944 : IsCoreArithmeticEqPred1784 := by
  intro g F K _ _ _ _ hK σ t u d φ f ht hd hD hφ hf
  obtain ⟨M, f₁, f', h, e, h_le_hyp_8008, he⟩ := g.IsMvpolyPolyAbsEventuallyPred F K hK σ t u d d ht hd hD
  have key : ∀ n (z : M n), (e.symm ⟨n, z⟩).1 t = z ∧ (e.symm ⟨n, z⟩).1 u = f₁ n z ∧
      (e.symm ⟨n, z⟩).1 d = f' n z := by
    intro n z
    have := he (e.symm ⟨n, z⟩)
    rw [e.apply_symm_apply] at this
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  have h_prime_spectrum_val_lt_hyp : f = fun T => ∑' n, ∑' z : M n,
      (if (z : ℂ) = T then ‖f' n z‖ₑ ^ 2 * φ (f₁ n z) else 0) := by
    funext T
    rw [hf T]
    refine (ConvexMeasureNs1944.tensor_liouville_eq_of_matrix_lem e (fun χ => χ.1 t)
      (fun χ => ‖χ.1 d‖ₑ ^ 2 * φ (χ.1 u)) T).trans ?_
    refine tsum_congr fun n => tsum_congr fun z => ?_
    simp only [(key n z).1, (key n z).2.1, (key n z).2.2]
  have matrix_linear_eq_lem_10524 : ∀ n, ContinuousOn (f₁ n) (M n) := fun n z hz =>
    ((h_le_hyp_8008 n).2.2.2.2 z hz).continuousAt.continuousWithinAt
  have hc : ∀ n, Continuous fun z : M n => f₁ n z := fun n => (matrix_linear_eq_lem_10524 n).domRestrict
  have polynomial_rings_eq_of_matrix_lem_166 : ∀ n, Measurable fun z : M n => ‖f' n z‖ₑ ^ 2 * φ (f₁ n z) := fun n =>
    ((continuous_enorm.comp (h_le_hyp_8008 n).2.2.2.1.domRestrict).measurable.pow_const 2).mul
      (hφ.comp (hc n).measurable)
  have h_measurable_hyp_24 : ∀ n, Measurable fun z : M n => φ (f₁ n z) := fun n => hφ.comp (hc n).measurable
  have idealDef_180 : ∀ n, Measurable fun T => ∑' z : M n,
      (if (z : ℂ) = T then ‖f' n z‖ₑ ^ 2 * φ (f₁ n z) else 0) := fun n =>
    ConvexMeasureNs1944.measurable_sum_eq_of_has_deriv_lem (f := fun z => z) (f' := fun _ => 1) (h_le_hyp_8008 n).1
      (fun _ _ _ _ h => h) (fun z _ => hasDerivAt_id' z)
      (fun z => ‖f' n z‖ₑ ^ 2 * φ (f₁ n z)) (polynomial_rings_eq_of_matrix_lem_166 n)
  have mU : ∀ n, Measurable fun U => ∑' z : M n,
      (if f₁ n z = U then φ (f₁ n z) else 0) := fun n =>
    ConvexMeasureNs1944.measurable_sum_eq_of_has_deriv_lem (h_le_hyp_8008 n).1 (h_le_hyp_8008 n).2.1 (h_le_hyp_8008 n).2.2.2.2
      (fun z => φ (f₁ n z)) (h_measurable_hyp_24 n)
  refine ⟨h_prime_spectrum_val_lt_hyp ▸ Measurable.tsum idealDef_180, ?_⟩
  have hs : ∀ n, ∫⁻ T, ∑' z : M n,
      (if (z : ℂ) = T then ‖f' n z‖ₑ ^ 2 * φ (f₁ n z) else 0) =
        ∫⁻ U, ∑' z : M n, (if f₁ n z = U then φ (f₁ n z) else 0) := by
    intro n
    rw [ConvexMeasureNs1944.deriv_sum_eq_of_analytic_lem (h_le_hyp_8008 n).1 (fun z => φ (f₁ n z)) (h_le_hyp_8008 n).2.1 (h_le_hyp_8008 n).2.2.2.2]
    refine MeasureTheory.lintegral_congr fun T => tsum_congr fun z => ?_
    rw [mul_comm]
  have hu := ConvexMeasureNs1944.convex_measure_prop_lem_1708 hK g.val_fld_3932 ht hd hD
  have : FiniteDimensional (IntermediateField.adjoin F {u}) K := (g.val_fld_3932 F K hK.1).1 u hu
  rw [h_prime_spectrum_val_lt_hyp, MeasureTheory.lintegral_tsum fun n => (idealDef_180 n).aemeasurable, tsum_congr hs,
    ← MeasureTheory.lintegral_tsum fun n => (mU n).aemeasurable,
    ← MeasureTheory.lintegral_const_mul _ hφ]
  refine MeasureTheory.lintegral_mono fun U => ?_
  have h1 : ∑' n, ∑' z : M n, (if f₁ n z = U then φ (f₁ n z) else 0) =
      ∑' χ : {χ : AbelianHeightsNs2 K σ // χ.1 u = U}, φ U := by
    refine Eq.trans ?_ (ConvexMeasureNs1944.tensor_liouville_eq_of_matrix_lem e (fun χ => χ.1 u) (fun _ => φ U) U).symm
    refine tsum_congr fun n => tsum_congr fun z => ?_
    simp only [(key n z).2.1]
    split_ifs with hz
    · rw [hz]
    · rfl
  rw [h1, ENNReal.tsum_const]
  gcongr
  have h2 := ConvexMeasureNs1944.card_le_of_matrix_lem_2 σ u U
  rw [← ENat.toENNReal_coe]
  exact ENat.toENNReal_le.mpr h2

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
