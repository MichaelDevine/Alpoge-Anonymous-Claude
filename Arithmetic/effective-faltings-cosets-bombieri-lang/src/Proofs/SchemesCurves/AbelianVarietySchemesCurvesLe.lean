import Mathlib.RingTheory.Etale.Weakly
import Proofs.SchemesCurves.ComplexMvpolyPolyStruct210

namespace ExplicitBounds.AbelianVariety

open Filter Topology CategoryTheory AlgebraicGeometry ExplicitBounds.AbelianVariety.Complex MonObj
section
variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme.{0}} {V : Y.Opens}

theorem schemes_curves_le_lem_438 {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ V) (w : R →+* S) :
    ⊤ ≤ (Affine.schemesCurvesDef_170 w ≫ P) ⁻¹ᵁ V ∧ ∀ s, sectionValue (Affine.schemesCurvesDef_170 w ≫ P) V s = w
      (sectionValue P V s) := by
  have h' : ⊤ ≤ (Affine.schemesCurvesDef_170 w ≫ P) ⁻¹ᵁ V := fun x _ => h (Set.mem_univ (Affine.schemesCurvesDef_170 w x))
  refine ⟨h', fun s => ?_⟩
  rw [sectionValue, sectionValue, dite_eq_left h, dite_eq_left h',
    ← Scheme.Hom.appLE_comp_appLE (Affine.schemesCurvesDef_170 w) P V ⊤ ⊤ h le_rfl]
  exact congrArg (fun f => f.hom (P.appLE V ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom w))

theorem schemes_curves_exists_lem_268 (j₀ : Spec (.of S) ⟶ Y) [IsOpenImmersion j₀] :
    ∃ U : Y.Opens, ⊤ ≤ j₀ ⁻¹ᵁ U ∧
    (∀ a, ∃ s, sectionValue j₀ U s = a) ∧ ∀ x ∈ U, x ∈ Set.range j₀ := by
  have h : ⊤ ≤ j₀ ⁻¹ᵁ (j₀ ''ᵁ ⊤) := (j₀.preimage_image_eq ⊤).ge
  refine ⟨j₀ ''ᵁ ⊤, h, fun a => ⟨(j₀.appIso ⊤).inv ((Scheme.ΓSpecIso (.of S)).inv a), ?_⟩,
    fun _ ⟨y, _, e⟩ => ⟨y, e⟩⟩
  rw [sectionValue, dite_eq_left h, ← Scheme.Hom.appIso_hom']
  simp

theorem schemes_curves_ne_zero_lem_150 (h : Spec (.of S) ⟶ Y) {Ω : Type} [Field Ω] {z₀ : S →+* Ω}
    (h0 : ⊤ ≤ (Affine.schemesCurvesDef_170 z₀ ≫ h) ⁻¹ᵁ V) (s : Γ(Y, V)) : ∃ f g : S, z₀ f ≠ 0 ∧
      ∀ (Ω' : Type) [Field Ω'] (z : S →+* Ω'), z f ≠ 0 →
        ⊤ ≤ (Affine.schemesCurvesDef_170 z ≫ h) ⁻¹ᵁ V ∧
          sectionValue (Affine.schemesCurvesDef_170 z ≫ h) V s = z g / z f := by
  obtain ⟨f, h1, h2⟩ := Affine.ideal_prime_mem_lem_14 (V.2.preimage h.continuous)
    (q := PrimeSpectrum.comap z₀ (IsLocalRing.closedPoint Ω)) (h0 (Set.mem_univ _))
  have h3 : ⊤ ≤ (Affine.schemesCurvesDef_170 (algebraMap S (Localization.Away f)) ≫ h) ⁻¹ᵁ V :=
    fun x _ => h2 _ fun e =>
    x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ e (IsLocalization.Away.algebraMap_isUnit f))
  obtain ⟨⟨g, _, k, rfl⟩, e⟩ := IsLocalization.surj (Submonoid.powers f)
    (sectionValue (Affine.schemesCurvesDef_170 (algebraMap S (Localization.Away f)) ≫ h) V s)
  refine ⟨f ^ (k + 1), g * f, ?_, fun Ω' _ z hz => ?_⟩
  · rw [map_pow]
    exact pow_ne_zero _ fun e => h1 (Ideal.mem_comap.2 (e ▸ Ideal.zero_mem _))
  · replace hz : z f ≠ 0 := fun e => hz (by simp [e])
    have c := IsLocalization.Away.lift_comp (S := Localization.Away f) f (g := z) hz.isUnit
    obtain ⟨h4, h5⟩ := schemes_curves_le_lem_438 h3 (IsLocalization.Away.lift f hz.isUnit)
    rw [← Category.assoc, ← Affine.schemes_curves_eq_lem_3210, c] at h4 h5
    refine ⟨h4, ?_⟩
    have := congrArg (IsLocalization.Away.lift f hz.isUnit) e
    simp only [map_mul, IsLocalization.Away.lift_eq, map_pow] at this
    rw [h5, map_mul, map_pow, ← this, _root_.mul_assoc, ← pow_succ,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]

variable {F E : Type} [Field F] [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

theorem diff_eq_lem_72 {a b : E → ℂ} (ha : DifferentiableAt ℂ a 0)
    (hb : DifferentiableAt ℂ b 0)
    (h : b 0 ≠ 0) : DifferentiableAt ℂ (fun x => a x / b x) 0 := by
  simpa only [div_eq_mul_inv] using ha.fun_mul (hb.fun_inv h)

theorem diff_eventually_lem_6 (h : Spec (.of S) ⟶ Y) {Z : E → S →+* ℂ}
    (IsConvexMeasureExistsPred82 : ∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) (h0 : ⊤ ≤ (Affine.schemesCurvesDef_170 (Z 0) ≫ h) ⁻¹ᵁ V)
    (s : Γ(Y, V)) : (∀ᶠ x in 𝓝 0, ⊤ ≤ (Affine.schemesCurvesDef_170 (Z x) ≫ h) ⁻¹ᵁ V) ∧
      DifferentiableAt ℂ (fun x => sectionValue (Affine.schemesCurvesDef_170 (Z x) ≫ h) V s) 0 := by
  obtain ⟨f, g, h1, h2⟩ := schemes_curves_ne_zero_lem_150 h h0 s
  have := (IsConvexMeasureExistsPred82 f).continuousAt.eventually_ne h1
  exact ⟨this.mono fun x hx => (h2 ℂ _ hx).1,
    (diff_eq_lem_72 (IsConvexMeasureExistsPred82 g) (IsConvexMeasureExistsPred82 f) h1).congr_of_eventuallyEq
    (this.mono fun x hx => (h2 ℂ _ hx).2)⟩

theorem diff_deriv_sum_eq_lem_4 {o : S →+* F} {i : F →+* S} {t : Fin n → S} (H : ∀ a,
    SchemesCurvesNs74 o i t a 0 0)
    (h : Spec (.of S) ⟶ Y) (h0 : ⊤ ≤ (Affine.schemesCurvesDef_170 o ≫ h) ⁻¹ᵁ V) (s : Γ(Y, V)) :
    ∃ c : Fin n → F, ∀ (e : F →+* ℂ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (Z : E → S →+* ℂ), Z 0 = e.comp o → (∀ x q, Z x (i q) = e q) →
      (∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) →
      fderiv ℂ (fun x => sectionValue (Affine.schemesCurvesDef_170 (Z x) ≫ h) V s) 0 =
        ∑ l, e (c l) • fderiv ℂ (fun x => Z x (t l)) 0 := by
  obtain ⟨f, g, h1, h2⟩ := schemes_curves_ne_zero_lem_150 h h0 s
  obtain ⟨c, hc⟩ := H f
  obtain ⟨c', hc'⟩ := H g
  refine ⟨(o f)⁻¹ • (c' - (o g / o f) • c), fun e E _ _ Z z0 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 => ?_⟩
  have n0 : Z 0 f ≠ 0 := by rw [z0]; exact (map_ne_zero e).2 h1
  have ne := (matrix_linear_ne_zero_lem_38 f).continuousAt.eventually_ne n0
  obtain ⟨D, d1, d2⟩ := deriv_eq_of_diff_lem_10 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  have d := diff_eq_lem_72 (matrix_linear_ne_zero_lem_38 g) (matrix_linear_ne_zero_lem_38 f) n0
  have k : fderiv ℂ (fun x => Z x g) 0 = fderiv ℂ (fun x => Z x g / Z x f * Z x f) 0 :=
    EventuallyEq.fderiv_eq (ne.mono fun x hx => (div_mul_cancel₀ _ hx).symm)
  rw [z0] at d1
  rw [fderiv_fun_mul d (matrix_linear_ne_zero_lem_38 f), ← d2, ← d2, hc e _ D d1, hc' e _ D d1, ← sub_eq_iff_eq_add',
    ← inv_smul_eq_iff₀ n0] at k
  rw [EventuallyEq.fderiv_eq (ne.mono fun x hx => (h2 ℂ _ hx).2), ← k, z0]
  simp only [← d2, map_zero, zero_add, smul_zero, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    map_mul, map_inv₀, map_sub, map_div₀, mul_smul, sub_smul, smul_sub, Finset.sum_sub_distrib,
    Finset.smul_sum, RingHom.comp_apply]

end

variable {F : Type} [Field F] {n : ℕ}

structure SchemesCurvesNs632 (A : SchemesCurvesPointsNs F) (n : ℕ) where
  S : Type
  [ring : CommRing S]
  [alg : Algebra F S]
  [polynomial_rings_prop_of_mvpoly_poly_lem_538 : Algebra (MvPolynomial (Fin n) F) S]
  [tower : IsScalarTower F (MvPolynomial (Fin n) F) S]
  [measurableDef_2 : Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S]
  θ : Complex.specOver F S ⟶ A.X
  [core_arithmetic_eq_lem_19028 : IsOpenImmersion (Complex.IsSchemesCurvesExistsPred136 θ)]
  o : S →ₐ[F] F
  one : 1 = Complex.schemesCurvesDef_564 o ≫ θ
  U : A.X.left.Opens
  le : ⊤ ≤ Complex.IsSchemesCurvesExistsPred136 θ ⁻¹ᵁ U
  sec : ∀ a, ∃ s, sectionValue (Complex.IsSchemesCurvesExistsPred136 θ) U s = a
  mem : ∀ x ∈ U, x ∈ Set.range (Complex.IsSchemesCurvesExistsPred136 θ)

attribute [instance] SchemesCurvesNs632.ring SchemesCurvesNs632.alg SchemesCurvesNs632.polynomial_rings_prop_of_mvpoly_poly_lem_538 SchemesCurvesNs632.tower SchemesCurvesNs632.measurableDef_2
    SchemesCurvesNs632.core_arithmetic_eq_lem_19028

theorem schemes_curves_exists_of_scheme_lem_12 (A : SchemesCurvesPointsNs F) : ∃ n, Nonempty (SchemesCurvesNs632 A n) := by
  obtain ⟨R, _, _, θ, _, w, hw⟩ :=
    Complex.SchemesCurvesStruct254 (1 : Complex.specOver F F ⟶ A.X)
  let _ : GrpObj (Over.mk A.X.hom) := A.grp
  have := smooth_of_grpObj A.X.hom
  have h0 : Complex.IsSchemesCurvesExistsPred136 θ ≫ A.X.hom = Affine.schemesCurvesDef_170 (algebraMap F R) := Over.w θ
  have h1 : Smooth (Affine.schemesCurvesDef_170 (algebraMap F R)) := h0 ▸ inferInstance
  have : Algebra.Smooth F R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 h1)
  have := RingHom.ker_isPrime w
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := F) (p := RingHom.ker w)
  have : IsOpenImmersion (Complex.IsSchemesCurvesExistsPred136 (Complex.schemesCurvesDef_564 (IsScalarTower.toAlgHom F R
    (Localization.Away f)) ≫ θ)) :=
    inferInstanceAs (IsOpenImmersion (Affine.schemesCurvesDef_170 (algebraMap R (Localization.Away f)) ≫
      Complex.IsSchemesCurvesExistsPred136 θ))
  obtain ⟨U, h2, h3, h4⟩ :=
    schemes_curves_exists_lem_268 (Complex.IsSchemesCurvesExistsPred136 (Complex.schemesCurvesDef_564
      (IsScalarTower.toAlgHom F R (Localization.Away f)) ≫ θ))
  refine ⟨n, ⟨⟨Localization.Away f, Complex.schemesCurvesDef_564 (IsScalarTower.toAlgHom F R _) ≫ θ,
    IsLocalization.Away.liftAlgHom f (f := w) (Ne.isUnit hf), ?_, U, h2, h3, h4⟩⟩⟩
  rw [hw, ← Category.assoc, ← Complex.schemes_curves_eq_lem_96]
  congr 2
  ext a
  simp

theorem schemes_curves_prop_lem_80 (A : SchemesCurvesPointsNs F) {R : Type} [CommRing R]
    (θ : Spec (.of R) ⟶ A.X.left)
    [IsOpenImmersion θ] (x : Spec (.of R)) : IsDomain R :=
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : Nonempty (Spec (.of R)) := ⟨x⟩
  (affine_isIntegral_iff _).1 (isIntegral_of_isOpenImmersion θ)

section
variable {S : Type} [CommRing S] [Algebra F S] [Algebra (MvPolynomial (Fin n) F) S]
  [IsScalarTower F (MvPolynomial (Fin n) F) S] [Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S]

theorem schemes_curves_eq_lem_3850 [IsDomain S] {f : S} (h : f ≠ 0) :
    Algebra.trdeg F (Localization.Away f) = n := by
  have : FaithfulSMul (MvPolynomial (Fin n) F) S := inferInstance
  have alg : Algebra.IsAlgebraic (MvPolynomial (Fin n) F) S := ⟨fun a => by
    obtain ⟨P⟩ : Nonempty (StandardEtalePresentation (MvPolynomial (Fin n) F) S) := inferInstance
    have hi : ∀ q : Polynomial (MvPolynomial (Fin n) F),
        IsAlgebraic (MvPolynomial (Fin n) F) (Polynomial.aeval P.x q) := fun q =>
      IsIntegral.isAlgebraic (adjoin_le_integralClosure ⟨P.f, P.monic_f, P.hasMap.1⟩
        (Polynomial.aeval_mem_adjoin_singleton _ _))
    obtain ⟨p, k, hp⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x a
    rw [← map_pow, mul_comm] at hp
    exact .of_mul (mem_nonZeroDivisors_of_ne_zero (by
      rw [map_pow]; exact (P.hasMap.2.pow k).ne_zero)) (hi _) (hp ▸ hi p)⟩
  have linear_recurrence_eq_lem_96 : Submonoid.powers f ≤ nonZeroDivisors _ := powers_le_nonZeroDivisors_of_noZeroDivisors h
  have := IsLocalization.isDomain_localization linear_recurrence_eq_lem_96
  have : FaithfulSMul S (Localization.Away f) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (IsLocalization.injective _ linear_recurrence_eq_lem_96)
  have := IsLocalization.isAlgebraic (Localization.Away f) (Submonoid.powers f)
  rw [← trdeg_add_eq F S, trdeg_eq_zero (R := S), add_zero,
    ← trdeg_add_eq F (MvPolynomial (Fin n) F), trdeg_eq_zero (R := MvPolynomial _ _), add_zero,
    MvPolynomial.trdeg_of_isDomain]
  simp

theorem schemes_curves_le_lem_110 (o : S →ₐ[F] F) : (n : WithBot ℕ∞) ≤ ringKrullDim S := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin n) F) S
  have := RingHom.ker_isPrime o
  have : ((RingHom.ker o).under (MvPolynomial (Fin n) F)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (o.comp (IsScalarTower.toAlgHom F _ _)).toRingHom
      fun r => ⟨_, (o.comp (IsScalarTower.toAlgHom F _ _)).commutes r⟩
  refine le_trans ?_ (Ideal.height_le_ringKrullDim_of_ne_top (RingHom.ker_ne_top o))
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    ((RingHom.ker o).under (MvPolynomial (Fin n) F)), mvpoly_poly_ideal_eq_lem_70]
  exact_mod_cast le_self_add

end

theorem SchemesCurvesNs632.schemes_curves_le_lem {A : SchemesCurvesPointsNs F} (C : SchemesCurvesNs632 A n) {R : Type} [CommRing R]
    (θ : Spec (.of R) ⟶ A.X.left) [IsOpenImmersion θ] (y : Spec (.of R)) :
    ringKrullDim R ≤ n := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have x : Spec (.of C.S) := Affine.schemesCurvesDef_170 C.o.toRingHom (IsLocalRing.closedPoint F)
  have := schemes_curves_prop_lem_80 A (Complex.IsSchemesCurvesExistsPred136 C.θ) x
  obtain ⟨a, ha⟩ := Affine.schemes_curves_eq_lem_3038 (θ ≫ A.X.hom)
  let _ := a.toAlgebra
  have := schemes_curves_prop_lem_80 A θ y
  have h1 : LocallyOfFiniteType (Affine.schemesCurvesDef_170 a) := ha ▸ inferInstance
  have : Algebra.FiniteType F R := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1
  obtain ⟨_, ⟨q, rfl⟩, h3⟩ := nonempty_preirreducible_inter
    (Complex.IsSchemesCurvesExistsPred136 C.θ).isOpenEmbedding.isOpen_range θ.isOpenEmbedding.isOpen_range ⟨_, x,
      rfl⟩ ⟨_, y, rfl⟩
  obtain ⟨f, h4, h5⟩ := Affine.ideal_prime_mem_lem_14 (S := C.S)
    (θ.isOpenEmbedding.isOpen_range.preimage (Complex.IsSchemesCurvesExistsPred136 C.θ).continuous) h3
  have linear_recurrence_eq_lem_96 : f ≠ 0 := fun e => h4 (e ▸ zero_mem _)
  have := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors linear_recurrence_eq_lem_96)
  obtain ⟨w, hw⟩ :=
    Affine.schemes_curves_eq_lem_3568 θ
    (Affine.schemesCurvesDef_170 (algebraMap C.S (Localization.Away f)) ≫ Complex.IsSchemesCurvesExistsPred136 C.θ) (by
    rintro _ ⟨x, rfl⟩
    exact h5 _ fun e => x.2.ne_top
      (Ideal.eq_top_of_isUnit_mem _ e (IsLocalization.Away.algebraMap_isUnit f)))
  obtain ⟨u, -, hu⟩ :=
    Complex.schemes_curves_eq_lem_1650 (X := A.X) (Over.homMk θ ha : Complex.specOver F R ⟶ A.X)
    (P := Complex.schemesCurvesDef_564 (IsScalarTower.toAlgHom F C.S (Localization.Away f)) ≫ C.θ) hw
  have im : IsOpenImmersion (Affine.schemesCurvesDef_170 w ≫ θ) := hw ▸ inferInstance
  have : IsOpenImmersion (Affine.schemesCurvesDef_170 w) := IsOpenImmersion.of_comp _ θ
  have inj : Function.Injective w := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff, ← Ideal.zero_eq_bot, ← nilradical_eq_zero R,
      ← PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    exact (Affine.schemesCurvesDef_170 w).isOpenEmbedding.isOpen_range.dense ⟨_, ⟨⊥, Ideal.isPrime_bot⟩, rfl⟩
  exact witt_subspace_le_lem_24 (K := F) ((trdeg_le_of_injective u (funext hu ▸ inj)).trans_eq
    (schemes_curves_eq_lem_3850 linear_recurrence_eq_lem_96))

theorem SchemesCurvesNs632.mvpoly_poly_ideal_eq_lem {A : SchemesCurvesPointsNs F} (C : SchemesCurvesNs632 A n) : schemesCurvesDef_874 A = n := by
  have e : topologicalKrullDim A.X.left = n := by
    refine le_antisymm ?_ ((schemes_curves_le_lem_110 C.o).trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim C.S).symm.trans_le
        (Complex.IsSchemesCurvesExistsPred136 C.θ).isOpenEmbedding.isInducing.topologicalKrullDim_le))
    rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
    refine iSup_le fun Z => ?_
    obtain ⟨x, hx⟩ := Z.2.nonempty
    obtain ⟨R, θ, _, ⟨y, rfl⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (U := ⊤) (x := x) trivial
    obtain ⟨Z', IsConvexMeasureExistsPred82⟩ := (TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding θ
      θ.isOpenEmbedding).surjective ⟨Z, y, hx⟩
    rw [← show TopologicalSpace.IrreducibleCloseds.map θ θ.continuous Z' = Z from
      congrArg Subtype.val IsConvexMeasureExistsPred82, θ.isOpenEmbedding.coheight_map]
    exact (Order.coheight_le_krullDim Z').trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le (C.schemes_curves_le_lem θ y))
  rw [schemesCurvesDef_874, e]
  rfl

theorem schemes_curves_eq_lem_3434 (A : SchemesCurvesPointsNs F) : Nonempty (SchemesCurvesNs632 A (schemesCurvesDef_874 A)) := by
  obtain ⟨n, ⟨C⟩⟩ := schemes_curves_exists_of_scheme_lem_12 A
  exact C.mvpoly_poly_ideal_eq_lem ▸ ⟨C⟩

end ExplicitBounds.AbelianVariety
