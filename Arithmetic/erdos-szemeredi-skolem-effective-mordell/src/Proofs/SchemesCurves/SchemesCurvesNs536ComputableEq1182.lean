import Proofs.SchemesCurves.SchemesCurvesNs92SchemesCurves228
import Proofs.SchemesCurves.SchemesCurvesNs536MvpolyPolyMem
import Proofs.SchemesCurves.SchemesCurvesNs36SchemesCurvesStruct78

namespace SchemesCurvesNs36.SchemesCurvesNs536

open ArtinGaloisNs790 Filter Topology CategoryTheory AlgebraicGeometry SchemesCurvesNs456 SchemesCurvesNs92 MonObj
section
variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme.{0}} {V : Y.Opens}

theorem computable_eq_lem_1182 {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ V) (w : R →+* S) :
    ⊤ ≤ (coreArithmeticDef_62 w ≫ P) ⁻¹ᵁ V ∧ ∀ s, ev (coreArithmeticDef_62 w ≫ P) V s = w (ev P V s) := by
  have h' : ⊤ ≤ (coreArithmeticDef_62 w ≫ P) ⁻¹ᵁ V := fun x _ => h (Set.mem_univ (coreArithmeticDef_62 w x))
  refine ⟨h', fun s => ?_⟩
  rw [ev, ev, dif_pos h, dif_pos h', ← Scheme.Hom.appLE_comp_appLE (coreArithmeticDef_62 w) P V ⊤ ⊤ h le_rfl]
  exact congrArg (fun f => f.hom (P.appLE V ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom w))

theorem schemes_curves_exists_lem_270 (j₀ : Spec (.of S) ⟶ Y) [IsOpenImmersion j₀] : ∃ U : Y.Opens, ⊤ ≤ j₀ ⁻¹ᵁ U ∧
    (∀ a, ∃ s, ev j₀ U s = a) ∧ ∀ x ∈ U, x ∈ Set.range j₀ := by
  have h : ⊤ ≤ j₀ ⁻¹ᵁ (j₀ ''ᵁ ⊤) := (j₀.preimage_image_eq ⊤).ge
  refine ⟨j₀ ''ᵁ ⊤, h, fun a => ⟨(j₀.appIso ⊤).inv ((Scheme.ΓSpecIso (.of S)).inv a), ?_⟩,
    fun _ ⟨y, _, e⟩ => ⟨y, e⟩⟩
  rw [ev, dif_pos h, ← Scheme.Hom.appIso_hom']
  simp

theorem schemes_curves_ne_zero_lem_78 (h : Spec (.of S) ⟶ Y) {Ω : Type} [Field Ω] {z₀ : S →+* Ω}
    (h0 : ⊤ ≤ (coreArithmeticDef_62 z₀ ≫ h) ⁻¹ᵁ V) (s : Γ(Y, V)) : ∃ f g : S, z₀ f ≠ 0 ∧
      ∀ (Ω' : Type) [Field Ω'] (z : S →+* Ω'), z f ≠ 0 →
        ⊤ ≤ (coreArithmeticDef_62 z ≫ h) ⁻¹ᵁ V ∧ ev (coreArithmeticDef_62 z ≫ h) V s = z g / z f := by
  obtain ⟨f, h1, h2⟩ := ideal_prime_mem_lem_22 (V.2.preimage h.continuous)
    (q := PrimeSpectrum.comap z₀ (IsLocalRing.closedPoint Ω)) (h0 (Set.mem_univ _))
  have h3 : ⊤ ≤ (coreArithmeticDef_62 (algebraMap S (Localization.Away f)) ≫ h) ⁻¹ᵁ V := fun x _ => h2 _ fun e =>
    x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ e (IsLocalization.Away.algebraMap_isUnit f))
  obtain ⟨⟨g, _, k, rfl⟩, e⟩ := IsLocalization.surj (Submonoid.powers f)
    (ev (coreArithmeticDef_62 (algebraMap S (Localization.Away f)) ≫ h) V s)
  refine ⟨f ^ (k + 1), g * f, ?_, fun Ω' _ z hz => ?_⟩
  · rw [map_pow]
    exact pow_ne_zero _ fun e => h1 (Ideal.mem_comap.2 (e ▸ Ideal.zero_mem _))
  · replace hz : z f ≠ 0 := fun e => hz (by simp [e])
    have c := IsLocalization.Away.lift_comp (S := Localization.Away f) f (g := z) hz.isUnit
    obtain ⟨h4, h5⟩ := computable_eq_lem_1182 h3 (IsLocalization.Away.lift f hz.isUnit)
    rw [← Category.assoc, ← schemes_curves_eq_lem_3266, c] at h4 h5
    refine ⟨h4, ?_⟩
    have := congrArg (IsLocalization.Away.lift f hz.isUnit) e
    simp only [map_mul, IsLocalization.Away.lift_eq, map_pow] at this
    rw [h5, map_mul, map_pow, ← this, _root_.mul_assoc, ← pow_succ, mul_div_cancel_right₀ _ (pow_ne_zero _ hz)]

variable {F E : Type} [Field F] [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

theorem diff_eq_lem_58 {a b : E → ℂ} (ha : DifferentiableAt ℂ a 0) (hb : DifferentiableAt ℂ b 0)
    (h : b 0 ≠ 0) : DifferentiableAt ℂ (fun x => a x / b x) 0 := by
  simpa only [div_eq_mul_inv] using ha.fun_mul (hb.fun_inv h)

theorem diff_eventually_lem_8 (h : Spec (.of S) ⟶ Y) {Z : E → S →+* ℂ}
    (IsConvexMeasureExistsPred82 : ∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) (h0 : ⊤ ≤ (coreArithmeticDef_62 (Z 0) ≫ h) ⁻¹ᵁ V)
    (s : Γ(Y, V)) : (∀ᶠ x in 𝓝 0, ⊤ ≤ (coreArithmeticDef_62 (Z x) ≫ h) ⁻¹ᵁ V) ∧
      DifferentiableAt ℂ (fun x => ev (coreArithmeticDef_62 (Z x) ≫ h) V s) 0 := by
  obtain ⟨f, g, h1, h2⟩ := schemes_curves_ne_zero_lem_78 h h0 s
  have := (IsConvexMeasureExistsPred82 f).continuousAt.eventually_ne h1
  exact ⟨this.mono fun x hx => (h2 ℂ _ hx).1, (diff_eq_lem_58 (IsConvexMeasureExistsPred82 g) (IsConvexMeasureExistsPred82 f) h1).congr_of_eventuallyEq
    (this.mono fun x hx => (h2 ℂ _ hx).2)⟩

theorem diff_deriv_sum_eq_lem_2 {o : S →+* F} {i : F →+* S} {t : Fin n → S} (H : ∀ a, SchemesCurvesNs758 o i t a 0 0)
    (h : Spec (.of S) ⟶ Y) (h0 : ⊤ ≤ (coreArithmeticDef_62 o ≫ h) ⁻¹ᵁ V) (s : Γ(Y, V)) :
    ∃ c : Fin n → F, ∀ (e : F →+* ℂ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
      (Z : E → S →+* ℂ), Z 0 = e.comp o → (∀ x q, Z x (i q) = e q) →
      (∀ a, DifferentiableAt ℂ (fun x => Z x a) 0) →
      fderiv ℂ (fun x => ev (coreArithmeticDef_62 (Z x) ≫ h) V s) 0 =
        ∑ l, e (c l) • fderiv ℂ (fun x => Z x (t l)) 0 := by
  obtain ⟨f, g, h1, h2⟩ := schemes_curves_ne_zero_lem_78 h h0 s
  obtain ⟨c, hc⟩ := H f
  obtain ⟨c', hc'⟩ := H g
  refine ⟨(o f)⁻¹ • (c' - (o g / o f) • c), fun e E _ _ Z z0 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 => ?_⟩
  have n0 : Z 0 f ≠ 0 := by rw [z0]; exact (map_ne_zero e).2 h1
  have ne := (matrix_linear_ne_zero_lem_38 f).continuousAt.eventually_ne n0
  obtain ⟨D, d1, d2⟩ := deriv_eq_of_diff_lem_6 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  have d := diff_eq_lem_58 (matrix_linear_ne_zero_lem_38 g) (matrix_linear_ne_zero_lem_38 f) n0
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

structure SchemesCurvesNs856 (A : SchemesCurvesNs602 F) (n : ℕ) where
  S : Type
  [ring : CommRing S]
  [alg : Algebra F S]
  [polynomial_rings_prop_of_mvpoly_poly_lem_538 : Algebra (MvPolynomial (Fin n) F) S]
  [tower : IsScalarTower F (MvPolynomial (Fin n) F) S]
  [measurableDef_2 : Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S]
  θ : schemesCurvesDef_228 F S ⟶ A.X
  [core_arithmetic_eq_lem_19028 : IsOpenImmersion (mvpoly_poly_le_of_submodule_lem θ)]
  o : S →ₐ[F] F
  one : 1 = mvpoly_poly_eq_lem_4 o ≫ θ
  U : A.X.left.Opens
  le : ⊤ ≤ mvpoly_poly_le_of_submodule_lem θ ⁻¹ᵁ U
  sec : ∀ a, ∃ s, ev (mvpoly_poly_le_of_submodule_lem θ) U s = a
  mem : ∀ x ∈ U, x ∈ Set.range (mvpoly_poly_le_of_submodule_lem θ)

attribute [instance] SchemesCurvesNs856.ring SchemesCurvesNs856.alg SchemesCurvesNs856.polynomial_rings_prop_of_mvpoly_poly_lem_538 SchemesCurvesNs856.tower SchemesCurvesNs856.measurableDef_2 SchemesCurvesNs856.core_arithmetic_eq_lem_19028

theorem schemes_curves_exists_lem_162 (A : SchemesCurvesNs602 F) : ∃ n, Nonempty (SchemesCurvesNs856 A n) := by
  obtain ⟨R, _, _, θ, _, w, hw⟩ := polynomial_rings_exists_lem_144 (1 : schemesCurvesDef_228 F F ⟶ A.X)
  let _ : GrpObj (Over.mk A.X.hom) := A.grp
  have := smooth_of_grpObj A.X.hom
  have h0 : mvpoly_poly_le_of_submodule_lem θ ≫ A.X.hom = coreArithmeticDef_62 (algebraMap F R) := Over.w θ
  have h1 : Smooth (coreArithmeticDef_62 (algebraMap F R)) := h0 ▸ inferInstance
  have : Algebra.Smooth F R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 h1)
  have := RingHom.ker_isPrime w
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := F) (p := RingHom.ker w)
  have : IsOpenImmersion (mvpoly_poly_le_of_submodule_lem (mvpoly_poly_eq_lem_4 (IsScalarTower.toAlgHom F R (Localization.Away f)) ≫ θ)) :=
    inferInstanceAs (IsOpenImmersion (coreArithmeticDef_62 (algebraMap R (Localization.Away f)) ≫ mvpoly_poly_le_of_submodule_lem θ))
  obtain ⟨U, h2, h3, h4⟩ :=
    schemes_curves_exists_lem_270 (mvpoly_poly_le_of_submodule_lem (mvpoly_poly_eq_lem_4 (IsScalarTower.toAlgHom F R (Localization.Away f)) ≫ θ))
  refine ⟨n, ⟨⟨Localization.Away f, mvpoly_poly_eq_lem_4 (IsScalarTower.toAlgHom F R _) ≫ θ,
    IsLocalization.Away.liftAlgHom f (f := w) (Ne.isUnit hf), ?_, U, h2, h3, h4⟩⟩⟩
  rw [hw, ← Category.assoc, ← computable_eq_lem_446]
  congr 2
  ext a
  simp

theorem matrix_linear_prop_of_mvpoly_poly_lem_2 (A : SchemesCurvesNs602 F) {R : Type} [CommRing R] (θ : Spec (.of R) ⟶ A.X.left)
    [IsOpenImmersion θ] (x : Spec (.of R)) : IsDomain R :=
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : Nonempty (Spec (.of R)) := ⟨x⟩
  (affine_isIntegral_iff _).1 (isIntegral_of_isOpenImmersion θ)

section
variable {S : Type} [CommRing S] [Algebra F S] [Algebra (MvPolynomial (Fin n) F) S]
  [IsScalarTower F (MvPolynomial (Fin n) F) S] [Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S]

theorem schemes_curves_eq_lem_1584 [IsDomain S] {f : S} (h : f ≠ 0) :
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

theorem schemes_curves_le_lem_220 (o : S →ₐ[F] F) : (n : WithBot ℕ∞) ≤ ringKrullDim S := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin n) F) S
  have := RingHom.ker_isPrime o
  have : ((RingHom.ker o).under (MvPolynomial (Fin n) F)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (o.comp (IsScalarTower.toAlgHom F _ _)).toRingHom
      fun r => ⟨_, (o.comp (IsScalarTower.toAlgHom F _ _)).commutes r⟩
  refine le_trans ?_ (Ideal.height_le_ringKrullDim_of_ne_top (RingHom.ker_ne_top o))
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    ((RingHom.ker o).under (MvPolynomial (Fin n) F)), mvpoly_poly_ideal_eq_lem_132]
  exact_mod_cast le_self_add

end

theorem SchemesCurvesNs856.artin_galois_le_lem_702 {A : SchemesCurvesNs602 F} (C : SchemesCurvesNs856 A n) {R : Type} [CommRing R]
    (θ : Spec (.of R) ⟶ A.X.left) [IsOpenImmersion θ] (y : Spec (.of R)) :
    ringKrullDim R ≤ n := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have x : Spec (.of C.S) := coreArithmeticDef_62 C.o.toRingHom (IsLocalRing.closedPoint F)
  have := matrix_linear_prop_of_mvpoly_poly_lem_2 A (mvpoly_poly_le_of_submodule_lem C.θ) x
  obtain ⟨a, ha⟩ := core_arithmetic_eq_lem_21352 (θ ≫ A.X.hom)
  let _ := a.toAlgebra
  have := matrix_linear_prop_of_mvpoly_poly_lem_2 A θ y
  have h1 : LocallyOfFiniteType (coreArithmeticDef_62 a) := ha ▸ inferInstance
  have : Algebra.FiniteType F R := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1
  obtain ⟨_, ⟨q, rfl⟩, h3⟩ := nonempty_preirreducible_inter
    (mvpoly_poly_le_of_submodule_lem C.θ).isOpenEmbedding.isOpen_range θ.isOpenEmbedding.isOpen_range ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
  obtain ⟨f, h4, h5⟩ := ideal_prime_mem_lem_22 (S := C.S)
    (θ.isOpenEmbedding.isOpen_range.preimage (mvpoly_poly_le_of_submodule_lem C.θ).continuous) h3
  have linear_recurrence_eq_lem_96 : f ≠ 0 := fun e => h4 (e ▸ zero_mem _)
  have := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors linear_recurrence_eq_lem_96)
  obtain ⟨w, hw⟩ := core_arithmetic_exists_of_abs_lem θ (coreArithmeticDef_62 (algebraMap C.S (Localization.Away f)) ≫ mvpoly_poly_le_of_submodule_lem C.θ) (by
    rintro _ ⟨x, rfl⟩
    exact h5 _ fun e => x.2.ne_top
      (Ideal.eq_top_of_isUnit_mem _ e (IsLocalization.Away.algebraMap_isUnit f)))
  obtain ⟨u, -, hu⟩ := schemes_curves_eq_lem_3796 (X := A.X) (Over.homMk θ ha : schemesCurvesDef_228 F R ⟶ A.X)
    (P := mvpoly_poly_eq_lem_4 (IsScalarTower.toAlgHom F C.S (Localization.Away f)) ≫ C.θ) hw
  have im : IsOpenImmersion (coreArithmeticDef_62 w ≫ θ) := hw ▸ inferInstance
  have : IsOpenImmersion (coreArithmeticDef_62 w) := IsOpenImmersion.of_comp _ θ
  have inj : Function.Injective w := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff, ← Ideal.zero_eq_bot, ← nilradical_eq_zero R,
      ← PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
    exact (coreArithmeticDef_62 w).isOpenEmbedding.isOpen_range.dense ⟨_, ⟨⊥, Ideal.isPrime_bot⟩, rfl⟩
  exact abs_le_lem_20 (K := F) ((trdeg_le_of_injective u (funext hu ▸ inj)).trans_eq (schemes_curves_eq_lem_1584 linear_recurrence_eq_lem_96))

theorem SchemesCurvesNs856.mvpoly_poly_ideal_eq_lem {A : SchemesCurvesNs602 F} (C : SchemesCurvesNs856 A n) : dim A = n := by
  have e : topologicalKrullDim A.X.left = n := by
    refine le_antisymm ?_ ((schemes_curves_le_lem_220 C.o).trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim C.S).symm.trans_le
        (mvpoly_poly_le_of_submodule_lem C.θ).isOpenEmbedding.isInducing.topologicalKrullDim_le))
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
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).trans_le (C.artin_galois_le_lem_702 θ y))
  rw [dim, e]
  rfl

theorem schemes_curves_eq_lem_954 (A : SchemesCurvesNs602 F) : Nonempty (SchemesCurvesNs856 A (dim A)) := by
  obtain ⟨n, ⟨C⟩⟩ := schemes_curves_exists_lem_162 A
  exact C.mvpoly_poly_ideal_eq_lem ▸ ⟨C⟩

end SchemesCurvesNs36.SchemesCurvesNs536
