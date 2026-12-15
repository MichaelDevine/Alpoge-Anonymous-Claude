import Proofs.SchemesCurves.SchemesCurvesNs92SchemesCurves228
import Proofs.SchemesCurves.SchemesCurvesNs92MvpolyPolyCont
import Proofs.SchemesCurves.SchemesCurvesNs92SchemesCurvesMem

namespace ArtinGaloisNs790.SchemesCurvesNs92

open CategoryTheory AlgebraicGeometry MonObj SchemesCurvesNs456 Filter Topology TensorProduct
open Algebra.TensorProduct (productMap)
variable {F : Type} [Field F] [Algebra F ℂ]

theorem MvpolyPolyStruct8 (A : SchemesCurvesNs602 F) : ∃ (S : Type) (_ : CommRing S) (_ : Algebra F S) (n : ℕ)
    (_ : Algebra (MvPolynomial (Fin n) F) S) (_ : IsScalarTower F (MvPolynomial (Fin n) F) S)
    (_ : Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S) (θ : schemesCurvesDef_228 F S ⟶ A.X)
    (_ : IsOpenImmersion (mvpoly_poly_le_of_submodule_lem θ)) (o : S →ₐ[F] ℂ), 1 = mvpoly_poly_eq_lem_4 o ≫ θ := by
  obtain ⟨R, _, _, θ, _, w, hw⟩ := polynomial_rings_exists_lem_144 (1 : schemesCurvesDef_228 F ℂ ⟶ A.X)
  let _ : GrpObj (Over.mk A.X.hom) := A.grp
  have := smooth_of_grpObj A.X.hom
  have h0 : mvpoly_poly_le_of_submodule_lem θ ≫ A.X.hom = coreArithmeticDef_62 (algebraMap F R) := Over.w θ
  have h1 : Smooth (coreArithmeticDef_62 (algebraMap F R)) := h0 ▸ inferInstance
  have : Algebra.Smooth F R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 h1)
  have := RingHom.ker_isPrime w
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := F) (p := RingHom.ker w)
  refine ⟨Localization.Away f, _, _, n, _, ‹_›, ‹_›, mvpoly_poly_eq_lem_4 (IsScalarTower.toAlgHom F R _) ≫ θ,
    inferInstanceAs (IsOpenImmersion (coreArithmeticDef_62 (algebraMap R (Localization.Away f)) ≫ mvpoly_poly_le_of_submodule_lem θ)),
    IsLocalization.Away.liftAlgHom f (f := w) (Ne.isUnit hf), ?_⟩
  rw [hw, ← Category.assoc, ← computable_eq_lem_446]
  congr 2
  ext a
  simp

theorem ideal_exists_of_prime_lem (A : SchemesCurvesNs602 F) : ∃ (g : ℕ) (e : OpenPartialHomeomorph (schemesCurvesDef_228 F ℂ ⟶ A.X) (Fin g → ℂ)),
    IsChart e ∧ (∀ N : ℕ, N ≠ 0 → Function.Surjective fun x : schemesCurvesDef_228 F ℂ ⟶ A.X => x ^ N) ∧
    (∀ φ : A.X ⟶ A.X, IsMonHom φ → DifferentiableAt ℂ (fun x => e (e.symm x ≫ φ)) 0) ∧
    ∀ c : (schemesCurvesDef_228 F ℂ ⟶ A.X) → (schemesCurvesDef_228 F ℂ ⟶ A.X), (∀ P, coreArithmeticDef_62 (starRingEnd ℂ) ≫ mvpoly_poly_le_of_submodule_lem P = mvpoly_poly_le_of_submodule_lem (c P)) →
      Continuous c ∧ DifferentiableAt ℂ (fun x => star (e (c (e.symm x)))) 0 := by
  obtain ⟨S, _, _, n, _, _, _, θ, _, o, ho⟩ := MvpolyPolyStruct8 A
  obtain ⟨t, e₀, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := schemes_curves_eventually_of_mvpoly_poly_lem (n := n) o
  have matrix_linear_eq_lem_4104 : e₀ o = 0 := funext fun l => by simp [a2]
  have mvpoly_poly_eq_lem_1986 : e₀.symm 0 = o := by rw [← matrix_linear_eq_lem_4104, e₀.left_inv a1]
  obtain ⟨e, e1, e2, matrix_linear_eq_lem_9940⟩ : ∃ e : OpenPartialHomeomorph (schemesCurvesDef_228 F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (mvpoly_poly_eq_lem_4 w ≫ θ) = e₀ w) ∧ ∀ x, e.symm x = mvpoly_poly_eq_lem_4 (e₀.symm x) ≫ θ :=
    ⟨e₀.lift_openEmbedding (schemes_curves_eq_lem_2496 θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (schemes_curves_eq_lem_2496 θ), fun _ => rfl⟩
  have matrix_linear_eq_lem_6810 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : schemesCurvesDef_228 F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      mvpoly_poly_eq_lem_4 (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (mvpoly_poly_eq_lem_4 (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z IsConvexMeasureExistsPred82 h1
    obtain ⟨f, g, k, h0, -, h2⟩ := core_arithmetic_eq_lem_236 θ h (congrArg mvpoly_poly_le_of_submodule_lem (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((IsConvexMeasureExistsPred82 (g (t l))).div ((IsConvexMeasureExistsPred82 f).pow (k (t l)))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (t l)))).congr ?_
    filter_upwards [(IsConvexMeasureExistsPred82 f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : IsChart e := ⟨e1, by rw [ho, e2, matrix_linear_eq_lem_4104], by
    simp only [matrix_linear_eq_lem_9940, schemes_curves_eq_lem_152]
    refine matrix_linear_eq_lem_6810 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by rw [← schemes_curves_eq_lem_152, Prod.fst_zero, Prod.snd_zero, mvpoly_poly_eq_lem_1986, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  refine ⟨n, e, hc, fun N hN P => ?_, fun φ _ => ?_, fun c hc => ?_⟩
  · obtain ⟨φ, hφ⟩ : ∃ φ : A.X ⟶ A.X, ∀ Q : schemesCurvesDef_228 F ℂ ⟶ A.X, Q ≫ φ = Q ^ N :=
      ⟨𝟙 A.X ^ N, fun Q => by rw [comp_pow, Category.comp_id]⟩
    have : IsProper (φ.left ≫ A.X.hom) := by rw [Over.w φ]; infer_instance
    have := IsProper.of_comp φ.left A.X.hom
    have := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
    have : Nonempty (Spec (.of S)) := ⟨coreArithmeticDef_62 o.toRingHom (IsLocalRing.closedPoint ℂ)⟩
    have hS : IsDomain S :=
      (affine_isIntegral_iff (.of S)).1 (isIntegral_of_isOpenImmersion (mvpoly_poly_le_of_submodule_lem θ))
    have : Surjective φ.left := ⟨by
      by_contra h1
      have h2 := φ.left.isClosedMap.isClosed_range.isOpen_compl
      obtain ⟨_, h3, q, rfl⟩ := nonempty_preirreducible_inter h2 (mvpoly_poly_le_of_submodule_lem θ).isOpenEmbedding.isOpen_range
        (Set.nonempty_compl.2 (mt Set.range_eq_univ.1 h1)) (Set.range_nonempty _)
      obtain ⟨f, h4, h5⟩ := ideal_prime_mem_lem_22 (h2.preimage (mvpoly_poly_le_of_submodule_lem θ).continuous) h3
      refine h4 (polynomial_rings_le_lem_1128 hS f ?_ ▸ Ideal.zero_mem _)
      filter_upwards [(cont_eq_lem_330 θ).continuousAt.preimage_mem_nhds (ho ▸ schemes_curves_mem_lem_168 hc hN)] with w hw
      obtain ⟨Q, hQ⟩ := hw
      by_contra core_arithmetic_eq_lem_23628
      exact h5 (PrimeSpectrum.comap w.toRingHom (IsLocalRing.closedPoint ℂ))
        (fun h => (IsLocalRing.mem_maximalIdeal _).1 h (Ne.isUnit core_arithmetic_eq_lem_23628))
        ⟨mvpoly_poly_le_of_submodule_lem Q (IsLocalRing.closedPoint ℂ),
          congrArg (fun P => mvpoly_poly_le_of_submodule_lem P (IsLocalRing.closedPoint ℂ)) ((hφ Q).trans hQ)⟩⟩
    obtain ⟨Q, hQ⟩ := schemes_curves_eq_of_surj_scheme_lem φ.left (mvpoly_poly_le_of_submodule_lem P)
    refine ⟨Over.homMk Q ?_, (hφ _).symm.trans (Over.OverMorphism.ext hQ)⟩
    rw [← Over.w φ, ← Over.w P]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.X.hom) hQ)
  · simp only [matrix_linear_eq_lem_9940, Category.assoc]
    exact (matrix_linear_eq_lem_6810 _ _ a3 (by rw [mvpoly_poly_eq_lem_1986, ← Category.assoc, ← ho, one_comp])).differentiableAt
  · have h0 : ∀ P : schemesCurvesDef_228 F ℂ ⟶ A.X, mvpoly_poly_le_of_submodule_lem P ≫ A.X.hom = coreArithmeticDef_62 (algebraMap F ℂ) := fun P => Over.w P
    have h1 : coreArithmeticDef_62 ((starRingEnd ℂ).comp (algebraMap F ℂ)) = coreArithmeticDef_62 (algebraMap F ℂ) := by
      rw [schemes_curves_eq_lem_3266, ← h0 1, ← Category.assoc, hc, h0, h0]
    let s : ℂ →ₐ[F] ℂ := ⟨starRingEnd ℂ, RingHom.congr_fun (schemes_curves_exists_lem_100 h1)⟩
    have h2 : ∀ P, c P = mvpoly_poly_eq_lem_4 s ≫ P := fun P => Over.OverMorphism.ext (hc P).symm
    have h3 : s.comp o = o := (schemes_curves_eq_lem_2496 θ).injective (by
      simp only [computable_eq_lem_446, Category.assoc, ← ho, comp_one])
    constructor
    · refine cont_prop_lem_58 fun R _ _ h => ?_
      simp only [h2, ← Category.assoc, ← computable_eq_lem_446]
      exact (cont_eq_lem_330 h).comp (IsCoreArithmeticEqPred10.continuous_iff.2 (continuous_pi fun a => (tendsto_iff_of_cont_lem_2 a).star))
    · refine differentiableAt_id.congr_of_eventuallyEq ?_
      filter_upwards [matrix_linear_eq_lem_4104 ▸ e₀.eventually_right_inverse' a1] with x hx
      funext l
      rw [matrix_linear_eq_lem_9940, h2, ← Category.assoc, ← computable_eq_lem_446, e2, Pi.star_apply, a2, id, ← congrFun hx l, a2,
        star_sub]
      exact congrArg₂ (· - ·) (star_star _) (DFunLike.congr_fun h3 _)

end ArtinGaloisNs790.SchemesCurvesNs92
