import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsExistsPart5
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsNonemptyPart2

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.ArtinGaloisNs2366
namespace CoreArithmeticNs2522

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

theorem Isomorphic.schemes_curves_nonempty_lem_4 {K : schemesCurvesDef_174} {A B : SchemesCurvesStruct128 K} (h : Isomorphic A B) :
    Nonempty (Grp.mk A.X ≅ Grp.mk B.X) := by
  obtain ⟨f, φ, h⟩ := h
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    schemes_curves_eq_lem_1340 (S := Set.univ) (Set.image_univ ▸ schemes_curves_eq_lem_2776
      (algebraMap K ArtinGaloisStruct462) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans
        ((congrArg SchemesCurvesGaloisNs2.schemesCurvesDef_356 (φ.map_add (.ofMul (P ≫ fst _ _))
        (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm)
    mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one,
    _root_.mul_one]

theorem schemes_curves_eq_lem_1542 : IsMatrixEqPred10 := fun _ _ _ _ _ h ⟨G, proper, smooth, ⟨ψ⟩⟩ =>
  ⟨G, proper, smooth, h.schemes_curves_nonempty_lem_4.map (· ≪≫ ψ)⟩

end CoreArithmeticNs2522

end

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.ArtinGaloisNs2366
namespace CoreArithmeticNs2522

open NumberField MvPolynomial TensorProduct

theorem PolynomialRingsNs1814.tensorLiouvilleDef_10 {K : schemesCurvesDef_174} {A : SchemesCurvesStruct128 K} {ι F Ω : Type} [Field F] [Field Ω]
    {c : WittSubspaceNs1084 A.X ι} {O : Subring K}
    {π : O} {i : K →+* F} (ψ : F →+* Ω) {T : Subring Ω} (law : PolynomialRingsNs1814 c O π (ψ.comp i) T) :
    PolynomialRingsNs1814 c O π i (T.comap ψ) := by
  let c' : SchemesCurvesNs208 A.X ι := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have gen : ∀ {x : ι → F}, CoreArithmeticNs18 (T.comap ψ) x 1 ↔ CoreArithmeticNs18 T (fun k => ψ (x k)) 1 := by
    simp [CoreArithmeticNs18]
  have co : ∀ {P : SchemesCurvesGaloisNs2 A i} {x}, c.SchemesCurvesNs414 P.schemesCurvesDef x →
      c.SchemesCurvesNs414 (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A ψ rfl P).schemesCurvesDef fun k => ψ (x k) :=
        fun h => SchemesCurvesNs208.SchemesCurvesNs540.map c' ψ h
  refine ⟨fun P Q x y hx hy convexMeasureDef_464 gy => ?_, fun Φ Ψ n m hΦ hΨ rel P x hx convexMeasureDef_464 => ?_⟩
  · obtain ⟨z', hz', -, all, j, ne, inv⟩ := law.sub _ _ _ _ (co hx) (co hy) (gen.1 convexMeasureDef_464) (gen.1 gy)
    obtain ⟨z, hz⟩ := c'.matrix_linear_exists_lem_1376 (P - Q).schemesCurvesDef
    obtain ⟨a, rfl⟩ :=
      (SchemesCurvesNs208.SchemesCurvesNs540.schemes_curves_eq_lem_2854 c' (co hz)).1
      (map_sub (SchemesCurvesGaloisNs2.schemesCurvesDef_528 A ψ rfl) P Q ▸ hz')
    have z₀ : z j ≠ 0 := fun h => ne (by simp [h])
    refine ⟨(Units.mk0 _ z₀)⁻¹ • z, (SchemesCurvesNs208.SchemesCurvesNs540.schemes_curves_eq_lem_2854 c' hz).2 ⟨_, rfl⟩,
      one_ne_zero, fun k => ?_, j,
      by simp [Units.smul_def, z₀]⟩
    refine Subring.mem_comap.2 (Set.mem_of_eq_of_mem ?_ (mul_mem (all k) inv))
    simp [Units.smul_def, field]
  · have := law.reduced Φ Ψ n m hΦ hΨ rel _ _ (co hx) (gen.1 convexMeasureDef_464)
    rwa [Subring.mem_comap, map_div₀, eval₂_comp_left]

theorem polynomial_rings_eq_lem_1142 : IsPolynomialRingsEqPred872 := by
  intro K _ A w E e ι c π law F _ _ _ _ R _ hR
  let := (e.comp (algebraMap K ArtinGaloisStruct462)).toAlgebra
  have : Algebra.IsAlgebraic ℚ ArtinGaloisStruct462 := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K ArtinGaloisStruct462 := .tower_top (K := ℚ) K
  obtain ⟨ψ⟩ := polynomial_rings_nonempty_lem_8 K F
  have hw : w = Place.primeSpectrumIdealDef_10 (E.e.comp (algebraMap K ArtinGaloisStruct462)) := by
    ext z
    exact E.above z
  obtain ⟨T, _, rfl, hT⟩ :=
    polynomial_rings_eq_lem_3062 ψ ⟨e, fun _ => rfl⟩ (S := valPrimeDef E.e) hR (Subring.ext fun z =>
    (Place.val_norm_iff_lem_10 (E.e.comp (algebraMap K ArtinGaloisStruct462))).symm.trans (hw ▸ .rfl))
  exact .tensorLiouvilleDef_10 _ (ψ.comp_algebraMap.symm ▸ law T hT)

end CoreArithmeticNs2522

end
