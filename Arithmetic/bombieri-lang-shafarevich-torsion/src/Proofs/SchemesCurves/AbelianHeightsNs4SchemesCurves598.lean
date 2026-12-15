import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurves74

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 CategoryTheory AlgebraicGeometry MonObj CoreArithmeticNs1650.CoreArithmeticNs2796

namespace SchemesCurvesNs154

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {R : Type} [CommRing R] {i : K →+* R}

noncomputable def schemesCurvesDef_598 (f : A.X ⟶ A.X) [IsMonHom f] : ArtinGaloisNs1088 A i →+ ArtinGaloisNs1088 A i where
  toFun P := Additive.ofMul (P.hom ≫ f)
  map_zero' := one_comp f
  map_add' P Q := mul_comp P.hom Q.hom f

theorem schemes_curves_prop_lem_992 (f : A.X ⟶ A.X) [IsMonHom f] :
    SchemesCurvesNs36.SchemesCurvesNs918 (A := IsNormLePred22 A) (B := IsNormLePred22 A) (schemesCurvesDef_598 f : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 A) :=
  ⟨Limits.pullback.fst _ _ ≫ f.left, by rw [Category.assoc, Over.w, Limits.pullback.condition],
    fun P s h₁ _ => by
      rw [← Category.assoc, h₁]
      rfl⟩

theorem schemes_curves_prop_lem_1322 (f : A.X ⟶ A.X) [IsMonHom f]
    (h : SchemesCurvesNs36.SchemesCurvesNs918 (A := IsNormLePred22 A) (B := IsNormLePred22 A) (schemesCurvesDef_598 f : CoreArithmeticNs1034 A →+ CoreArithmeticNs1034 A))
    (e : AlgebraicNumbers →+* ℂ) (P : SchemesCurvesNs36.ArtinGaloisNs1088 (IsNormLePred22 A) (e.comp (algebraMap K AlgebraicNumbers))) :
    (SchemesCurvesNs36.ArtinGaloisNs1956.ext h e rfl rfl P).artinGaloisDef_16 = P.artinGaloisDef_16 ≫ f.left := by
  have hm : SchemesCurvesNs36.ArtinGaloisNs1956.artinGaloisDef_16 h = Limits.pullback.fst _ _ ≫ f.left := SchemesCurvesNs36.ArtinGaloisNs1956.schemes_curves_eq_lem_3946
    ((SchemesCurvesNs36.ArtinGaloisNs1956.schemes_curves_eq_lem_3386 h).trans (by
      rw [Category.assoc, Over.w]
      exact Limits.pullback.condition.symm))
    (fun P => (SchemesCurvesNs36.ArtinGaloisNs1956.schemes_curves_eq_lem_3652 h P).trans (by rw [SchemesCurvesNs36.ArtinGaloisNs1956.schemes_curves_eq_lem_216_assoc]; rfl))
  change SchemesCurvesNs36.ArtinGaloisNs1956.coeffSumDef_2 e rfl P ≫ SchemesCurvesNs36.ArtinGaloisNs1956.artinGaloisDef_16 h = _
  rw [hm, SchemesCurvesNs36.ArtinGaloisNs1956.schemes_curves_eq_lem_216_assoc]

end SchemesCurvesNs154

open SchemesCurvesNs154 in
theorem matrix_exists_lem_196 : SchemesCurvesNs154 := by
  intro K _ A e m c U t u x k Z X f law
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin (dim A)) (Fin (dim A)) ℂ, ∀ z,
      (u (T *ᵥ z)).artinGaloisDef_16 = (u z).artinGaloisDef_16 ≫ f.hom.hom.left := by
    have h := schemes_curves_prop_lem_992 (A := A) f.hom.hom
    obtain ⟨T, hT⟩ := schemes_curves_prop_lem_74 (A := IsNormLePred22 A) (B := IsNormLePred22 A) (e := e) (t := t) (t' := t)
      (u := u) (u' := u) h ⟨x.1, x.2, x.3, x.4⟩ ⟨x.1, x.2, x.3, x.4⟩
    exact ⟨T, fun z =>
      (congrArg SchemesCurvesNs36.ArtinGaloisNs1088.artinGaloisDef_16 (hT z)).symm.trans (schemes_curves_prop_lem_1322 f.hom.hom h e (u z))⟩
  obtain ⟨E, hE⟩ := Z.absDef_314.polynomial_rings_prop_lem_1754
  set M := Z.linear⁻¹ * T * Z.linear with hM
  let real : V (Fin (dim A)) →ₗ[ℝ] V (Fin (dim A)) :=
    E.symm.toLinearMap ∘ₗ (M.mulVecLin.restrictScalars ℝ) ∘ₗ E.toLinearMap
  have h_eq_hyp_3562 (a) : convex_measure_exists_lem_240 Z.Ω (real a) = M *ᵥ convex_measure_exists_lem_240 Z.Ω a := by
    simp [real, ← hE]
  have h_eq_hyp_5218 (a) : (Z.cover (real a)).artinGaloisDef_16 = (Z.cover a).artinGaloisDef_16 ≫ f.hom.hom.left := by
    rw [Z.schemes_curves_eq_lem_2768, Z.schemes_curves_eq_lem_2768, h_eq_hyp_3562, mulVec_mulVec, hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ Z.det_ne_zero.isUnit, Matrix.one_mul, ← mulVec_mulVec, hT]
  have hcov (a) : Z.cover (real a) = schemesCurvesDef_598 f.hom.hom (Z.cover a) := ArtinGaloisNs1088.ext (h_eq_hyp_5218 a)
  have rat (l) : IsRat (real (polynomial_rings_ne_zero_of_matrix_abs_lem l)) := by
    obtain ⟨l', hl'⟩ := Z.kernel (real (k • polynomial_rings_ne_zero_of_matrix_abs_lem l)) (by rw [hcov, Z.exponent, map_zero])
    exact ⟨k, l', Z.ne_zero, by rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, hl']⟩
  obtain ⟨p, hp⟩ := matrix_linear_eq_zero_of_submodule_lem_10 rat
  refine ⟨⟨p, real, fun a => (hp a).symm, ⟨M, fun a => by rw [law.period, h_eq_hyp_3562]⟩,
    fun a ha => ?_, fun σ a a' ha => ?_⟩, fun a => ?_⟩
  · obtain ⟨b, hb, hb'⟩ := PolynomialRingsNs1366.matrix_iff_lem_8.1 ((law.periods (linear_recurrence_eq_of_computable_lem (p a))).2 (by
      rw [hp, hcov, (law.periods (linear_recurrence_eq_of_computable_lem a)).1 (PolynomialRingsNs1366.matrix_iff_lem_8.2 ⟨a, ha, rfl⟩), map_zero]))
    rwa [← CoreArithmeticNs2794.inj_eq_lem_52 hb']
  · refine (law.action σ _ _).2 ?_
    have hm := (law.action σ a a').1 ha
    unfold AbelianHeightsBoundsNs2.ConvexMeasureNs1152 at hm ⊢
    rw [hp, hp, h_eq_hyp_5218, h_eq_hyp_5218, hm, Category.assoc]
  · change (Z.cover (real a)).hom = _
    rw [hcov]
    rfl

end CoreArithmeticNs2522.AbelianHeightsNs4
