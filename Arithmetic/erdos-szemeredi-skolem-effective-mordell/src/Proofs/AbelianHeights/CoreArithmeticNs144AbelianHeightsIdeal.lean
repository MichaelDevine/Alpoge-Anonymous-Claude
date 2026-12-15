import Proofs.SchemesCurves.SchemesCurvesNs530SchemesCurvesEq
import Proofs.SchemesCurves.DualSchemesCurvesEqPart4
import Proofs.ArtinGalois.DualArtinGaloisLt
import Proofs.ArtinGalois.DualArtinGalois184
import Proofs.SchemesCurves.SchemesCurvesCubicNsCubicSchemesCurvesEq
import Proofs.AbelianHeights.CoreArithmeticNs2408AbelianHeightsEq
import Proofs.CoreArithmetic.CoreArithmeticNs2408CoreArithmeticEqPart3
import Proofs.SchemesCurves.CoreArithmeticNs144Ext
import Proofs.ArtinGalois.CoreArithmeticNs144ArtinGaloisExists

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs144
open CategoryTheory Limits AlgebraicGeometry NumberField Neron Dual CoreArithmeticNs2408 ArtinGaloisNs790 SchemesCurvesNs36 PolynomialRingsNs410 MvPolynomial CoreArithmeticNs2522

theorem abelian_heights_prop_of_ideal_lem_4 {O : Type} [CommRing O] {a : O} (hΔ : IsUnit (IsNormLePred22 a).Δ)
    (M : SchemesCurvesNs446 (Ideal.span {(IsNormLePred22 a).polynomial})) : SchemesCurvesNs66 M.space.hom := by
  have := M.proper
  refine schemes_curves_prop_of_ideal_prime_lem_12 _ fun R B _ _ _ _ _ _ z Q hQ gen q _ => ?_
  obtain ⟨r, rfl⟩ := Spec.map_surjective z
  obtain ⟨⟨e, y, h⟩, H⟩ := (core_arithmetic_eq_lem_24970 O _ _ 3 M (ArtinGaloisNs2618.artin_galois_prop_lem_372 _)).1 _ Q
  have statement_type_bridge : ∀ e y, IsCoeffNeZeroPred4 M Q e y → e = (algebraMap R _).comp r.hom := fun e y h => congrArg CommRingCat.Hom.hom
    (Spec.map_injective ((H e y h).2.2.1.symm.trans (hQ.trans (Spec.map_comp _ _).symm)))
  obtain rfl := statement_type_bridge e y h
  obtain ⟨y₀, eq, -, par⟩ := H _ y h
  obtain ⟨t, m, c, ψ, k, u, one, zero, o, e⟩ := mvpoly_poly_exists_of_ideal_prime_lem_2 r.hom hΔ y₀ eq (fun p _ b => by
    obtain ⟨c, g, hg⟩ := gen p b
    obtain ⟨k, w⟩ := M.cover (g (IsLocalRing.closedPoint _))
    obtain ⟨α, hα⟩ := convex_measure_prop_lem_20 g (M.artin_galois_eq_lem_7100 k) w
    have h' : IsCoeffNeZeroPred4 M Q ((c.toRingHom.comp α).comp ((M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k).comp C)) fun i => c (α (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (X i))) :=
      ⟨k, 1, c.toRingHom.comp α, by rw [← hg, ← hα, ← Category.assoc, schemes_curves_eq_of_scheme_lem_720], fun _ => rfl, fun _ =>
          (one_mul _).symm⟩
    rw [statement_type_bridge _ _ h'] at h'
    obtain ⟨t, ht⟩ := (par Q _ h').1 rfl
    exact ⟨c, fun i => α (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (X i)), k, t, (congrArg α (M.prop_fld_1554 k)).trans (map_one α), ht⟩) q
  obtain ⟨α, rfl⟩ := M.lift k _ ψ one zero
  exact ⟨t, m, c, Spec.map (CommRingCat.ofHom α) ≫ M.artin_galois_eq_lem_7100 k, (par _ _ ⟨k, 1, c.toRingHom.comp α,
    by rw [← Category.assoc, schemes_curves_eq_of_scheme_lem_720], o, fun _ => (one_mul _).symm⟩).2 ⟨u, e⟩⟩

theorem sum_prod_mem_of_mvpoly_poly_lem {K : Type} [Field K] {A B : AbelianVariety K} {h_step_hyp_38778 : SchemesCurvesNs618 A (𝓞 K)} {h_step_hyp_51582 : SchemesCurvesNs618 B (𝓞 K)}
    (polynomial_rings_eq_lem_1446 : SchemesCurvesNs66 h_step_hyp_38778.hom) (pB : SchemesCurvesNs66 h_step_hyp_51582.hom) : ∃ 𝒩 : SchemesCurvesNs618 (SchemesCurvesNs530.sum_prod_mem_of_mvpoly_poly_lem A B) (𝓞 K), SchemesCurvesNs66 𝒩.hom := by
  have := h_step_hyp_38778.smooth
  have := h_step_hyp_51582.smooth
  have := h_step_hyp_38778.separated
  have := h_step_hyp_51582.separated
  have := h_step_hyp_38778.quasiCompact
  have := h_step_hyp_51582.quasiCompact
  have h_step_hyp_23128 : A.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = h_step_hyp_38778.generic ≫ h_step_hyp_38778.hom :=
    h_step_hyp_38778.isPullback.w.symm
  have h_step_hyp_51692 : B.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = h_step_hyp_51582.generic ≫ h_step_hyp_51582.hom :=
    h_step_hyp_51582.isPullback.w.symm
  have s : IsPullback (pullback.snd A.toOver.hom B.toOver.hom ≫ h_step_hyp_51582.generic) (pullback.fst A.toOver.hom B.toOver.hom)
      h_step_hyp_51582.hom (h_step_hyp_38778.generic ≫ h_step_hyp_38778.hom) := by
    have := (IsPullback.of_hasPullback A.toOver.hom B.toOver.hom).flip.paste_horiz h_step_hyp_51582.isPullback
    rwa [h_step_hyp_23128] at this
  have top : IsPullback (pullback.map _ _ _ _ h_step_hyp_38778.generic h_step_hyp_51582.generic _ h_step_hyp_23128 h_step_hyp_51692)
      (pullback.fst A.toOver.hom B.toOver.hom) (pullback.fst h_step_hyp_38778.hom h_step_hyp_51582.hom) h_step_hyp_38778.generic :=
    IsPullback.of_right (by
      rw [show pullback.map _ _ _ _ h_step_hyp_38778.generic h_step_hyp_51582.generic _ h_step_hyp_23128 h_step_hyp_51692 ≫ pullback.snd h_step_hyp_38778.hom h_step_hyp_51582.hom =
        pullback.snd A.toOver.hom B.toOver.hom ≫ h_step_hyp_51582.generic from pullback.lift_snd _ _ _]
      exact s) (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback h_step_hyp_38778.hom h_step_hyp_51582.hom).flip
  exact ⟨{ left := pullback h_step_hyp_38778.hom h_step_hyp_51582.hom
           hom := pullback.fst h_step_hyp_38778.hom h_step_hyp_51582.hom ≫ h_step_hyp_38778.hom
           smooth := inferInstance
           separated := inferInstance
           quasiCompact := inferInstance
           generic := pullback.map _ _ _ _ h_step_hyp_38778.generic h_step_hyp_51582.generic _ h_step_hyp_23128 h_step_hyp_51692
           isPullback := top.paste_vert h_step_hyp_38778.isPullback }, polynomial_rings_eq_lem_1446.sum_prod_mem_of_mvpoly_poly_lem pB⟩

open ArtinGaloisNs1692 in
theorem abelian_heights_eq_lem_1192 : IsArtinGaloisExistsPred290 := by
  intro g
  have hΔ : IsUnit artinGaloisDef_1346.Δ := by rw [artin_galois_eq_lem_4364]; exact isUnit_one
  obtain ⟨E, c, -, dim, hc, -⟩ := abelian_heights_eq_lem_1228 artinGaloisDef_1156 artinGaloisDef_510
  obtain ⟨M, j, matrix_linear_le_lem_2338, -, pb, -⟩ := schemes_curves_eq_lem_3896 artinGaloisDef_1156 artinGaloisDef_1346 E c hΔ
    (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have := M.proper
  obtain ⟨A, 𝒩, d, h⟩ : ∃ (A : AbelianVariety artinGaloisDef_1156) (𝒩 : SchemesCurvesNs618 A (𝓞 artinGaloisDef_1156)),
      A.dim = g ∧ SchemesCurvesNs66 𝒩.hom := by
    induction g with
    | zero => exact ⟨_, schemesCurvesDef_340 _ _, SchemesCurvesNs530.prime_eq_zero_lem_22, scheme_eq_lem_346⟩
    | succ n ih =>
      obtain ⟨A, 𝒩, d, h⟩ := ih
      obtain ⟨h_step_hyp_40838, h'⟩ := sum_prod_mem_of_mvpoly_poly_lem (B := ⟨E.X, E.grp, E.proper, E.integral⟩) (h_step_hyp_51582 := ⟨M.space.left, M.space.hom, matrix_linear_le_lem_2338,
        inferInstance, inferInstance, j, pb⟩) h (abelian_heights_prop_of_ideal_lem_4 (a := IsArtinGaloisLtPred96) hΔ M)
      exact ⟨_, h_step_hyp_40838, (SchemesCurvesNs530.schemes_curves_eq_lem_338 _ _).trans (congrArg₂ (· + ·) d dim), h'⟩
  refine ⟨artinGaloisDef_1156, inferInstance, A, d, fun L _ _ a => ?_⟩
  obtain ⟨ψ, hψ⟩ := SchemesCurvesNs220.schemes_curves_prop_lem_976 a A
  exact ⟨_, ψ, SchemesCurvesNs220.schemesCurvesDef_858 a 𝒩, hψ, h.schemes_curves_eq_of_scheme_lem_168 (.of_hasPullback 𝒩.hom (Spec.map (CommRingCat.ofHom
    (RingOfIntegers.mapRingHom a)))) (SchemesCurvesNs220.schemesCurvesDef_858 a 𝒩).isPullback.w⟩

end Arithmetic2.AbelianHeights.CoreArithmeticNs144
