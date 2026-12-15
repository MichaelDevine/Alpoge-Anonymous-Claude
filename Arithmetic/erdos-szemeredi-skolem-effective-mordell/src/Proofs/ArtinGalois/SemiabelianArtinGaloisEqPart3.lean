import Proofs.AbelianHeights.CoreArithmeticNs144AbelianHeightsIdeal
import Proofs.SchemesCurves.SemiabelianSchemesCurvesIff
import Proofs.ArtinGalois.SemiabelianArtinGaloisEqPart2
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesEq
import Proofs.SchemesCurves.PolynomialRingsNs410AbelianHeights758

noncomputable section
namespace Arithmetic2.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry Limits CartesianMonoidalCategory NumberField Neron Arithmetic2.AbelianHeights.Dual CoreArithmeticNs2408 CoreArithmeticNs144

theorem artin_galois_eq_lem_3388 : IsSchemesCurvesIffPred10 := by
  intro K _ W _
  obtain ⟨A, c, θ, dim, hc, hθ⟩ := abelian_heights_eq_lem_1228 K W
  refine ⟨⟨A.X, A.grp, A.proper, A.integral⟩, fun P x => c.ArtinGaloisNs1958 P x, θ, dim, hθ, fun F _ P => ⟨c.schemes_curves_exists_lem_120 P, fun x h =>
    ⟨h.imp fun _ h => h.2.1, fun _ => h.smul c, fun σ => h.map c σ, fun E _ e i w => ⟨?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩⟩⟩⟩
  · exact (hc F _ x (h.imp fun _ h => h.2.1)).1 ⟨Additive.ofMul (Over.homMk P w), h⟩
  · subst core_arithmetic_eq_lem_15176
    obtain ⟨Q, -, hQ⟩ := PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.core_arithmetic_prop_lem_28 c e i (P := Over.homMk P w) h
    exact ⟨_, hQ⟩

theorem coreArithmeticDef_2934 : IsValIffPred4 := fun K => ⟨⟨schemesCurvesDef_76 K, SchemesCurvesNs530.prime_eq_zero_lem_22, inferInstanceAs (IsIso (𝟙 _))⟩,
  fun A B => ⟨SchemesCurvesNs530.sum_prod_mem_of_mvpoly_poly_lem A B, fst _ _, snd _ _, SchemesCurvesNs530.schemes_curves_eq_lem_338 A B,
    by rw [lift_fst_snd]; infer_instance, inferInstance, inferInstance⟩⟩

theorem artin_galois_eq_lem_5308 : IsArtinGaloisEqPred1728 := fun _ A _ _ _ _ ⟨φ⟩ =>
  CoreArithmeticNs2522.schemes_curves_prop_lem_220 (A := ⟨A.toOver, A.grp, A.proper, A.integral⟩) φ

theorem artin_galois_exists_lem_776 (g : ℕ) : ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K)
    (A : AbelianVariety K) (𝒩 : SchemesCurvesNs618 A (𝓞 K)), A.dim = g ∧ 𝒩.IsSchemeExistsPred2 ∧ IsProper 𝒩.hom := by
  open ArtinGaloisNs1692 in
  have hΔ : IsUnit artinGaloisDef_1346.Δ := by rw [artin_galois_eq_lem_4364]; exact isUnit_one
  open ArtinGaloisNs1692 in
  obtain ⟨E, c, -, dim, hc, -⟩ := abelian_heights_eq_lem_1228 artinGaloisDef_1156 artinGaloisDef_510
  obtain ⟨M, j, matrix_linear_le_lem_2338, -, pb, -⟩ := schemes_curves_eq_lem_3896 _ _ E c hΔ
    (by rw [← WeierstrassCurve.Projective.map_polynomial]; exact hc)
  have := M.proper
  obtain ⟨A, 𝒩, d, h, p⟩ : ∃ (A : AbelianVariety ArtinGaloisNs1692.artinGaloisDef_1156)
      (𝒩 : SchemesCurvesNs618 A (𝓞 ArtinGaloisNs1692.artinGaloisDef_1156)), A.dim = g ∧ SchemesCurvesNs66 𝒩.hom ∧ IsProper 𝒩.hom := by
    induction g with
    | zero => exact ⟨_, schemesCurvesDef_340 _ _, SchemesCurvesNs530.prime_eq_zero_lem_22, scheme_eq_lem_346, inferInstanceAs (IsProper (𝟙 _))⟩
    | succ n ih =>
      obtain ⟨A, 𝒩, d, h, p⟩ := ih
      have := 𝒩.smooth
      have s := (IsPullback.of_hasPullback A.toOver.hom E.X.hom).flip.paste_horiz pb
      rw [← 𝒩.isPullback.w] at s
      have top : IsPullback (pullback.lift _ _ ((Category.assoc _ _ _).trans s.w.symm)) (pullback.fst _ _)
          (pullback.fst 𝒩.hom M.space.hom) 𝒩.generic := IsPullback.of_right (by rwa [pullback.lift_snd])
        (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback 𝒩.hom M.space.hom).flip
      have p' : IsProper (pullback.fst 𝒩.hom M.space.hom ≫ 𝒩.hom) := inferInstance
      exact ⟨SchemesCurvesNs530.sum_prod_mem_of_mvpoly_poly_lem A ⟨E.X, E.grp, E.proper, E.integral⟩, ⟨_, pullback.fst 𝒩.hom M.space.hom ≫ 𝒩.hom,
        inferInstance, inferInstance, inferInstance, _, top.paste_vert 𝒩.isPullback⟩,
        (SchemesCurvesNs530.schemes_curves_eq_lem_338 _ _).trans (congrArg₂ (· + ·) d dim),
        h.sum_prod_mem_of_mvpoly_poly_lem (abelian_heights_prop_of_ideal_lem_4 (a := ArtinGaloisNs1692.IsArtinGaloisLtPred96) hΔ M), p'⟩
  exact ⟨_, inferInstance, A, 𝒩, d, h.schemes_curves_eq_of_scheme_lem_168 (.id_horiz _) 𝒩.isPullback.w, p⟩

theorem witt_subspace_eq_lem_566 (law : SchemesCurvesNs366) (red : SchemesCurvesNs730) : ArtinGaloisNs2320 := fun g =>
  let ⟨K, _, A, 𝒩, d, n, p⟩ := artin_galois_exists_lem_776 g
  let ⟨l, h, _⟩ := law K _ A 𝒩 n
  ⟨K, inferInstance, A, 𝒩, d, n, (red K A 𝒩 l p h).2⟩

end Arithmetic2.AbelianHeights.Semiabelian
