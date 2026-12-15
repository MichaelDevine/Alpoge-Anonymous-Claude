import Proofs.SchemesCurves.CoreArithmeticNs2408CoeffNeZero
import Proofs.AbelianHeights.DualAbelianHeights46

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.SchemesCurvesCubicNs
open Dual AlgebraicGeometry NumberField Neron ArtinGaloisNs790 SchemesCurvesNs36 PolynomialRingsNs410 MvPolynomial CategoryTheory Limits

private theorem schemes_curves_eq_of_scheme_lem_332 {Y Z : Scheme.{0}} {ι : Type} {U : ι → Scheme.{0}} (f : ∀ k, U k ⟶ Y)
    [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x) (g : ∀ k, U k ⟶ Z)
    (H : ∀ k l (R : CommRingCat.{0}) (a : Spec R ⟶ U k) (b : Spec R ⟶ U l), a ≫ f k = b ≫ f l → a ≫ g k = b ≫ g l) :
    ∃ j : Y ⟶ Z, ∀ k, f k ≫ j = g k := by
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι U f hf
  refine ⟨𝒰.glueMorphisms g fun (k l : ι) => ?_, fun k => 𝒰.ι_glueMorphisms _ _ k⟩
  refine Scheme.Cover.hom_ext (pullback (f k) (f l)).affineOpenCover.openCover _ _ fun t => ?_
  exact (Category.assoc _ _ _).symm.trans ((H k l _ _ _ ((Category.assoc _ _ _).trans
    ((congrArg _ pullback.condition).trans (Category.assoc _ _ _).symm))).trans (Category.assoc _ _ _))

private theorem schemes_curves_prop_of_scheme_lem_872 {W Y Z S : Scheme.{0}} {ι : Type} {U V : ι → Scheme.{0}} {j : W ⟶ Y} {p : W ⟶ Z}
    {q : Y ⟶ S} {s : Z ⟶ S} (f : ∀ k, U k ⟶ Y) [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x)
    {a : ∀ k, V k ⟶ U k} {e : ∀ k, V k ⟶ W} (sq : ∀ k, IsPullback (a k) (e k) (f k) j)
    (H : ∀ k, IsPullback (a k) (e k ≫ p) (f k ≫ q) s) : IsPullback j p q s := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Scheme.Cover.mkOfCovers ι U f hf) fun (k : ι) => ?_
  exact (H k).of_iso (sq k).flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (sq k).flip.isoPullback_hom_snd.symm)
    ((Category.comp_id _).trans ((sq k).flip.isoPullback_hom_fst_assoc _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)

section WittSubspaceNs1084
variable {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι R : Type} [CommRing R] (c : CoreArithmeticNs2522.WittSubspaceNs1084 Y ι)
  (O : Type) [CommRing O] [Algebra O K]

private def schemesCurvesDef_694 (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem mvpoly_poly_eq_lem_924 (k : ι) : SchemesCurvesGaloisNs4.specMap (schemesCurvesDef_694 c k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

private def mvpolyPolyDef_402 (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((schemesCurvesDef_694 c k).comp (algebraMap O K)) (c.ratio k)

omit [CommRing R] in
private theorem schemes_curves_eq_lem_1962 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    SchemesCurvesGaloisNs4.specMap (a.comp b) = SchemesCurvesGaloisNs4.specMap a ≫ SchemesCurvesGaloisNs4.specMap b := by
  rw [SchemesCurvesGaloisNs4.specMap, CommRingCat.ofHom_comp, Spec.map_comp]

omit [CommRing R] in
private theorem schemes_curves_eq_lem_1698 {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : SchemesCurvesGaloisNs4.specMap a = SchemesCurvesGaloisNs4.specMap b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem schemes_curves_eq_lem_702 {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (SchemesCurvesGaloisNs4.specMap a ≫ (c.affine k).fromSpec) ≫ Y.hom = SchemesCurvesGaloisNs4.specMap e) : a.comp (schemesCurvesDef_694 c k) = e :=
  schemes_curves_eq_lem_1698 (by rw [schemes_curves_eq_lem_1962, mvpoly_poly_eq_lem_924, ← h, Category.assoc])

private theorem schemes_curves_eq_lem_1104 {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left, c.domain l) →+* R}
    (H : SchemesCurvesGaloisNs4.specMap a ≫ (c.affine k).fromSpec = SchemesCurvesGaloisNs4.specMap b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (schemesCurvesDef_694 c k) = b.comp (schemesCurvesDef_694 c l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, matrix_linear_eq_lem_13958⟩ := PolynomialRingsNs410.SchemesCurvesNs836.schemes_curves_le_lem_178 (c.affine k) a
  obtain ⟨hl, artin_galois_le_lem_2990⟩ := PolynomialRingsNs410.SchemesCurvesNs836.schemes_curves_le_lem_178 (c.affine l) b
  refine ⟨?_, schemes_curves_eq_lem_702 c ?_, fun i => ?_⟩
  · rw [← matrix_linear_eq_lem_13958, ← PolynomialRingsNs410.SchemesCurvesNs836.mvpoly_poly_tot_deg_iff_lem_10 hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, schemes_curves_eq_lem_1962, mvpoly_poly_eq_lem_924, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← matrix_linear_eq_lem_13958, ← matrix_linear_eq_lem_13958, ← artin_galois_le_lem_2990]
    exact this.trans (congrArg (fun P => _ * ev P _ _) H)

private theorem schemes_curves_eq_of_mvpoly_poly_lem_138 {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (mvpolyPolyDef_402 c O k p) =
      eval₂ ((a.comp (schemesCurvesDef_694 c k)).comp (algebraMap O K)) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem mvpoly_poly_exists_lem_290 [IsFractionRing O K] (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ∈ nonZeroDivisors O ∧
      s * schemesCurvesDef_694 c k (algebraMap O K o) = mvpolyPolyDef_402 c O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := PolynomialRingsNs410.SchemesCurvesNs836.schemes_curves_le_lem_178 (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (schemesCurvesDef_694 c k) (c.ratio k) := by
    have := hp _ (schemesCurvesDef_694 c k) (Over.homMk (SchemesCurvesGaloisNs4.specMap (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [SchemesCurvesGaloisNs4.specMap, ← mvpoly_poly_eq_lem_924])) hk
    exact (e s).symm.trans (this.trans (congrArg (p.eval₂ _) (funext fun i => e _)))
  subst hs
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨x, o⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) a
    refine ⟨o, C x, o.2, ?_⟩
    rw [eval₂_C, ← map_mul, mvpolyPolyDef_402, eval₂Hom_C, RingHom.comp_apply]
    exact congrArg _ h
  | add p q hp hq =>
    obtain ⟨o, p', ho, hp⟩ := hp
    obtain ⟨o', q', ho', hq⟩ := hq
    refine ⟨o * o', p' * C o' + q' * C o, mul_mem ho ho', ?_⟩
    rw [map_add, map_mul (mvpolyPolyDef_402 c O k) p', map_mul (mvpolyPolyDef_402 c O k) q', ← hp, ← hq, eval₂_add]
    simp only [mvpolyPolyDef_402, eval₂Hom_C, RingHom.comp_apply, map_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨o, p', ho, hp⟩ := hp
    refine ⟨o, p' * X i, ho, ?_⟩
    rw [map_mul, ← hp, eval₂_mul, eval₂_X, mvpolyPolyDef_402, eval₂Hom_X']
    ring

private theorem schemes_curves_exists_lem_68 (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

variable {c O} {I : Ideal (MvPolynomial ι O)} (M : CoreArithmeticNs2522.SchemesCurvesNs446 I)
  {α : ∀ k, M.ring k →+* Γ(Y.left, c.domain k)} (hα : ∀ k, (α k).comp (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k) = mvpolyPolyDef_402 c O k)
include hα

private theorem schemes_curves_eq_of_mvpoly_poly_lem_146 (k : ι) (p : MvPolynomial ι O) : α k (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k p) = mvpolyPolyDef_402 c O k p :=
  RingHom.congr_fun (hα k) p

private theorem schemes_curves_eq_lem_528 (k i : ι) : α k (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (X i)) = c.ratio k i :=
  (schemes_curves_eq_of_mvpoly_poly_lem_146 M hα k _).trans (eval₂Hom_X' _ _ _)

private theorem schemes_curves_exists_lem_36 (k : ι) (o : O) : α k (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (C o)) = schemesCurvesDef_694 c k (algebraMap O K o) :=
  (schemes_curves_eq_of_mvpoly_poly_lem_146 M hα k _).trans (eval₂Hom_C _ _ _)

private theorem schemes_curves_prop_lem_996 [Nontrivial O] [IsFractionRing O K]
    (det_exists_lem_30 : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors O, M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (C o) * s = 0) (k : ι) :
    IsPullback (SchemesCurvesGaloisNs4.specMap (α k)) ((c.affine k).fromSpec ≫ Y.hom) (M.artin_galois_eq_lem_7100 k ≫ M.space.hom)
      (SchemesCurvesGaloisNs4.specMap (algebraMap O K)) := by
  rw [M.prop_fld_1150, ← mvpoly_poly_eq_lem_924]
  let := (α k).toAlgebra
  have : IsLocalization ((nonZeroDivisors O).map ((M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k).comp C)) Γ(Y.left, c.domain k) :=
    { map_units := by
        rintro ⟨_, o, ho, rfl⟩
        exact (schemes_curves_exists_lem_36 M hα k o).symm ▸
          (IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ho)).map (schemesCurvesDef_694 c k)
      surj := fun s => by
        obtain ⟨o, q, ho, h⟩ := mvpoly_poly_exists_lem_290 c O k s
        exact ⟨(M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k q, ⟨_, o, ho, rfl⟩),
          (congrArg _ (schemes_curves_exists_lem_36 M hα k o)).trans (h.trans (schemes_curves_eq_of_mvpoly_poly_lem_146 M hα k q).symm)⟩
      exists_of_eq := fun {x y} h => by
        obtain ⟨o, ho, e⟩ := det_exists_lem_30 k (x - y) (by rw [map_sub]; exact sub_eq_zero.2 h)
        exact ⟨⟨_, o, ho, rfl⟩, by rw [← sub_eq_zero, ← mul_sub]; exact e⟩ }
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization ((M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k).comp C)
    (schemesCurvesDef_694 c k) (RingHom.ext fun o => (schemes_curves_exists_lem_36 M hα k o).symm) (nonZeroDivisors O))

private theorem schemes_curves_eq_lem_1656 : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = SchemesCurvesGaloisNs4.specMap (α k) ≫ M.artin_galois_eq_lem_7100 k := by
  refine schemes_curves_eq_of_scheme_lem_332 _ (schemes_curves_exists_lem_68 c) _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := schemes_curves_eq_lem_1104 c (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [schemes_curves_exists_lem_36 M hα] using RingHom.congr_fun h1 (algebraMap O K o))
    fun i => by simpa [schemes_curves_eq_lem_528 M hα] using h2 i
  rwa [schemes_curves_eq_lem_1962, schemes_curves_eq_lem_1962, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k, (c.affine k).fromSpec ≫ j = SchemesCurvesGaloisNs4.specMap (α k) ≫ M.artin_galois_eq_lem_7100 k)
include hj

private theorem schemes_curves_eq_lem_3112 (k : ι) : j ⁻¹ᵁ (M.artin_galois_eq_lem_7100 k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := schemes_curves_exists_lem_68 c x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.artin_galois_eq_lem_7100 k).opensRange) = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← schemes_curves_eq_lem_528 M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem schemes_curves_prop_lem_860 [Nontrivial O] [IsFractionRing O K]
    (det_exists_lem_30 : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors O, M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (C o) * s = 0) :
    IsPullback j Y.hom M.space.hom (SchemesCurvesGaloisNs4.specMap (algebraMap O K)) :=
  schemes_curves_prop_of_scheme_lem_872 M.artin_galois_eq_lem_7100 M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((schemes_curves_eq_lem_3112 M hα hj k).trans (c.affine k).opensRange_fromSpec.symm)) (schemes_curves_prop_lem_996 M hα det_exists_lem_30)

end WittSubspaceNs1084

section Cubic
variable {O : Type} [CommRing O]

private theorem artin_galois_prop_lem_372 (W : WeierstrassCurve.Projective O) : W.polynomial.IsHomogeneous 3 := by
  have x := isHomogeneous_X O (0 : Fin 3)
  have y := isHomogeneous_X O (1 : Fin 3)
  have z := isHomogeneous_X O (2 : Fin 3)
  have c := fun a : O => isHomogeneous_C (Fin 3) a
  rw [WeierstrassCurve.Projective.polynomial]
  exact ((((y.pow 2).mul z).add ((((c _).mul x).mul y).mul z)).add (((c _).mul y).mul (z.pow 2))).sub
    ((((x.pow 3).add (((c _).mul (x.pow 2)).mul z)).add (((c _).mul x).mul (z.pow 2))).add ((c _).mul (z.pow 3)))

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem ideal_mem_of_mvpoly_poly_lem_14 {ι : Type} {f : MvPolynomial ι O} {d : ℕ} (hf : f.IsHomogeneous d) :
    ∀ p ∈ Ideal.span {f}, ∀ n, homogeneousComponent n p ∈ Ideal.span {f} :=
  fun _ => homogeneousComponent_mem_of_mem
    (Ideal.homogeneous_span _ _ fun _ hx => ⟨d, (Set.mem_singleton_iff.1 hx) ▸ hf⟩)

private def artin_galois_iff_of_mvpoly_poly_lem_72 {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι : Type} (c : SchemesCurvesNs6 Y ι) : CoreArithmeticNs2522.WittSubspaceNs1084 Y ι :=
  ⟨c.U, c.t, c.mvpolyPolyIdealDef_66, c.cover, c.one, c.inf, c.mul, c.gen⟩

variable {K : AlgClosureLoc10} [Algebra O K] {A : SchemesCurvesNs602 K} {c : SchemesCurvesNs6 A.X (Fin 3)} {W : WeierstrassCurve.Projective O}

private theorem schemes_curves_eq_zero_lem_16 (hA : MvpolyPolyStruct304 A c (map (algebraMap O K) W.polynomial)) (k : Fin 3) :
    mvpolyPolyDef_402 (artin_galois_iff_of_mvpoly_poly_lem_72 c) O k W.polynomial = 0 := by
  obtain ⟨hk, e⟩ := PolynomialRingsNs410.SchemesCurvesNs836.schemes_curves_le_lem_178 (c.mvpolyPolyIdealDef_66 k) (RingHom.id _)
  let P : ArtinGaloisNs1088 A (schemesCurvesDef_694 (artin_galois_iff_of_mvpoly_poly_lem_72 c) k) := Additive.ofMul (Over.homMk
    (SchemesCurvesGaloisNs4.specMap (RingHom.id _) ≫ (c.mvpolyPolyIdealDef_66 k).fromSpec) ((Category.assoc _ _ _).trans
      ((congrArg (SchemesCurvesGaloisNs4.specMap (RingHom.id _) ≫ ·) (mvpoly_poly_eq_lem_924 (artin_galois_iff_of_mvpoly_poly_lem_72 c) k).symm).trans
        ((schemes_curves_eq_lem_1962 (RingHom.id _) (schemesCurvesDef_694 (artin_galois_iff_of_mvpoly_poly_lem_72 c) k)).symm.trans
          (congrArg SchemesCurvesGaloisNs4.specMap (RingHom.id_comp _))))))
  have h1 : c.ArtinGaloisNs1958 P.artinGaloisDef_16 fun i => c.t k i :=
    ⟨k, hk, by simp only [c.one]; exact isUnit_one, fun i => by
      show c.t k i = c.t k k * _
      rw [c.one]
      exact (e _).symm.trans (one_mul _).symm⟩
  have := (hA _ (schemesCurvesDef_694 (artin_galois_iff_of_mvpoly_poly_lem_72 c) k) (fun i => c.t k i) ⟨k, by simp only [c.one]; exact isUnit_one⟩).1 ⟨P, h1⟩
  exact (MvPolynomial.eval₂_map _ _ _ _).symm.trans this

private theorem ideal_mem_of_mvpoly_poly_lem_70 (hA : MvpolyPolyStruct304 A c (map (algebraMap O K) W.polynomial)) (k : Fin 3)
    (p : MvPolynomial (Fin 3) O) (hp : mvpolyPolyDef_402 (artin_galois_iff_of_mvpoly_poly_lem_72 c) O k p = 0) :
    map (algebraMap O K) p ∈ Ideal.span {map (algebraMap O K) W.polynomial, X k - 1} := by
  let J : Ideal (MvPolynomial (Fin 3) K) := Ideal.span {map (algebraMap O K) W.polynomial, X k - 1}
  let π : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) K ⧸ J := Ideal.Quotient.mk J
  have hπ : ∀ q, eval₂ (π.comp C) (fun i => π (X i)) q = π q := fun q =>
    (eval₂_comp_left π C X q).symm.trans (congrArg π (eval₂_eta q))
  have h1 : π (X k) = 1 :=
    (Ideal.Quotient.eq (I := J)).2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) |>.trans (map_one π)
  have u : IsUnit ((fun i => π (X i)) k) := by
    show IsUnit (π (X k))
    rw [h1]
    exact isUnit_one
  have hf : eval₂ (π.comp C) (fun i => π (X i)) (map (algebraMap O K) W.polynomial) = 0 :=
    (hπ _).trans ((Ideal.Quotient.eq_zero_iff_mem (I := J)).2 (Ideal.subset_span (Set.mem_insert _ _)))
  obtain ⟨P, hP⟩ := (hA (MvPolynomial (Fin 3) K ⧸ J) (π.comp C) (fun i => π (X i)) ⟨k, u⟩).2 hf
  obtain ⟨hk, hy⟩ := PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.artin_galois_eq_lem_7100 c hP k
  have hk' := hk.2 u
  have r := PolynomialRingsNs410.SchemesCurvesNs836.rep (c.mvpolyPolyIdealDef_66 k) hk'
  have hc : (PolynomialRingsNs410.SchemesCurvesNs836.abelianHeightsDef_758 hk').comp (schemesCurvesDef_694 (artin_galois_iff_of_mvpoly_poly_lem_72 c) k) = π.comp C :=
    schemes_curves_eq_lem_702 (artin_galois_iff_of_mvpoly_poly_lem_72 c) ((congrArg (· ≫ _) r).trans (Over.w P.hom))
  have mvpolyPolyMvpolyDef_202 : (fun i => PolynomialRingsNs410.SchemesCurvesNs836.abelianHeightsDef_758 hk' ((artin_galois_iff_of_mvpoly_poly_lem_72 c).ratio k i)) = fun i => π (X i) := funext fun i => by
    have h4 : π (X i) = π (X k) * ev P.artinGaloisDef_16 (c.U k) (c.t k i) := hy u i
    exact (PolynomialRingsNs410.SchemesCurvesNs836.mvpoly_poly_eq_lem_994 hk' _).symm.trans (h4.trans (by rw [h1]; exact one_mul _)).symm
  have h2 : eval₂ ((π.comp C).comp (algebraMap O K)) (fun i => π (X i)) p = 0 :=
    (congrArg₂ (fun φ g => eval₂ (φ.comp (algebraMap O K)) g p) hc mvpolyPolyMvpolyDef_202).symm.trans
      ((schemes_curves_eq_of_mvpoly_poly_lem_138 (artin_galois_iff_of_mvpoly_poly_lem_72 c) O (PolynomialRingsNs410.SchemesCurvesNs836.abelianHeightsDef_758 hk') p).symm.trans ((congrArg (PolynomialRingsNs410.SchemesCurvesNs836.abelianHeightsDef_758 hk') hp).trans (map_zero _)))
  have h3 := (MvPolynomial.eval₂_map (algebraMap O K) (fun i => π (X i)) (π.comp C) p).trans h2
  exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).1 ((hπ _).symm.trans h3)

omit [Algebra O K] in
private theorem ideal_exists_of_mvpoly_poly_lem {F : Type} [Field F] [Algebra O F] [IsFractionRing O F] (k : Fin 3)
    (f p : MvPolynomial (Fin 3) O) (h : map (algebraMap O F) p ∈ Ideal.span {map (algebraMap O F) f, X k - 1}) :
    ∃ o ∈ nonZeroDivisors O, C o * p ∈ Ideal.span {f, X k - 1} := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
  letI := MvPolynomial.algebraMvPolynomial (σ := Fin 3) (R := O) (S := F)
  obtain ⟨⟨a', _, matrix_linear_le_lem_2040, h_le_hyp_1830, rfl⟩, ha⟩ := IsLocalization.surj ((nonZeroDivisors O).map (C (σ := Fin 3))) a
  obtain ⟨⟨b', _, polynomial_rings_le_lem_1078, h_step_hyp_43854, rfl⟩, hb⟩ := IsLocalization.surj ((nonZeroDivisors O).map (C (σ := Fin 3))) b
  have matrix_linear_eq_lem_13958 : map (algebraMap O F) a' = a * C (algebraMap O F matrix_linear_le_lem_2040) := by rw [← map_C]; exact ha.symm
  have artin_galois_le_lem_2990 : map (algebraMap O F) b' = b * C (algebraMap O F polynomial_rings_le_lem_1078) := by rw [← map_C]; exact hb.symm
  refine ⟨matrix_linear_le_lem_2040 * polynomial_rings_le_lem_1078, mul_mem h_le_hyp_1830 h_step_hyp_43854, ?_⟩
  have e : C (matrix_linear_le_lem_2040 * polynomial_rings_le_lem_1078) * p = C polynomial_rings_le_lem_1078 * a' * f + C matrix_linear_le_lem_2040 * b' * (X k - 1) := by
    apply map_injective (algebraMap O F) (IsFractionRing.injective O F)
    simp only [map_mul, map_add, map_sub, map_C, map_X, map_one, matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, ← hab]
    ring
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))

private theorem schemes_curves_prop_of_ideal_lem_110 (hS : AbelianHeightsNs118) (hΔ : IsUnit W.Δ)
    (M : CoreArithmeticNs2522.SchemesCurvesNs446 (Ideal.span {W.polynomial})) (k : Fin 3) :
    letI := ((M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k).comp C).toAlgebra; Algebra.Smooth O (M.ring k) := by
  letI := ((M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k).comp C).toAlgebra
  let φ : MvPolynomial (Fin 3) O →ₐ[O] M.ring k := ⟨M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k, fun _ => rfl⟩
  have surj : Function.Surjective φ := fun s =>
    let ⟨_, p, _, e⟩ := M.combinatorics_graph_eq_lem_462 k s
    ⟨p, e⟩
  have ker : RingHom.ker φ = Ideal.span {W.polynomial, X k - 1} := by
    refine le_antisymm (fun p hp => ?_) ((Ideal.span_le (I := RingHom.ker φ)).2 ?_)
    · let J : Ideal (MvPolynomial (Fin 3) O) := Ideal.span {W.polynomial, X k - 1}
      let π : MvPolynomial (Fin 3) O →+* MvPolynomial (Fin 3) O ⧸ J := Ideal.Quotient.mk J
      obtain ⟨β, hβ⟩ := M.lift k (MvPolynomial (Fin 3) O ⧸ J) π
        (((Ideal.Quotient.eq (I := J)).2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))).trans (map_one π))
        fun q hq => (Ideal.Quotient.eq_zero_iff_mem (I := J)).2
          (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) hq)
      have : π p = 0 := (RingHom.congr_fun hβ p).symm.trans ((congrArg β (RingHom.mem_ker.1 hp)).trans (map_zero β))
      exact (Ideal.Quotient.eq_zero_iff_mem (I := J)).1 this
    · rintro q (rfl | rfl)
      · exact M.polynomial_rings_le_lem_78 k _ (Ideal.subset_span rfl)
      · show M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (X k - 1) = 0
        rw [map_sub, M.prop_fld_1554, map_one, sub_self]
  exact hS O (M.ring k) W k φ hΔ surj ker

private theorem schemes_curves_prop_of_ideal_lem_278 (hS : AbelianHeightsNs118) (hΔ : IsUnit W.Δ) (M : CoreArithmeticNs2522.SchemesCurvesNs446 (Ideal.span {W.polynomial}))
    (k : Fin 3) : Smooth (M.artin_galois_eq_lem_7100 k ≫ M.space.hom) := by
  rw [M.prop_fld_1150, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact schemes_curves_prop_of_ideal_lem_110 hS hΔ M k

end Cubic

attribute [local instance] CoreArithmeticNs2522.SchemesCurvesNs446.commRing

theorem abelian_heights_exists_lem_34 : SchemesCurvesCubicNs := by
  intro K _ W A c hΔ hA
  obtain ⟨M⟩ := CoreArithmeticNs2522.SchemesCurvesNs446.schemes_curves_nonempty_of_mvpoly_poly_lem _ (ideal_mem_of_mvpoly_poly_lem_14 (artin_galois_prop_lem_372 W))
  have core_arithmetic_eq_lem_15176 : ∀ k, ∀ p ∈ Ideal.span {W.polynomial}, mvpolyPolyDef_402 (artin_galois_iff_of_mvpoly_poly_lem_72 c) (𝓞 K) k p = 0 := fun k _ hp =>
    (Ideal.span_le (I := RingHom.ker (mvpolyPolyDef_402 (artin_galois_iff_of_mvpoly_poly_lem_72 c) (𝓞 K) k))).2
      (Set.singleton_subset_iff.2 (schemes_curves_eq_zero_lem_16 hA k)) hp
  choose α hα using fun k => M.lift k _ (mvpolyPolyDef_402 (artin_galois_iff_of_mvpoly_poly_lem_72 c) (𝓞 K) k) ((eval₂Hom_X' _ _ _).trans (c.one k)) (core_arithmetic_eq_lem_15176 k)
  obtain ⟨j, hj⟩ := schemes_curves_eq_lem_1656 M hα
  have det_exists_lem_30 : ∀ k s, α k s = 0 → ∃ o ∈ nonZeroDivisors (𝓞 K), M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (C o) * s = 0 := by
    intro k s hs
    obtain ⟨_, p, -, rfl⟩ := M.combinatorics_graph_eq_lem_462 k s
    obtain ⟨o, ho, hm⟩ := ideal_exists_of_mvpoly_poly_lem k W.polynomial p
      (ideal_mem_of_mvpoly_poly_lem_70 hA k p ((schemes_curves_eq_of_mvpoly_poly_lem_146 M hα k p).symm.trans hs))
    refine ⟨o, ho, ?_⟩
    rw [← map_mul]
    refine (Ideal.span_le (I := RingHom.ker (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k))).2 ?_ hm
    rintro q (rfl | rfl)
    · exact M.polynomial_rings_le_lem_78 k _ (Ideal.subset_span rfl)
    · show M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (X k - 1) = 0
      rw [map_sub, M.prop_fld_1554, map_one, sub_self]
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{0}) (Q := RingHom.Smooth)
  let 𝒰 : M.space.left.OpenCover := Scheme.Cover.mkOfCovers (Fin 3) _ M.artin_galois_eq_lem_7100 M.cover
  have smooth : Smooth M.space.hom := IsZariskiLocalAtSource.of_openCover 𝒰 (schemes_curves_prop_of_ideal_lem_278 Dual.mvpoly_poly_eq_lem_1794 hΔ M)
  have hinj : ∀ k, Function.Injective (α k) := by
    intro k
    letI := ((M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k).comp C).toAlgebra
    haveI := schemes_curves_prop_of_ideal_lem_110 Dual.mvpoly_poly_eq_lem_1794 hΔ M k
    refine (injective_iff_map_eq_zero (α k)).2 fun s hs => ?_
    obtain ⟨o, ho, primeSpectrumIdealDef_6⟩ := det_exists_lem_30 k s hs
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors ho
      (show o • s = o • (0 : M.ring k) by rw [smul_zero, Algebra.smul_def]; exact primeSpectrumIdealDef_6)
  have h_step_hyp_26672 : IsReduced M.space.left := by
    haveI : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
    haveI : ∀ k, _root_.IsReduced (M.ring k) := fun k => isReduced_of_injective (α k) (hinj k)
    haveI : ∀ k : Fin 3, IsReduced (𝒰.X k) := fun k =>
      (affine_isReduced_iff _).2 (show _root_.IsReduced (M.ring k) from inferInstance)
    exact (IsReduced.iff_of_openCover (X := M.space.left) 𝒰).2 this
  refine ⟨M, j, smooth, h_step_hyp_26672, schemes_curves_prop_lem_860 M hα hj det_exists_lem_30, ?_⟩
  rintro R _ e P y ⟨k, hk, hu, hy⟩
  have r : SchemesCurvesGaloisNs4.specMap (PolynomialRingsNs410.SchemesCurvesNs836.abelianHeightsDef_758 hk) ≫ ((artin_galois_iff_of_mvpoly_poly_lem_72 c).affine k).fromSpec = P.artinGaloisDef_16 :=
    PolynomialRingsNs410.SchemesCurvesNs836.rep ((artin_galois_iff_of_mvpoly_poly_lem_72 c).affine k) hk
  have hc : (PolynomialRingsNs410.SchemesCurvesNs836.abelianHeightsDef_758 hk).comp (schemesCurvesDef_694 (artin_galois_iff_of_mvpoly_poly_lem_72 c) k) = e :=
    schemes_curves_eq_lem_702 (artin_galois_iff_of_mvpoly_poly_lem_72 c) ((congrArg (· ≫ _) r).trans (Over.w P.hom))
  refine ⟨k, hu.unit, (PolynomialRingsNs410.SchemesCurvesNs836.abelianHeightsDef_758 hk).comp (α k), ?_, fun o => ?_, fun i => ?_⟩
  · calc P.artinGaloisDef_16 ≫ j = (SchemesCurvesGaloisNs4.specMap (PolynomialRingsNs410.SchemesCurvesNs836.abelianHeightsDef_758 hk) ≫ ((artin_galois_iff_of_mvpoly_poly_lem_72 c).affine k).fromSpec) ≫ j := by rw [r]
      _ = SchemesCurvesGaloisNs4.specMap (PolynomialRingsNs410.SchemesCurvesNs836.abelianHeightsDef_758 hk) ≫ (((artin_galois_iff_of_mvpoly_poly_lem_72 c).affine k).fromSpec ≫ j) := Category.assoc     _ _ _
      _ = SchemesCurvesGaloisNs4.specMap (PolynomialRingsNs410.SchemesCurvesNs836.abelianHeightsDef_758 hk) ≫ (SchemesCurvesGaloisNs4.specMap (α k) ≫ M.artin_galois_eq_lem_7100 k) :=
        congrArg (fun g => SchemesCurvesGaloisNs4.specMap (PolynomialRingsNs410.SchemesCurvesNs836.abelianHeightsDef_758 hk) ≫ g) (hj k)
      _ = SchemesCurvesGaloisNs4.specMap ((PolynomialRingsNs410.SchemesCurvesNs836.abelianHeightsDef_758 hk).comp (α k)) ≫ M.artin_galois_eq_lem_7100 k := by
        exact ((congrArg (· ≫ M.artin_galois_eq_lem_7100 k) (schemes_curves_eq_lem_1962 (PolynomialRingsNs410.SchemesCurvesNs836.abelianHeightsDef_758 hk) (α k))).trans (Category.assoc       _ _ _)).symm
  · exact (congrArg (PolynomialRingsNs410.SchemesCurvesNs836.abelianHeightsDef_758 hk) (schemes_curves_exists_lem_36 M hα k o)).trans (RingHom.congr_fun hc _)
  · rw [hy i, IsUnit.unit_spec, PolynomialRingsNs410.SchemesCurvesNs836.mvpoly_poly_eq_lem_994 hk]
    exact congrArg (y k * PolynomialRingsNs410.SchemesCurvesNs836.abelianHeightsDef_758 hk ·) (schemes_curves_eq_lem_528 M hα k i).symm

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.SchemesCurvesCubicNs

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408

theorem schemes_curves_eq_lem_3896 : SchemesCurvesCubicNs := SchemesCurvesCubicNs.abelian_heights_exists_lem_34

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
