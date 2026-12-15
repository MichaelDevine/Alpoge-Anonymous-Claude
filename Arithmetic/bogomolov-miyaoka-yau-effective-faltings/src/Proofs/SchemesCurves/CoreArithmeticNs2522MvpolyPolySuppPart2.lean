import Proofs.SchemesCurves.ArtinGaloisNs2366SchemesCurvesEqPart2
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesNs520Part2
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesNs446Part2

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.ArtinGaloisNs2366
namespace CoreArithmeticNs2522

open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : schemesCurvesDef_174} {A : SchemesCurvesStruct128 K} {ι : Type} {c : WittSubspaceNs1084 A.X ι}
    {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

section
variable {S R : Type} [CommRing S] [CommRing R]

noncomputable def mvpolyPolySuppDef_58 (k : ι) (n : ℕ) (p : MvPolynomial ι S) : MvPolynomial ι S :=
  ∑ d ∈ Finset.range (p.totalDegree + 1), X k ^ (n - d) * homogeneousComponent d p

private theorem tot_deg_prop_of_mvpoly_poly_lem_6 (k : ι) {n : ℕ} {p : MvPolynomial ι S}
    (h : p.totalDegree < n) :
    (mvpolyPolySuppDef_58 k n p).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have := Finset.mem_range.1 hd
  have h₁ := (isHomogeneous_X_pow (R := S) k (n - d)).mul (homogeneousComponent_isHomogeneous d p)
  rwa [Nat.sub_add_cancel (by omega)] at h₁

private theorem schemes_curves_eq_of_mvpoly_poly_lem_24 (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 1) (n : ℕ)
    (p : MvPolynomial ι S) :
    eval₂ e x (mvpolyPolySuppDef_58 k n p) = eval₂ e x p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp only [mvpolyPolySuppDef_58, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, hx, one_pow, one_mul]

private theorem schemes_curves_eq_zero_of_mvpoly_poly_lem_10 (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 0) {n : ℕ}
    {p : MvPolynomial ι S}
    (h : p.totalDegree < n) : eval₂ e x (mvpolyPolySuppDef_58 k n p) = 0 := by
  rw [mvpolyPolySuppDef_58, eval₂_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have := Finset.mem_range.1 hd
  rw [eval₂_mul, eval₂_pow, eval₂_X, hx, zero_pow (by omega), zero_mul]

private theorem schemes_curves_eq_of_mvpoly_poly_lem_112 (e : S →+* R) {n : ℕ} {p : MvPolynomial ι S}
    (h : p.IsHomogeneous n) (a : R)
    (x : ι → R) : eval₂ e (fun i => a * x i) p = a ^ n * eval₂ e x p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    h.degree_eq_sum_deg_support hm]
  ring

variable {Y : Scheme.{0}} (g : Y ⟶ Spec (.of S)) {U : Y.Opens}

private theorem schemes_curves_eq_lem_3542 {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    mvpolyPolyDef_778 P U s = IsSchemeLePred8 h s :=
  schemes_curves_le_lem_40 h s

noncomputable def constants_2 (U : Y.Opens) : S →+* Γ(Y, U) :=
  ((Scheme.ΓSpecIso (.of S)).inv ≫ g.appLE ⊤ U le_top).hom

private theorem scheme_le_lem_4 (hU : IsAffineOpen U) :
    hU.fromSpec ≫ g = schemesCurvesDef_142 (constants_2 g U) := by
  rw [← (isAffineOpen_top _).SpecMap_appLE_fromSpec g hU le_top, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp]
  rfl

private theorem schemes_curves_eq_lem_3526 {P : Spec (.of R) ⟶ Y} (hP : ⊤ ≤ P ⁻¹ᵁ U) {e : S →+* R}
    (he : P ≫ g = schemesCurvesDef_142 e) (a : S) :
    mvpolyPolyDef_778 P U (constants_2 g U a) = e a :=
  (schemes_curves_eq_lem_530 hP g (U := ⊤) le_top _).trans (he ▸ scheme_eq_lem_36 e a)

private theorem schemes_curves_prop_of_ideal_lem_6 {y : Y} (hy : y ∈ U) {a : S} (ha : a ∉ (g y).asIdeal) :
    IsUnit (Y.presheaf.germ U y hy (constants_2 g U a)) := by
  rw [← Scheme.mem_basicOpen]
  refine (Scheme.basicOpen_appLE g U ⊤ le_top ((Scheme.ΓSpecIso (.of S)).inv a)).ge ?_
  rw [basicOpen_eq_of_affine]
  exact ⟨hy, ha⟩

private theorem ideal_prop_lem_56 (σ : S →+* R) (I : Ideal S) (h : (I.map σ).IsRadical) :
    IsReduced (pullback (schemesCurvesDef_142 σ) (schemesCurvesDef_142 (Ideal.Quotient.mk I))) := by
  let := σ.toAlgebra
  have : _root_.IsReduced (R ⧸ I.map (algebraMap S R)) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 h
  have : _root_.IsReduced (R ⊗[S] (S ⧸ I)) :=
    isReduced_of_injective _ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I).symm.injective
  exact isReduced_of_isOpenImmersion (pullbackSpecIso S R (S ⧸ I)).hom

private theorem ideal_prop_lem_70 (I : Ideal S)
    (h : ∀ y : Y, ∃ U, y ∈ U ∧ IsAffineOpen U ∧ (I.map (constants_2 g U)).IsRadical) :
    IsReduced (pullback g (schemesCurvesDef_142 (Ideal.Quotient.mk I))) := by
  choose U hy hU h using h
  let 𝒰 : Y.OpenCover :=
    Scheme.Cover.mkOfCovers Y (fun y => Spec Γ(Y, U y)) (fun y => (hU y).fromSpec) fun y =>
    ⟨y, show y ∈ Set.range (hU y).fromSpec from (hU y).range_fromSpec ▸ hy y⟩
  refine (IsReduced.iff_of_openCover _ (Scheme.Pullback.openCoverOfLeft 𝒰 g _)).2 fun y => ?_
  change IsReduced (pullback ((hU y).fromSpec ≫ g) _)
  rw [scheme_le_lem_4]
  exact ideal_prop_lem_56 _ I (h y)

end

theorem SchemesCurvesNs520.matrix_linear_eq_of_matrix_lem (h : SchemesCurvesNs520 c G j) {F : Type} [Field F] {i : K →+* F}
    (P : SchemesCurvesGaloisNs2 A i) :
    (P.schemesCurvesDef ≫ j) ≫ G.hom = schemesCurvesDef_142 (i.comp O.subtype) := by
  rw [Category.assoc, h.generic.w, ← Category.assoc,
    show P.schemesCurvesDef ≫ A.X.hom = schemesCurvesDef_142 i from Over.w P.schemesCurvesDef_356,
    ← Spec.map_comp]
  rfl

theorem SchemesCurvesNs520.polynomial_rings_eq_of_mvpoly_poly_lem_272 (h : SchemesCurvesNs520 c G j) {U : G.left.Opens} {k : ι}
    {φ : MvPolynomial ι O →+* Γ(G.left, U)} (hφ : ∀ (F : Type) [Field F] (i : K →+* F)
      (P : SchemesCurvesGaloisNs2 A i) x,
      c.SchemesCurvesNs414 P.schemesCurvesDef x → x k = 1 → ∀ p,
        mvpolyPolyDef_778 (P.schemesCurvesDef ≫ j) U (φ p) = eval₂ (i.comp O.subtype) x p)
    {p q : MvPolynomial ι O} {π : O} {m n : ℕ} (hm : m ≠ 0) (hp : p.totalDegree < n)
      (hq : q.totalDegree < n * m)
    (e : φ p ^ m = constants_2 G.hom U π * φ q) (P : SchemesCurvesStruct194 A) (y : ι →
      ArtinGaloisStruct462) (hy : c.SchemesCurvesNs414 P.schemesCurvesDef y) :
    aeval y (map O.subtype (mvpolyPolySuppDef_58 k n p ^ m - C π * mvpolyPolySuppDef_58 k (n * m) q)) = 0 := by
  rw [aeval_def, eval₂_map]
  by_cases hk : y k = 0
  · rw [eval₂_sub, eval₂_pow, eval₂_mul, schemes_curves_eq_zero_of_mvpoly_poly_lem_10 _ hk hp,
      schemes_curves_eq_zero_of_mvpoly_poly_lem_10 _ hk hq,
      zero_pow hm, mul_zero, sub_zero]
  obtain ⟨l, hl, hu, hy⟩ := hy
  have hx : c.SchemesCurvesNs414 P.schemesCurvesDef fun i => (y k)⁻¹ * y i :=
    ⟨l, hl, (inv_ne_zero hk).isUnit.mul hu, fun i => by rw [mul_assoc, ← hy]⟩
  have h₁ := hφ _ _ P _ hx (inv_mul_cancel₀ hk)
  have hP : ⊤ ≤ (P.schemesCurvesDef ≫ j) ⁻¹ᵁ U := by
    by_contra hP
    have := h₁ 1
    rw [mvpolyPolyDef_778, dite_eq_right hP, eval₂_one] at this
    exact zero_ne_one this
  have h₂ := congrArg (IsSchemeLePred8 hP) e
  rw [map_pow, map_mul, ← schemes_curves_eq_lem_3542, ← schemes_curves_eq_lem_3542, ← schemes_curves_eq_lem_3542, h₁, h₁,
    schemes_curves_eq_lem_3526 _ hP (h.matrix_linear_eq_of_matrix_lem P)] at h₂
  have h₃ := schemes_curves_eq_of_mvpoly_poly_lem_112 ((algebraMap K ArtinGaloisStruct462).comp O.subtype)
    (((tot_deg_prop_of_mvpoly_poly_lem_6 k hp).pow m).sub ((tot_deg_prop_of_mvpoly_poly_lem_6 k hq).C_mul π))
      (y k)⁻¹ y
  rw [eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, schemes_curves_eq_of_mvpoly_poly_lem_24 _ (by
    exact inv_mul_cancel₀ hk),
    schemes_curves_eq_of_mvpoly_poly_lem_24 _ (by exact inv_mul_cancel₀ hk), h₂, sub_self] at h₃
  exact (mul_eq_zero.1 h₃.symm).resolve_left (pow_ne_zero _ (inv_ne_zero hk))

theorem SchemesCurvesNs520.schemes_curves_prop_of_irred_lem [IsDiscreteValuationRing O] (h : SchemesCurvesNs520 c G j)
    {π : O.toSubring}
    (hπ : Irreducible π) (law : PolynomialRingsStruct58 c O.toSubring π) :
    IsReduced (pullback G.hom (schemesCurvesDef_142 (IsLocalRing.residue O))) := by
  refine ideal_prop_lem_70 G.hom (IsLocalRing.maximalIdeal O) fun y₀ => ?_
  obtain ⟨U, k, φ, hy₀, hU, hφ, hk, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := h.artin_galois_iff_of_mvpoly_poly_lem_72 y₀
  refine ⟨U, hy₀, hU, ?_⟩
  have hπ' : Irreducible (M := O) π := hπ
  rw [hπ'.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  rintro s ⟨m, hm⟩
  obtain rfl | hm₀ := eq_or_ne m 0
  · rw [pow_zero, ← Ideal.eq_top_iff_one] at hm
    exact hm ▸ Submodule.mem_top
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 hm
  obtain ⟨p, rfl⟩ := hφ s
  obtain ⟨q, rfl⟩ := hφ t
  refine hU.mem_ideal_iff.2 fun y hy => ?_
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  by_cases hj : y ∈ Set.range j
  · obtain ⟨x, rfl⟩ := hj
    refine (schemes_curves_prop_of_ideal_lem_6 G.hom hy ?_).dvd
    rw [← Scheme.Hom.comp_apply, h.generic.w, Scheme.Hom.comp_apply]
    exact fun hx => (A.X.hom x).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
      (IsUnit.mk0 (π : K) fun h₀ => hπ.ne_zero (Subtype.ext h₀)))
  have := h.flat
  have := h.proper
  obtain ⟨F, _, _, _, _, R, _, e, η, hR, -, hη⟩ := SchemesCurvesStruct156 h.generic hj
  let P : SchemesCurvesGaloisNs2 A (algebraMap K F) := Additive.ofMul η
  let ψ : Γ(G.left, U) →+* R := (G.left.presheaf.germ U y hy ≫ e.hom).hom
  have hP : P.schemesCurvesDef ≫ j = schemesCurvesDef_142 (R.subtype.comp ψ) ≫ hU.fromSpec := by
    refine hη.symm.trans ?_
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hy, IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc]
    rfl
  obtain ⟨h₁, h₂⟩ :
    ⊤ ≤ (P.schemesCurvesDef ≫ j) ⁻¹ᵁ U ∧ ∀ s, mvpolyPolyDef_778 (P.schemesCurvesDef ≫ j) U s = R.subtype.comp ψ s :=
    hP ▸ schemes_curves_le_lem_418 hU (R.subtype.comp ψ)
  have h₃ : ⊤ ≤ P.schemesCurvesDef ⁻¹ᵁ c.domain k := hk ▸ h₁
  obtain ⟨x, h₄, hx⟩ : ∃ x, x k = 1 ∧ c.SchemesCurvesNs414 P.schemesCurvesDef x := by
    have h₄ : mvpolyPolyDef_778 P.schemesCurvesDef (c.domain k) (c.ratio k k) = 1 := by
      rw [c.ratio_self, schemes_curves_eq_lem_3542 h₃, map_one]
    exact ⟨fun i => mvpolyPolyDef_778 P.schemesCurvesDef (c.domain k) (c.ratio k i), h₄, k, h₃, by
      simp only [h₄, isUnit_one],
      fun i => by simp only [h₄, one_mul]⟩
  have h₅ := matrix_linear_eq_of_mvpoly_poly_lem_12 F _ P _ hx h₄
  have hg : CoreArithmeticNs18 R x 1 := by
    refine ⟨one_ne_zero, fun i => ?_, k, h₄ ▸ one_ne_zero, by simp only [h₄, div_one, one_mem]⟩
    have h₆ := h₅ (X i)
    rw [eval₂_X, h₂] at h₆
    rw [div_one, ← h₆]
    exact (ψ _).2
  have hp : p.totalDegree < p.totalDegree + q.totalDegree + 1 := by omega
  have hq : q.totalDegree < (p.totalDegree + q.totalDegree + 1) * m :=
    lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm₀))
  have hr := (law F R hR).reduced _ _ _ m (tot_deg_prop_of_mvpoly_poly_lem_6 k hp)
    (tot_deg_prop_of_mvpoly_poly_lem_6 k hq)
    (h.polynomial_rings_eq_of_mvpoly_poly_lem_272 matrix_linear_eq_of_mvpoly_poly_lem_12 hm₀ hp hq ht) P _ hx hg
  have h₇ := (h₂ _).symm.trans (schemes_curves_eq_lem_3526 G.hom h₁ (h.matrix_linear_eq_of_matrix_lem P) π)
  have h₈ := (schemes_curves_eq_of_mvpoly_poly_lem_24 _ h₄ (p.totalDegree + q.totalDegree + 1) p).trans
    ((h₅ p).symm.trans (h₂ _))
  have h₉ : algebraMap K F π ≠ 0 := (map_ne_zero _).2 fun h₀ => hπ.ne_zero (Subtype.ext h₀)
  have hd : ψ (constants_2 G.hom U π) ∣ ψ (φ p) :=
    ⟨⟨_, hr⟩, Subtype.ext (h₈.symm.trans ((mul_div_cancel₀ _ h₉).symm.trans
      (congrArg₂ (· * ·) h₇.symm rfl)))⟩
  exact (map_dvd_iff e.commRingCatIsoToRingEquiv).1 hd

end CoreArithmeticNs2522

end

section

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.ArtinGaloisNs2366
namespace CoreArithmeticNs2522

open CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

private theorem schemes_curves_eq_of_scheme_lem_332 {Y Z : Scheme.{0}} {ι : Type} {U : ι → Scheme.{0}} (f : ∀ k,
    U k ⟶ Y)
    [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y, f k y = x) (g : ∀ k, U k ⟶ Z)
    (H : ∀ k l (R : CommRingCat.{0}) (a : Spec R ⟶ U k) (b : Spec R ⟶ U l), a ≫ f k = b ≫ f l →
      a ≫ g k = b ≫ g l) :
    ∃ j : Y ⟶ Z, ∀ k, f k ≫ j = g k := by
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι U f hf
  refine ⟨𝒰.glueMorphisms g fun (k l : ι) => ?_, fun k => 𝒰.ι_glueMorphisms _ _ k⟩
  refine Scheme.Cover.hom_ext (pullback (f k) (f l)).affineOpenCover.openCover _ _ fun t => ?_
  exact (Category.assoc _ _ _).symm.trans ((H k l _ _ _ ((Category.assoc _ _ _).trans
    ((congrArg _ pullback.condition).trans (Category.assoc _ _ _).symm))).trans
      (Category.assoc _ _ _))

private theorem schemes_curves_prop_of_scheme_lem_872 {W Y Z S : Scheme.{0}} {ι : Type} {U V : ι →
    Scheme.{0}} {j : W ⟶ Y} {p : W ⟶ Z}
    {q : Y ⟶ S} {s : Z ⟶ S} (f : ∀ k, U k ⟶ Y) [∀ k, IsOpenImmersion (f k)] (hf : ∀ x, ∃ k y,
      f k y = x)
    {a : ∀ k, V k ⟶ U k} {e : ∀ k, V k ⟶ W} (sq : ∀ k, IsPullback (a k) (e k) (f k) j)
    (H : ∀ k, IsPullback (a k) (e k ≫ p) (f k ≫ q) s) : IsPullback j p q s := by
  refine Scheme.isPullback_of_openCover _ _ _ _ (Scheme.Cover.mkOfCovers ι U f hf) fun (k : ι) => ?_
  exact (H k).of_iso (sq k).flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (sq k).flip.isoPullback_hom_snd.symm)
    ((Category.comp_id _).trans ((sq k).flip.isoPullback_hom_fst_assoc _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans
      (Category.id_comp _).symm)

section WittSubspaceNs1084
variable {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι R : Type} [CommRing R] (c : WittSubspaceNs1084 Y ι)
  (O : ValuationSubring K)

noncomputable def WittSubspaceNs1084.const (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem WittSubspaceNs1084.mvpoly_poly_eq_lem_948 (k : ι) :
    schemesCurvesDef_142 (c.const k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

noncomputable def WittSubspaceNs1084.value_2 (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((c.const k).comp O.subtype) (c.ratio k)

private theorem schemes_curves_eq_lem_1962 {S T : Type} [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    schemesCurvesDef_142 (a.comp b) = schemesCurvesDef_142 a ≫ schemesCurvesDef_142 b := by
  rw [schemesCurvesDef_142, CommRingCat.ofHom_comp, Spec.map_comp]

private theorem schemes_curves_eq_lem_1698 {S : Type} [CommRing S] {a b : R →+* S}
    (h : schemesCurvesDef_142 a = schemesCurvesDef_142 b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem WittSubspaceNs1084.mvpoly_poly_coeff_eq_lem {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (schemesCurvesDef_142 a ≫ (c.affine k).fromSpec) ≫ Y.hom = schemesCurvesDef_142 e) :
      a.comp (c.const k) = e :=
  schemes_curves_eq_lem_1698 (by rw [schemes_curves_eq_lem_1962, c.mvpoly_poly_eq_lem_948, ← h, Category.assoc])

private theorem WittSubspaceNs1084.IsCoreArithmeticEqPred2 {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left,
    c.domain l) →+* R}
    (H : schemesCurvesDef_142 a ≫ (c.affine k).fromSpec = schemesCurvesDef_142 b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (c.const k) = b.comp (c.const l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, matrix_linear_eq_lem_13958⟩ := schemes_curves_le_lem_418 (c.affine k) a
  obtain ⟨hl, artin_galois_le_lem_2990⟩ := schemes_curves_le_lem_418 (c.affine l) b
  refine ⟨?_, c.mvpoly_poly_coeff_eq_lem ?_, fun i => ?_⟩
  · rw [← matrix_linear_eq_lem_13958, ← schemes_curves_iff_lem_112 hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, schemes_curves_eq_lem_1962, c.mvpoly_poly_eq_lem_948, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← matrix_linear_eq_lem_13958, ← matrix_linear_eq_lem_13958, ← artin_galois_le_lem_2990]
    exact this.trans (congrArg (fun P => _ * mvpolyPolyDef_778 P _ _) H)

private theorem WittSubspaceNs1084.sum_eq_lem_1944 {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (c.value_2 O k p) = eval₂ ((a.comp (c.const k)).comp O.subtype) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem WittSubspaceNs1084.schemes_curves_exists_of_mvpoly_poly_lem_16 {k : ι} {p : MvPolynomial ι O} {n : ℕ}
    (hp : p.IsHomogeneous n)
    (h : c.value_2 O k p = 0) (l : ι) : ∃ N, c.ratio l k ^ N * c.value_2 O l p = 0 := by
  let b := algebraMap Γ(Y.left, c.domain l) (Localization.Away (c.ratio l k))
  obtain ⟨hl, artin_galois_le_lem_2990⟩ := schemes_curves_le_lem_418 (c.affine l) b
  have hk : ⊤ ≤ (schemesCurvesDef_142 b ≫ (c.affine l).fromSpec) ⁻¹ᵁ c.domain k := by
    have := (schemes_curves_iff_lem_112 hl (c.ratio l k)).2
      ((artin_galois_le_lem_2990 _).symm ▸ IsLocalization.Away.algebraMap_isUnit _)
    rw [← c.inf_eq, Scheme.Hom.preimage_inf] at this
    exact this.trans inf_le_right
  obtain ⟨-, h1, h2⟩ := c.IsCoreArithmeticEqPred2 (schemes_curves_eq_lem_1934 (c.affine k) hk).symm
  have : b (c.value_2 O l p) = 0 := by
    rw [c.sum_eq_lem_1944, h1, show (fun i => b (c.ratio l i)) = b (c.ratio l k) • fun i =>
      _ from funext h2,
      schemes_curves_eq_of_mvpoly_poly_lem_150 hp, ← c.sum_eq_lem_1944, h, map_zero, mul_zero]
  obtain ⟨⟨_, N, rfl⟩, hN⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (c.ratio l k)) _ _).1 this
  exact ⟨N, hN⟩

noncomputable def WittSubspaceNs1084.mvpolyPolyIdealDef_2 : Ideal (MvPolynomial ι O) :=
  Ideal.span {p | (∃ n, p.IsHomogeneous n) ∧ ∀ k, c.value_2 O k p = 0}

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem WittSubspaceNs1084.ideal_eq_zero_lem :
    ∀ p ∈ c.mvpolyPolyIdealDef_2 O, ∀ n, homogeneousComponent n p ∈ c.mvpolyPolyIdealDef_2 O :=
  fun _ => homogeneousComponent_mem_of_mem (Ideal.homogeneous_span _ _ fun _ hx => hx.1)

private theorem WittSubspaceNs1084.ideal_eq_zero_lem_24 (k : ι) : ∀ p ∈ c.mvpolyPolyIdealDef_2 O, c.value_2 O k p = 0 := fun _ hp =>
  (Ideal.span_le (I := RingHom.ker (c.value_2 O k))).2 (fun _ hx => hx.2 k) hp

private theorem WittSubspaceNs1084.mvpoly_poly_exists_lem_44 (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ≠ 0 ∧ s * c.const k o = c.value_2 O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := schemes_curves_le_lem_418 (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (c.const k) (c.ratio k) := by
    have := hp _ (c.const k) (Over.homMk (schemesCurvesDef_142 (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [schemesCurvesDef_142, ← c.mvpoly_poly_eq_lem_948])) hk
    exact (e s).symm.trans (this.trans (congrArg (p.eval₂ _) (funext fun i => e _)))
  subst hs
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨x, o⟩, h⟩ := IsLocalization.surj (nonZeroDivisors O) a
    refine ⟨o, C x, nonZeroDivisors.coe_ne_zero o, ?_⟩
    rw [eval₂_C, ← map_mul, WittSubspaceNs1084.value_2, eval₂Hom_C]
    exact congrArg _ h
  | add p q hp hq =>
    obtain ⟨o, p', ho, hp⟩ := hp
    obtain ⟨o', q', ho', hq⟩ := hq
    refine ⟨o * o', p' * C o' + q' * C o, mul_ne_zero ho ho', ?_⟩
    rw [map_add, map_mul, map_mul, ← hp, ← hq, eval₂_add]
    simp only [WittSubspaceNs1084.value_2, eval₂Hom_C, RingHom.comp_apply, MulMemClass.coe_mul, map_mul,
      ValuationSubring.coe_subtype]
    ring
  | mul_X p i hp =>
    obtain ⟨o, p', ho, hp⟩ := hp
    refine ⟨o, p' * X i, ho, ?_⟩
    rw [map_mul, ← hp, eval₂_mul, eval₂_X, WittSubspaceNs1084.value_2, eval₂Hom_X']
    ring

variable {c O} (M : SchemesCurvesNs446 (c.mvpolyPolyIdealDef_2 O)) {α : ∀ k, M.ring k →+* Γ(Y.left, c.domain k)}
  (hα : ∀ k, (α k).comp (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k) = c.value_2 O k)
include hα

private theorem schemes_curves_eq_of_mvpoly_poly_lem_146 (k : ι) (p : MvPolynomial ι O) : α k (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k p) = c.value_2 O k p :=
  RingHom.congr_fun (hα k) p

private theorem schemes_curves_eq_lem_528 (k i : ι) : α k (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (X i)) = c.ratio k i :=
  (schemes_curves_eq_of_mvpoly_poly_lem_146 M hα k _).trans (eval₂Hom_X' _ _ _)

private theorem schemes_curves_exists_lem_36 (k : ι) (o : O) : α k (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (C o)) = c.const k o :=
  (schemes_curves_eq_of_mvpoly_poly_lem_146 M hα k _).trans (eval₂Hom_C _ _ _)

private theorem inj_eq_lem_370 [Fintype ι] (k : ι) : Function.Injective (α k) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
  obtain ⟨n, p, hp, rfl⟩ := M.combinatorics_graph_eq_lem_462 k s
  choose N hN using c.schemes_curves_exists_of_mvpoly_poly_lem_16 O hp ((schemes_curves_eq_of_mvpoly_poly_lem_146 M hα k p).symm.trans hs)
  have := M.polynomial_rings_le_lem_78 k (X k ^ (∑ l, N l) * p) (Ideal.subset_span ⟨⟨_,
    ((isHomogeneous_X O k).pow _).mul hp⟩, fun l => by
    obtain ⟨d, hd⟩ :=
      Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun _ _ =>
      Nat.zero_le (N _)) (Finset.mem_univ l))
    rw [map_mul, map_pow, hd, pow_add, show c.value_2 O l (X k) = c.ratio l k from eval₂Hom_X' _ _ _,
      mul_assoc, hN,
      mul_zero]⟩)
  rwa [map_mul, map_pow, M.prop_fld_1554, one_pow, one_mul] at this

private theorem schemes_curves_eq_lem_3156 [Fintype ι] (k : ι) : Flat (M.artin_galois_eq_lem_7100 k ≫ M.space.hom) := by
  rw [M.prop_fld_1150, Flat.SpecMap_iff]
  let := ((M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k).comp C).toAlgebra
  refine Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (eq_bot_iff.2 fun s ⟨o, ho⟩ => ?_)
  have h1 : c.const k (o : O) * α k s = 0 := by
    rw [← schemes_curves_exists_lem_36 M hα, ← map_mul]
    exact (congrArg (α k) ho).trans (map_zero _)
  have u : IsUnit (c.const k (o : O)) :=
    (IsUnit.mk0 _ (Subtype.coe_injective.ne (nonZeroDivisors.coe_ne_zero o))).map _
  exact inj_eq_lem_370 M hα k ((u.mul_right_eq_zero.1 h1).trans (map_zero _).symm)

private theorem schemes_curves_prop_lem_996 [Fintype ι] (k : ι) :
    IsPullback (schemesCurvesDef_142 (α k)) ((c.affine k).fromSpec ≫ Y.hom)
    (M.artin_galois_eq_lem_7100 k ≫ M.space.hom) (schemesCurvesDef_142 O.subtype) := by
  rw [M.prop_fld_1150, ← c.mvpoly_poly_eq_lem_948]
  let := (α k).toAlgebra
  have : IsLocalization ((nonZeroDivisors O).map ((M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k).comp C)) Γ(Y.left, c.domain k) :=
    { map_units := by
        rintro ⟨_, o, ho, rfl⟩
        exact (schemes_curves_exists_lem_36 M hα k o).symm ▸
          (IsUnit.mk0 _ (Subtype.coe_injective.ne (nonZeroDivisors.ne_zero ho))).map (c.const k)
      surj := fun s => by
        obtain ⟨o, q, ho, h⟩ := c.mvpoly_poly_exists_lem_44 O k s
        exact ⟨(M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k q, ⟨_, o, mem_nonZeroDivisors_of_ne_zero ho, rfl⟩),
          (congrArg _ (schemes_curves_exists_lem_36 M hα k o)).trans (h.trans (schemes_curves_eq_of_mvpoly_poly_lem_146 M hα k q).symm)⟩
      exists_of_eq := fun h => ⟨1, congrArg _ (inj_eq_lem_370 M hα k h)⟩ }
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization
    ((M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k).comp C)
    (c.const k) (RingHom.ext fun o => (schemes_curves_exists_lem_36 M hα k o).symm) (nonZeroDivisors O))

omit hα in
private theorem WittSubspaceNs1084.schemes_curves_exists_lem_68 (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

private theorem schemes_curves_eq_lem_1656 : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = schemesCurvesDef_142 (α k) ≫ M.artin_galois_eq_lem_7100 k := by
  refine schemes_curves_eq_of_scheme_lem_332 _ c.schemes_curves_exists_lem_68 _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := c.IsCoreArithmeticEqPred2 (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [schemes_curves_exists_lem_36 M hα] using RingHom.congr_fun h1 o)
    fun i => by simpa [schemes_curves_eq_lem_528 M hα] using h2 i
  rwa [schemes_curves_eq_lem_1962, schemes_curves_eq_lem_1962, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k,
    (c.affine k).fromSpec ≫ j = schemesCurvesDef_142 (α k) ≫ M.artin_galois_eq_lem_7100 k)
include hj

private theorem schemes_curves_eq_lem_3112 (k : ι) : j ⁻¹ᵁ (M.artin_galois_eq_lem_7100 k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := c.schemes_curves_exists_lem_68 x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.artin_galois_eq_lem_7100 k).opensRange) = PrimeSpectrum.basicOpen
    (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← schemes_curves_eq_lem_528 M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem schemes_curves_prop_lem_860 [Fintype ι] :
    IsPullback j Y.hom M.space.hom (schemesCurvesDef_142 O.subtype) :=
  schemes_curves_prop_of_scheme_lem_872 M.artin_galois_eq_lem_7100 M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((schemes_curves_eq_lem_3112 M hα hj k).trans (c.affine k).opensRange_fromSpec.symm))
      (schemes_curves_prop_lem_996 M hα)

end WittSubspaceNs1084

variable {K : schemesCurvesDef_174} {A : SchemesCurvesStruct128 K} {ι : Type} {c : WittSubspaceNs1084 A.X ι}
    {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

theorem schemes_curves_exists_lem_232 [Fintype ι] (c : WittSubspaceNs1084 A.X ι) (O : ValuationSubring K) :
    ∃ (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left), SchemesCurvesNs520 c G j := by
  obtain ⟨M⟩ := SchemesCurvesNs446.schemes_curves_nonempty_of_mvpoly_poly_lem _ (c.ideal_eq_zero_lem O)
  choose α hα using fun k => M.lift k _ (c.value_2 O k) ((eval₂Hom_X' _ _ _).trans (c.ratio_self k))
    (c.ideal_eq_zero_lem_24 O k)
  obtain ⟨j, hj⟩ := schemes_curves_eq_lem_1656 M hα
  have h_step_hyp_30724 : ∀ {F : Type} [Field F] {i : K →+* F} (P : SchemesCurvesGaloisNs2 A i) {k},
    ⊤ ≤ P.schemesCurvesDef ⁻¹ᵁ c.domain k →
      ∃ a : Γ(A.X.left, c.domain k) →+* F, (∀ s, mvpolyPolyDef_778 P.schemesCurvesDef _ s = a s) ∧
        schemesCurvesDef_142 (a.comp (α k)) ≫ M.artin_galois_eq_lem_7100 k = P.schemesCurvesDef ≫ j ∧
        ∀ p, a (α k (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k p)) = eval₂ (i.comp O.subtype) (fun l => a (c.ratio k l)) p := by
    intro F _ i P k hk
    have r := schemes_curves_eq_lem_1934 (c.affine k) hk
    refine ⟨IsSchemeLePred8 hk, schemes_curves_le_lem_40 hk, ?_, fun p => ?_⟩
    · rw [schemes_curves_eq_lem_1962, Category.assoc, ← hj, ← Category.assoc]
      exact congrArg (· ≫ j) r
    · rw [schemes_curves_eq_of_mvpoly_poly_lem_146 M hα, c.sum_eq_lem_1944,
        c.mvpoly_poly_coeff_eq_lem ((congrArg (· ≫ _) r).trans (Over.w P.schemesCurvesDef_356))]
  have artin_galois_eq_lem_7100 : ∀ {F : Type} [Field F] {P : Spec (.of F) ⟶ A.X.left} {x}, c.SchemesCurvesNs414 P x → ∀ k,
    x k ≠ 0 →
      ⊤ ≤ P ⁻¹ᵁ c.domain k ∧ ∀ l, x l = x k * mvpolyPolyDef_778 P _ (c.ratio k l) := fun h k hk =>
    have := SchemesCurvesNs208.SchemesCurvesNs540.artin_galois_eq_lem_7100 ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self,
      c.inf_eq, c.ratio_mul, c.generate⟩ h k
    ⟨this.1.2 hk.isUnit, this.2 hk.isUnit⟩
  refine ⟨M.space, j, M.proper, ?_, schemes_curves_prop_lem_860 M hα hj, fun F _ i R _ P hR => ⟨?_, ?_⟩,
    fun y => ?_⟩
  · have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{0}) (Q := RingHom.Flat)
    exact IsZariskiLocalAtSource.of_openCover (Scheme.Cover.mkOfCovers ι _ M.artin_galois_eq_lem_7100 M.cover)
      (schemes_curves_eq_lem_3156 M hα)
  · rintro ⟨Q, hQ⟩
    obtain ⟨k, z, hz⟩ := M.cover (Q (IsLocalRing.closedPoint R))
    have hU : ⊤ ≤ Q ⁻¹ᵁ (M.artin_galois_eq_lem_7100 k ''ᵁ ⊤) :=
      (Scheme.preimage_eq_top_of_closedPoint_mem Q (U := M.artin_galois_eq_lem_7100 k ''ᵁ ⊤) ⟨z, trivial, hz⟩).ge
    obtain ⟨φ, rfl⟩ := schemes_curves_eq_lem_3610 _ hU
    have hk : ⊤ ≤ P.schemesCurvesDef ⁻¹ᵁ c.domain k := by
      rw [← schemes_curves_eq_lem_3112 M hα hj, ← Scheme.Hom.comp_preimage, ← hQ,
        ← Scheme.Hom.image_top_eq_opensRange]
      exact fun x _ => hU (Set.mem_univ (schemesCurvesDef_142 R.subtype x))
    obtain ⟨a, ha, h1, -⟩ := h_step_hyp_30724 P hk
    rw [← hQ, ← Category.assoc, cancel_mono, ← schemes_curves_eq_lem_1962] at h1
    have one : a (c.ratio k k) = 1 := by rw [c.ratio_self, map_one]
    refine ⟨fun l => a (c.ratio k l), ⟨k, hk, by simp [one], fun l => by simp [one, ha]⟩,
      one_ne_zero,
      fun l => ?_, k, by simp [one], by simp [one]⟩
    simp only [div_one, ← schemes_curves_eq_lem_528 M hα]
    exact (RingHom.congr_fun (schemes_curves_eq_lem_1698 h1) _).symm ▸ (φ (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k (X l))).2
  · rintro ⟨x, hx, -, h1, k, hk, h2⟩
    obtain ⟨hk', hx'⟩ := artin_galois_eq_lem_7100 hx k hk
    obtain ⟨a, ha, h3, h4⟩ := h_step_hyp_30724 P hk'
    have mem : ∀ s, a.comp (α k) s ∈ R := fun s => by
      obtain ⟨n, p, -, rfl⟩ := M.combinatorics_graph_eq_lem_462 k s
      rw [RingHom.comp_apply, h4]
      refine eval₂_mem (p := p) (f := i.comp O.subtype) (fun m _ => hR _ (p.coeff m).2) fun l => ?_
      rw [← ha, show mvpolyPolyDef_778 P.schemesCurvesDef _ (c.ratio k l) = x l / 1 * (1 / x k) by
        rw [hx' l]; field_simp]
      exact R.mul_mem (h1 l) h2
    exact ⟨schemesCurvesDef_142 ((a.comp (α k)).codRestrict R mem) ≫ M.artin_galois_eq_lem_7100 k, by
      rw [← Category.assoc, ← schemes_curves_eq_lem_1962]; exact h3⟩
  · obtain ⟨k, z, rfl⟩ := M.cover y
    refine ⟨M.artin_galois_eq_lem_7100 k ''ᵁ ⊤, k, (surjSchemeDef _).comp (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k), ⟨z, trivial, rfl⟩,
      (isAffineOpen_top _).image_of_isOpenImmersion _, (surj_le_lem_2 _).comp fun s =>
        ?_, ?_,
      fun F _ i P x hx hk p => ?_⟩
    · obtain ⟨n, p, -, e⟩ := M.combinatorics_graph_eq_lem_462 k s
      exact ⟨p, e⟩
    · rw [Scheme.Hom.image_top_eq_opensRange, schemes_curves_eq_lem_3112 M hα hj]
    · obtain ⟨hk', hx'⟩ := artin_galois_eq_lem_7100 hx k (hk ▸ one_ne_zero)
      obtain ⟨a, ha, h3, h4⟩ := h_step_hyp_30724 P hk'
      rw [← h3]
      refine ((schemes_curves_le_lem_244 _ _).2 _).trans ((h4 p).trans ?_)
      exact congrArg (eval₂ _ · p) (funext fun l => by rw [hx' l, hk, one_mul, ha])

end CoreArithmeticNs2522

end

namespace CoreArithmeticNs2522

open NumberField CategoryTheory

theorem core_arithmetic_eq_lem_21026 : IsIrredEqPred2 := by
  intro K _ A w ι _ c π hπ law
  have : Finite (IsLocalRing.ResidueField (localRing w)) := by
    rw [localRing, ← w.valuationSubringAtPrime_eq_valuationSubring]
    exact .of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal
      (w.valuationSubringAtPrime K)).toEquiv
  obtain ⟨G, j, h⟩ := schemes_curves_exists_lem_232 c (localRing w)
  obtain ⟨d, hd⟩ := h.schemes_curves_exists_lem_238 law
  obtain ⟨_, k⟩ := h.schemes_curves_nonempty_lem_8 hd
  exact ⟨Grp.mk G, h.proper, h.matrix_linear_prop_lem_10 (h.schemes_curves_prop_of_irred_lem hπ law), k⟩

end CoreArithmeticNs2522
