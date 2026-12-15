import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesEqPart3
import Proofs.CoreArithmetic.CoreArithmeticUnitPart3

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {ι : Type} {c : WittSubspaceNs1084 A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

section
variable {S R : Type} [CommRing S] [CommRing R]

noncomputable def mvpolyPolySuppDef_58 (k : ι) (n : ℕ) (p : MvPolynomial ι S) : MvPolynomial ι S :=
  ∑ d ∈ Finset.range (p.totalDegree + 1), X k ^ (n - d) * homogeneousComponent d p

theorem tot_deg_prop_of_mvpoly_poly_lem_6 (k : ι) {n : ℕ} {p : MvPolynomial ι S} (h : p.totalDegree < n) :
    (mvpolyPolySuppDef_58 k n p).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  have := Finset.mem_range.1 hd
  have h₁ := (isHomogeneous_X_pow (R := S) k (n - d)).mul (homogeneousComponent_isHomogeneous d p)
  rwa [Nat.sub_add_cancel (by omega)] at h₁

theorem schemes_curves_eq_of_mvpoly_poly_lem_24 (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 1) (n : ℕ) (p : MvPolynomial ι S) :
    eval₂ e x (mvpolyPolySuppDef_58 k n p) = eval₂ e x p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp only [mvpolyPolySuppDef_58, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, hx, one_pow, one_mul]

theorem schemes_curves_eq_zero_of_mvpoly_poly_lem_10 (e : S →+* R) {x : ι → R} {k : ι} (hx : x k = 0) {n : ℕ} {p : MvPolynomial ι S}
    (h : p.totalDegree < n) : eval₂ e x (mvpolyPolySuppDef_58 k n p) = 0 := by
  rw [mvpolyPolySuppDef_58, eval₂_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have := Finset.mem_range.1 hd
  rw [eval₂_mul, eval₂_pow, eval₂_X, hx, zero_pow (by omega), zero_mul]

theorem schemes_curves_eq_of_mvpoly_poly_lem_112 (e : S →+* R) {n : ℕ} {p : MvPolynomial ι S} (h : p.IsHomogeneous n) (a : R)
    (x : ι → R) : eval₂ e (fun i => a * x i) p = a ^ n * eval₂ e x p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h.degree_eq_sum_deg_support hm]
  ring

variable {Y : Scheme.{0}} (g : Y ⟶ Spec (.of S)) {U : Y.Opens}

theorem schemes_curves_eq_lem_158 {P : Spec (.of R) ⟶ Y} (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : ev P U s = PolynomialRingsNs410.SchemesCurvesNs836.abelianHeightsDef_758 h s :=
  PolynomialRingsNs410.SchemesCurvesNs836.mvpoly_poly_eq_lem_994 h s

noncomputable def constants_2 (U : Y.Opens) : S →+* Γ(Y, U) :=
  ((Scheme.ΓSpecIso (.of S)).inv ≫ g.appLE ⊤ U le_top).hom

theorem scheme_le_lem_4 (hU : IsAffineOpen U) : hU.fromSpec ≫ g = specMap (constants_2 g U) := by
  rw [← (isAffineOpen_top _).SpecMap_appLE_fromSpec g hU le_top, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp]
  rfl

theorem schemes_curves_eq_lem_2492 {P : Spec (.of R) ⟶ Y} (hP : ⊤ ≤ P ⁻¹ᵁ U) {e : S →+* R} (he : P ≫ g = specMap e) (a : S) :
    ev P U (constants_2 g U a) = e a :=
  (PolynomialRingsNs410.SchemesCurvesNs598.combinatorics_graph_eq_of_zmod_lem_60 hP g (U := ⊤) le_top _).trans (he ▸ PolynomialRingsNs410.SchemesCurvesNs598.scheme_eq_lem_162 e a)

theorem schemes_curves_prop_of_ideal_lem_6 {y : Y} (hy : y ∈ U) {a : S} (ha : a ∉ (g y).asIdeal) :
    IsUnit (Y.presheaf.germ U y hy (constants_2 g U a)) := by
  rw [← Scheme.mem_basicOpen]
  refine (Scheme.basicOpen_appLE g U ⊤ le_top ((Scheme.ΓSpecIso (.of S)).inv a)).ge ?_
  rw [basicOpen_eq_of_affine]
  exact ⟨hy, ha⟩

theorem ideal_prop_lem_56 (σ : S →+* R) (I : Ideal S) (h : (I.map σ).IsRadical) :
    IsReduced (pullback (specMap σ) (specMap (Ideal.Quotient.mk I))) := by
  let := σ.toAlgebra
  have : _root_.IsReduced (R ⧸ I.map (algebraMap S R)) := (Ideal.isRadical_iff_quotient_reduced _).1 h
  have : _root_.IsReduced (R ⊗[S] (S ⧸ I)) :=
    isReduced_of_injective _ (Algebra.TensorProduct.quotIdealMapEquivTensorQuot R I).symm.injective
  exact isReduced_of_isOpenImmersion (pullbackSpecIso S R (S ⧸ I)).hom

theorem ideal_prop_lem_70 (I : Ideal S)
    (h : ∀ y : Y, ∃ U, y ∈ U ∧ IsAffineOpen U ∧ (I.map (constants_2 g U)).IsRadical) :
    IsReduced (pullback g (specMap (Ideal.Quotient.mk I))) := by
  choose U hy hU h using h
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers Y (fun y => Spec Γ(Y, U y)) (fun y => (hU y).fromSpec) fun y =>
    ⟨y, show y ∈ Set.range (hU y).fromSpec from (hU y).range_fromSpec ▸ hy y⟩
  refine (IsReduced.iff_of_openCover _ (Scheme.Pullback.openCoverOfLeft 𝒰 g _)).2 fun y => ?_
  change IsReduced (pullback ((hU y).fromSpec ≫ g) _)
  rw [scheme_le_lem_4]
  exact ideal_prop_lem_56 _ I (h y)

end

theorem SchemesCurvesNs520.matrix_linear_eq_of_matrix_lem (h : SchemesCurvesNs520 c G j) {F : Type} [Field F] {i : K →+* F} (P : ArtinGaloisNs1088 A i) :
    (P.artinGaloisDef_16 ≫ j) ≫ G.hom = specMap (i.comp O.subtype) := by
  rw [Category.assoc, h.generic.w, ← Category.assoc, show P.artinGaloisDef_16 ≫ A.X.hom = specMap i from Over.w P.hom,
    ← Spec.map_comp]
  rfl

theorem SchemesCurvesNs520.polynomial_rings_eq_of_mvpoly_poly_lem_272 (h : SchemesCurvesNs520 c G j) {U : G.left.Opens} {k : ι}
    {φ : MvPolynomial ι O →+* Γ(G.left, U)} (hφ : ∀ (F : Type) [Field F] (i : K →+* F) (P : ArtinGaloisNs1088 A i) x,
      c.SchemesCurvesNs414 P.artinGaloisDef_16 x → x k = 1 → ∀ p, ev (P.artinGaloisDef_16 ≫ j) U (φ p) = eval₂ (i.comp O.subtype) x p)
    {p q : MvPolynomial ι O} {π : O} {m n : ℕ} (hm : m ≠ 0) (hp : p.totalDegree < n) (hq : q.totalDegree < n * m)
    (e : φ p ^ m = constants_2 G.hom U π * φ q) (P : CoreArithmeticNs1034 A) (y : ι → AlgebraicNumbers) (hy : c.SchemesCurvesNs414 P.artinGaloisDef_16 y) :
    aeval y (map O.subtype (mvpolyPolySuppDef_58 k n p ^ m - C π * mvpolyPolySuppDef_58 k (n * m) q)) = 0 := by
  rw [aeval_def, eval₂_map]
  by_cases hk : y k = 0
  · rw [eval₂_sub, eval₂_pow, eval₂_mul, schemes_curves_eq_zero_of_mvpoly_poly_lem_10 _ hk hp, schemes_curves_eq_zero_of_mvpoly_poly_lem_10 _ hk hq,
      zero_pow hm, mul_zero, sub_zero]
  obtain ⟨l, hl, hu, hy⟩ := hy
  have hx : c.SchemesCurvesNs414 P.artinGaloisDef_16 fun i => (y k)⁻¹ * y i :=
    ⟨l, hl, (inv_ne_zero hk).isUnit.mul hu, fun i => by rw [mul_assoc, ← hy]⟩
  have h₁ := hφ _ _ P _ hx (inv_mul_cancel₀ hk)
  have hP : ⊤ ≤ (P.artinGaloisDef_16 ≫ j) ⁻¹ᵁ U := by
    by_contra hP
    have := h₁ 1
    rw [ev, dite_eq_right hP, eval₂_one] at this
    exact zero_ne_one this
  have h₂ := congrArg (PolynomialRingsNs410.SchemesCurvesNs836.abelianHeightsDef_758 hP) e
  rw [map_pow, map_mul, ← schemes_curves_eq_lem_158, ← schemes_curves_eq_lem_158, ← schemes_curves_eq_lem_158, h₁, h₁,
    schemes_curves_eq_lem_2492 _ hP (h.matrix_linear_eq_of_matrix_lem P)] at h₂
  have h₃ := schemes_curves_eq_of_mvpoly_poly_lem_112 ((algebraMap K AlgebraicNumbers).comp O.subtype)
    (((tot_deg_prop_of_mvpoly_poly_lem_6 k hp).pow m).sub ((tot_deg_prop_of_mvpoly_poly_lem_6 k hq).C_mul π)) (y k)⁻¹ y
  rw [eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, schemes_curves_eq_of_mvpoly_poly_lem_24 _ (by exact inv_mul_cancel₀ hk),
    schemes_curves_eq_of_mvpoly_poly_lem_24 _ (by exact inv_mul_cancel₀ hk), h₂, sub_self] at h₃
  exact (mul_eq_zero.1 h₃.symm).resolve_left (pow_ne_zero _ (inv_ne_zero hk))

theorem SchemesCurvesNs520.schemes_curves_prop_of_irred_lem [IsDiscreteValuationRing O] (h : SchemesCurvesNs520 c G j) {π : O.toSubring}
    (hπ : Irreducible π) (law : PolynomialRingsStruct58 c O.toSubring π) :
    IsReduced (pullback G.hom (specMap (IsLocalRing.residue O))) := by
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
  let P : ArtinGaloisNs1088 A (algebraMap K F) := Additive.ofMul η
  let ψ : Γ(G.left, U) →+* R := (G.left.presheaf.germ U y hy ≫ e.hom).hom
  have hP : P.artinGaloisDef_16 ≫ j = specMap (R.subtype.comp ψ) ≫ hU.fromSpec := by
    refine hη.symm.trans ?_
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hy, IsAffineOpen.fromSpecStalk, ← Spec.map_comp_assoc,
      ← Spec.map_comp_assoc]
    rfl
  obtain ⟨h₁, h₂⟩ : ⊤ ≤ (P.artinGaloisDef_16 ≫ j) ⁻¹ᵁ U ∧ ∀ s, ev (P.artinGaloisDef_16 ≫ j) U s = R.subtype.comp ψ s :=
    hP ▸ PolynomialRingsNs410.SchemesCurvesNs836.schemes_curves_le_lem_178 hU (R.subtype.comp ψ)
  have h₃ : ⊤ ≤ P.artinGaloisDef_16 ⁻¹ᵁ c.domain k := hk ▸ h₁
  obtain ⟨x, h₄, hx⟩ : ∃ x, x k = 1 ∧ c.SchemesCurvesNs414 P.artinGaloisDef_16 x := by
    have h₄ : ev P.artinGaloisDef_16 (c.domain k) (c.ratio k k) = 1 := by rw [c.ratio_self, schemes_curves_eq_lem_158 h₃, map_one]
    exact ⟨fun i => ev P.artinGaloisDef_16 (c.domain k) (c.ratio k i), h₄, k, h₃, by simp only [h₄, isUnit_one],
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
  have hr := (law F R hR).reduced _ _ _ m (tot_deg_prop_of_mvpoly_poly_lem_6 k hp) (tot_deg_prop_of_mvpoly_poly_lem_6 k hq)
    (h.polynomial_rings_eq_of_mvpoly_poly_lem_272 matrix_linear_eq_of_mvpoly_poly_lem_12 hm₀ hp hq ht) P _ hx hg
  have h₇ := (h₂ _).symm.trans (schemes_curves_eq_lem_2492 G.hom h₁ (h.matrix_linear_eq_of_matrix_lem P) π)
  have h₈ := (schemes_curves_eq_of_mvpoly_poly_lem_24 _ h₄ (p.totalDegree + q.totalDegree + 1) p).trans
    ((h₅ p).symm.trans (h₂ _))
  have h₉ : algebraMap K F π ≠ 0 := (map_ne_zero _).2 fun h₀ => hπ.ne_zero (Subtype.ext h₀)
  have hd : ψ (constants_2 G.hom U π) ∣ ψ (φ p) :=
    ⟨⟨_, hr⟩, Subtype.ext (h₈.symm.trans ((mul_div_cancel₀ _ h₉).symm.trans (congrArg₂ (· * ·) h₇.symm rfl)))⟩
  exact (map_dvd_iff e.commRingCatIsoToRingEquiv).1 hd

end CoreArithmeticNs2522
