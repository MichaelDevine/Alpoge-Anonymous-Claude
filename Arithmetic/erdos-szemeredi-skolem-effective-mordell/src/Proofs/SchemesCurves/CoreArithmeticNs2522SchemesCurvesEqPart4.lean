import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesNs520
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesNs446
import Proofs.CoreArithmetic.CoreArithmeticUnitPart3

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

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
variable {K : Type} [Field K] {Y : Over (Spec (.of K))} {ι R : Type} [CommRing R] (c : WittSubspaceNs1084 Y ι)
  (O : ValuationSubring K)

private noncomputable def WittSubspaceNs1084.const (k : ι) : K →+* Γ(Y.left, c.domain k) :=
  (Spec.preimage ((c.affine k).fromSpec ≫ Y.hom)).hom

private theorem WittSubspaceNs1084.mvpoly_poly_eq_lem_948 (k : ι) : specMap (c.const k) = (c.affine k).fromSpec ≫ Y.hom :=
  Spec.map_preimage _

private noncomputable def WittSubspaceNs1084.value_2 (k : ι) : MvPolynomial ι O →+* Γ(Y.left, c.domain k) :=
  eval₂Hom ((c.const k).comp O.subtype) (c.ratio k)

private theorem schemes_curves_eq_lem_1962 {S T : Type} [CommRing S] [CommRing T] (a : S →+* T) (b : R →+* S) :
    specMap (a.comp b) = specMap a ≫ specMap b := by
  rw [specMap, CommRingCat.ofHom_comp, Spec.map_comp]

private theorem schemes_curves_eq_lem_1698 {S : Type} [CommRing S] {a b : R →+* S} (h : specMap a = specMap b) : a = b :=
  congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem WittSubspaceNs1084.mvpoly_poly_coeff_eq_lem {k : ι} {a : Γ(Y.left, c.domain k) →+* R} {e : K →+* R}
    (h : (specMap a ≫ (c.affine k).fromSpec) ≫ Y.hom = specMap e) : a.comp (c.const k) = e :=
  schemes_curves_eq_lem_1698 (by rw [schemes_curves_eq_lem_1962, c.mvpoly_poly_eq_lem_948, ← h, Category.assoc])

private theorem WittSubspaceNs1084.IsCoreArithmeticEqPred2 {k l : ι} {a : Γ(Y.left, c.domain k) →+* R} {b : Γ(Y.left, c.domain l) →+* R}
    (H : specMap a ≫ (c.affine k).fromSpec = specMap b ≫ (c.affine l).fromSpec) :
    IsUnit (a (c.ratio k l)) ∧ a.comp (c.const k) = b.comp (c.const l) ∧
      ∀ i, a (c.ratio k i) = a (c.ratio k l) * b (c.ratio l i) := by
  obtain ⟨hk, matrix_linear_eq_lem_13958⟩ := PolynomialRingsNs410.SchemesCurvesNs836.schemes_curves_le_lem_178 (c.affine k) a
  obtain ⟨hl, artin_galois_le_lem_2990⟩ := PolynomialRingsNs410.SchemesCurvesNs836.schemes_curves_le_lem_178 (c.affine l) b
  refine ⟨?_, c.mvpoly_poly_coeff_eq_lem ?_, fun i => ?_⟩
  · rw [← matrix_linear_eq_lem_13958, ← PolynomialRingsNs410.SchemesCurvesNs836.mvpoly_poly_tot_deg_iff_lem_10 hk, ← c.inf_eq, Scheme.Hom.preimage_inf]
    exact le_inf hk (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm))
  · rw [H, schemes_curves_eq_lem_1962, c.mvpoly_poly_eq_lem_948, Category.assoc]
  · have := c.ratio_mul R _ l k i (hl.trans_eq (congrArg (· ⁻¹ᵁ _) H.symm)) hk
    rw [← matrix_linear_eq_lem_13958, ← matrix_linear_eq_lem_13958, ← artin_galois_le_lem_2990]
    exact this.trans (congrArg (fun P => _ * ev P _ _) H)

private theorem WittSubspaceNs1084.sum_eq_lem_1944 {k : ι} (a : Γ(Y.left, c.domain k) →+* R) (p : MvPolynomial ι O) :
    a (c.value_2 O k p) = eval₂ ((a.comp (c.const k)).comp O.subtype) (fun i => a (c.ratio k i)) p :=
  eval₂_comp_left a _ _ p

private theorem WittSubspaceNs1084.schemes_curves_exists_of_mvpoly_poly_lem_16 {k : ι} {p : MvPolynomial ι O} {n : ℕ} (hp : p.IsHomogeneous n)
    (h : c.value_2 O k p = 0) (l : ι) : ∃ N, c.ratio l k ^ N * c.value_2 O l p = 0 := by
  let b := algebraMap Γ(Y.left, c.domain l) (Localization.Away (c.ratio l k))
  obtain ⟨hl, artin_galois_le_lem_2990⟩ := PolynomialRingsNs410.SchemesCurvesNs836.schemes_curves_le_lem_178 (c.affine l) b
  have hk : ⊤ ≤ (specMap b ≫ (c.affine l).fromSpec) ⁻¹ᵁ c.domain k := by
    have := (PolynomialRingsNs410.SchemesCurvesNs836.mvpoly_poly_tot_deg_iff_lem_10 hl (c.ratio l k)).2 ((artin_galois_le_lem_2990 _).symm ▸ IsLocalization.Away.algebraMap_isUnit _)
    rw [← c.inf_eq, Scheme.Hom.preimage_inf] at this
    exact this.trans inf_le_right
  obtain ⟨-, h1, h2⟩ := c.IsCoreArithmeticEqPred2 (PolynomialRingsNs410.SchemesCurvesNs836.rep (c.affine k) hk).symm
  have : b (c.value_2 O l p) = 0 := by
    rw [c.sum_eq_lem_1944, h1, show (fun i => b (c.ratio l i)) = b (c.ratio l k) • fun i => _ from funext h2,
      PolynomialRingsNs410.schemes_curves_eq_of_mvpoly_poly_lem_94 hp, ← c.sum_eq_lem_1944, h, map_zero, mul_zero]
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (c.ratio l k)) _ _).1 this
  exact ⟨N, hN⟩

private noncomputable def WittSubspaceNs1084.mvpolyPolyIdealDef_2 : Ideal (MvPolynomial ι O) :=
  Ideal.span {p | (∃ n, p.IsHomogeneous n) ∧ ∀ k, c.value_2 O k p = 0}

attribute [local instance] MvPolynomial.gradedAlgebra in
private theorem WittSubspaceNs1084.ideal_eq_zero_lem : ∀ p ∈ c.mvpolyPolyIdealDef_2 O, ∀ n, homogeneousComponent n p ∈ c.mvpolyPolyIdealDef_2 O :=
  fun _ => homogeneousComponent_mem_of_mem (Ideal.homogeneous_span _ _ fun _ hx => hx.1)

private theorem WittSubspaceNs1084.ideal_eq_zero_lem_24 (k : ι) : ∀ p ∈ c.mvpolyPolyIdealDef_2 O, c.value_2 O k p = 0 := fun _ hp =>
  (Ideal.span_le (I := RingHom.ker (c.value_2 O k))).2 (fun _ hx => hx.2 k) hp

private theorem WittSubspaceNs1084.mvpoly_poly_exists_lem_44 (k : ι) (s : Γ(Y.left, c.domain k)) :
    ∃ (o : O) (q : MvPolynomial ι O), o ≠ 0 ∧ s * c.const k o = c.value_2 O k q := by
  obtain ⟨p, hp⟩ := c.generate k s
  obtain ⟨hk, e⟩ := PolynomialRingsNs410.SchemesCurvesNs836.schemes_curves_le_lem_178 (c.affine k) (RingHom.id _)
  have hs : s = p.eval₂ (c.const k) (c.ratio k) := by
    have := hp _ (c.const k) (Over.homMk (specMap (RingHom.id _) ≫ (c.affine k).fromSpec)
      (by simp [specMap, ← c.mvpoly_poly_eq_lem_948])) hk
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
  have := M.polynomial_rings_le_lem_78 k (X k ^ (∑ l, N l) * p) (Ideal.subset_span ⟨⟨_, ((isHomogeneous_X O k).pow _).mul hp⟩, fun l => by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (fun _ _ => Nat.zero_le (N _)) (Finset.mem_univ l))
    rw [map_mul, map_pow, hd, pow_add, show c.value_2 O l (X k) = c.ratio l k from eval₂Hom_X' _ _ _, mul_assoc, hN,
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

private theorem schemes_curves_prop_lem_996 [Fintype ι] (k : ι) : IsPullback (specMap (α k)) ((c.affine k).fromSpec ≫ Y.hom)
    (M.artin_galois_eq_lem_7100 k ≫ M.space.hom) (specMap O.subtype) := by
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
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isLocalization ((M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k).comp C)
    (c.const k) (RingHom.ext fun o => (schemes_curves_exists_lem_36 M hα k o).symm) (nonZeroDivisors O))

omit hα in
private theorem WittSubspaceNs1084.schemes_curves_exists_lem_68 (x : Y.left) : ∃ k y, (c.affine k).fromSpec y = x := by
  obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (c.cover.ge (Set.mem_univ x))
  exact ⟨k, (c.affine k).range_fromSpec.ge hk⟩

private theorem schemes_curves_eq_lem_1656 : ∃ j : Y.left ⟶ M.space.left,
    ∀ k, (c.affine k).fromSpec ≫ j = specMap (α k) ≫ M.artin_galois_eq_lem_7100 k := by
  refine schemes_curves_eq_of_scheme_lem_332 _ c.schemes_curves_exists_lem_68 _ fun k l R a b H => ?_
  obtain ⟨a, rfl⟩ := Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Spec.map_surjective b
  obtain ⟨h0, h1, h2⟩ := c.IsCoreArithmeticEqPred2 (a := a.hom) (b := b.hom) H
  have := M.glue k l _ (a.hom.comp (α k)) (b.hom.comp (α l)) _ h0
    (fun o => by simpa [schemes_curves_exists_lem_36 M hα] using RingHom.congr_fun h1 o)
    fun i => by simpa [schemes_curves_eq_lem_528 M hα] using h2 i
  rwa [schemes_curves_eq_lem_1962, schemes_curves_eq_lem_1962, Category.assoc, Category.assoc] at this

variable {j : Y.left ⟶ M.space.left} (hj : ∀ k, (c.affine k).fromSpec ≫ j = specMap (α k) ≫ M.artin_galois_eq_lem_7100 k)
include hj

private theorem schemes_curves_eq_lem_3112 (k : ι) : j ⁻¹ᵁ (M.artin_galois_eq_lem_7100 k).opensRange = c.domain k := by
  ext x
  obtain ⟨l, y, rfl⟩ := c.schemes_curves_exists_lem_68 x
  have h1 : (c.affine l).fromSpec ⁻¹ᵁ (j ⁻¹ᵁ (M.artin_galois_eq_lem_7100 k).opensRange) = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← Scheme.Hom.comp_preimage, hj, Scheme.Hom.comp_preimage, M.preimage, ← schemes_curves_eq_lem_528 M hα]
    rfl
  have h2 : (c.affine l).fromSpec ⁻¹ᵁ c.domain k = PrimeSpectrum.basicOpen (c.ratio l k) := by
    rw [← (c.affine l).fromSpec_preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf,
      (c.affine l).fromSpec_preimage_self, top_inf_eq]
  exact SetLike.ext_iff.1 (h1.trans h2.symm) y

private theorem schemes_curves_prop_lem_860 [Fintype ι] : IsPullback j Y.hom M.space.hom (specMap O.subtype) :=
  schemes_curves_prop_of_scheme_lem_872 M.artin_galois_eq_lem_7100 M.cover (fun k => IsOpenImmersion.isPullback _ _ _ _ (hj k)
    ((schemes_curves_eq_lem_3112 M hα hj k).trans (c.affine k).opensRange_fromSpec.symm)) (schemes_curves_prop_lem_996 M hα)

end WittSubspaceNs1084

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {ι : Type} {c : WittSubspaceNs1084 A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

theorem schemes_curves_exists_lem_232 [Fintype ι] (c : WittSubspaceNs1084 A.X ι) (O : ValuationSubring K) :
    ∃ (G : Over (Spec (.of O))) (j : A.X.left ⟶ G.left), SchemesCurvesNs520 c G j := by
  obtain ⟨M⟩ := SchemesCurvesNs446.schemes_curves_nonempty_of_mvpoly_poly_lem _ (c.ideal_eq_zero_lem O)
  choose α hα using fun k => M.lift k _ (c.value_2 O k) ((eval₂Hom_X' _ _ _).trans (c.ratio_self k)) (c.ideal_eq_zero_lem_24 O k)
  obtain ⟨j, hj⟩ := schemes_curves_eq_lem_1656 M hα
  have h_step_hyp_30724 : ∀ {F : Type} [Field F] {i : K →+* F} (P : ArtinGaloisNs1088 A i) {k}, ⊤ ≤ P.artinGaloisDef_16 ⁻¹ᵁ c.domain k →
      ∃ a : Γ(A.X.left, c.domain k) →+* F, (∀ s, ev P.artinGaloisDef_16 _ s = a s) ∧ specMap (a.comp (α k)) ≫ M.artin_galois_eq_lem_7100 k = P.artinGaloisDef_16 ≫ j ∧
        ∀ p, a (α k (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k p)) = eval₂ (i.comp O.subtype) (fun l => a (c.ratio k l)) p := by
    intro F _ i P k hk
    have r := PolynomialRingsNs410.SchemesCurvesNs836.rep (c.affine k) hk
    refine ⟨PolynomialRingsNs410.SchemesCurvesNs836.abelianHeightsDef_758 hk, PolynomialRingsNs410.SchemesCurvesNs836.mvpoly_poly_eq_lem_994 hk, ?_, fun p => ?_⟩
    · rw [schemes_curves_eq_lem_1962, Category.assoc, ← hj, ← Category.assoc]
      exact congrArg (· ≫ j) r
    · rw [schemes_curves_eq_of_mvpoly_poly_lem_146 M hα, c.sum_eq_lem_1944, c.mvpoly_poly_coeff_eq_lem ((congrArg (· ≫ _) r).trans (Over.w P.hom))]
  have artin_galois_eq_lem_7100 : ∀ {F : Type} [Field F] {P : Spec (.of F) ⟶ A.X.left} {x}, c.SchemesCurvesNs414 P x → ∀ k, x k ≠ 0 →
      ⊤ ≤ P ⁻¹ᵁ c.domain k ∧ ∀ l, x l = x k * ev P _ (c.ratio k l) := fun h k hk =>
    have := PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.artin_galois_eq_lem_7100 ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩ h k
    ⟨this.1.2 hk.isUnit, this.2 hk.isUnit⟩
  refine ⟨M.space, j, M.proper, ?_, schemes_curves_prop_lem_860 M hα hj, fun F _ i R _ P hR => ⟨?_, ?_⟩, fun y => ?_⟩
  · have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{0}) (Q := RingHom.Flat)
    exact IsZariskiLocalAtSource.of_openCover (Scheme.Cover.mkOfCovers ι _ M.artin_galois_eq_lem_7100 M.cover) (schemes_curves_eq_lem_3156 M hα)
  · rintro ⟨Q, hQ⟩
    obtain ⟨k, z, hz⟩ := M.cover (Q (IsLocalRing.closedPoint R))
    have hU : ⊤ ≤ Q ⁻¹ᵁ (M.artin_galois_eq_lem_7100 k ''ᵁ ⊤) := (Scheme.preimage_eq_top_of_closedPoint_mem Q (U := M.artin_galois_eq_lem_7100 k ''ᵁ ⊤) ⟨z, trivial, hz⟩).ge
    obtain ⟨φ, rfl⟩ := PolynomialRingsNs410.schemes_curves_eq_lem_192 _ hU
    have hk : ⊤ ≤ P.artinGaloisDef_16 ⁻¹ᵁ c.domain k := by
      rw [← schemes_curves_eq_lem_3112 M hα hj, ← Scheme.Hom.comp_preimage, ← hQ, ← Scheme.Hom.image_top_eq_opensRange]
      exact fun x _ => hU (Set.mem_univ (specMap R.subtype x))
    obtain ⟨a, ha, h1, -⟩ := h_step_hyp_30724 P hk
    rw [← hQ, ← Category.assoc, cancel_mono, ← schemes_curves_eq_lem_1962] at h1
    have one : a (c.ratio k k) = 1 := by rw [c.ratio_self, map_one]
    refine ⟨fun l => a (c.ratio k l), ⟨k, hk, by simp [one], fun l => by simp [one, ha]⟩, one_ne_zero,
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
      rw [← ha, show ev P.artinGaloisDef_16 _ (c.ratio k l) = x l / 1 * (1 / x k) by rw [hx' l]; field_simp]
      exact R.mul_mem (h1 l) h2
    exact ⟨specMap ((a.comp (α k)).codRestrict R mem) ≫ M.artin_galois_eq_lem_7100 k, by
      rw [← Category.assoc, ← schemes_curves_eq_lem_1962]; exact h3⟩
  · obtain ⟨k, z, rfl⟩ := M.cover y
    refine ⟨M.artin_galois_eq_lem_7100 k ''ᵁ ⊤, k, (PolynomialRingsNs410.surjSchemeDef_2 _).comp (M.polynomial_rings_eq_of_mvpoly_poly_lem_1040 k), ⟨z, trivial, rfl⟩,
      (isAffineOpen_top _).image_of_isOpenImmersion _, (PolynomialRingsNs410.surj_le_lem _).comp fun s => ?_, ?_,
      fun F _ i P x hx hk p => ?_⟩
    · obtain ⟨n, p, -, e⟩ := M.combinatorics_graph_eq_lem_462 k s
      exact ⟨p, e⟩
    · rw [Scheme.Hom.image_top_eq_opensRange, schemes_curves_eq_lem_3112 M hα hj]
    · obtain ⟨hk', hx'⟩ := artin_galois_eq_lem_7100 hx k (hk ▸ one_ne_zero)
      obtain ⟨a, ha, h3, h4⟩ := h_step_hyp_30724 P hk'
      rw [← h3]
      refine ((PolynomialRingsNs410.schemes_curves_le_lem_268 _ _).2 _).trans ((h4 p).trans ?_)
      exact congrArg (eval₂ _ · p) (funext fun l => by rw [hx' l, hk, one_mul, ha])

end CoreArithmeticNs2522
