import Proofs.SchemesCurves.SchemesCurvesNs440SchemesCurvesMem
import Proofs.SchemesCurves.SchemesCurvesNs440SchemesCurvesPrime

noncomputable section

open CategoryTheory AlgebraicGeometry Arithmetic2.V.SchemeSetting MvPolynomial

namespace Arithmetic2.Hyperbolic.Log2.SchemesCurvesNs440

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem schemes_curves_prop_lem_1336 (A : Subalgebra k K) :
    IsIdealPrimeSchemeEqPred (Spec.map (CommRingCat.ofHom A.val.toRingHom)) := by
  intro q
  refine (PrimeSpectrum.le_iff_specializes (R := A) _ _).mp ?_
  intro a ha
  have h0 : (A.val a : K) = 0 := by
    by_contra h
    exact ha (isUnit_iff_ne_zero.mpr h)
  have : a = 0 := Subtype.ext h0
  rw [this]
  exact q.asIdeal.zero_mem

theorem scheme_eq_lem_270 (A : Subalgebra k K) (q : Spec (CommRingCat.of A)) (a : A) :
    schemeDef_114 (Spec.map (CommRingCat.ofHom A.val.toRingHom)) (schemes_curves_prop_lem_1336 A) q
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) = (a : K) := by
  have h1 : ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (schemes_curves_prop_lem_1336 A q)).hom
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) =
      (Spec (CommRingCat.of A)).presheaf.germ ⊤
        ((Spec.map (CommRingCat.ofHom A.val.toRingHom)).base (schemeDef_232 K)) trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) := by
    exact ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkSpecializes
      (Spec (CommRingCat.of A)).presheaf (U := ⊤) trivial (schemes_curves_prop_lem_1336 A q)) _
  have h2 := Scheme.Hom.germ_stalkMap_apply (Spec.map (CommRingCat.ofHom A.val.toRingHom)) ⊤
    (schemeDef_232 K) trivial ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
  have h3 : (Spec.map (CommRingCat.ofHom A.val.toRingHom)).app ⊤
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv (A.val a) :=
    (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom A.val.toRingHom)) a).symm
  have h4 := ConcreteCategory.congr_hom
    (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of K) (x := schemeDef_232 K)) (A.val a)
  simp only [schemeDef_114, RingHom.comp_apply, CommRingCat.hom_comp]
  rw [h1, h2, h3]
  erw [← h4, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
  exact IsLocalization.lift_eq _ _

theorem schemes_curves_eq_of_scheme_lem_352 {X : Scheme.{0}} (η : Spec (CommRingCat.of K) ⟶ X) (hη : IsIdealPrimeSchemeEqPred η)
    (U : X.Opens) (s : Γ(X, U)) {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    schemeDef_114 η hη x (X.presheaf.germ U x hx s) = schemeDef_114 η hη y (X.presheaf.germ U y hy s) := by
  have key : ∀ z (hz : z ∈ U), (X.presheaf.stalkSpecializes (hη z)).hom (X.presheaf.germ U z hz s)
      = X.presheaf.germ U (η.base (schemeDef_232 K)) ((hη z).mem_open U.isOpen hz) s := fun z hz =>
    ConcreteCategory.congr_hom (TopCat.Presheaf.germ_stalkSpecializes X.presheaf hz (hη z)) s
  simp only [schemeDef_114, RingHom.comp_apply, CommRingCat.hom_comp, key]

theorem schemes_curves_eq_of_scheme_lem_498 {X X' : Scheme.{0}} (π : X' ⟶ X) {η : Spec (CommRingCat.of K) ⟶ X}
    {η' : Spec (CommRingCat.of K) ⟶ X'} (hη : IsIdealPrimeSchemeEqPred η) (val_fld_128 : IsIdealPrimeSchemeEqPred η') (h : η' ≫ π = η)
    (V : X.Opens) (s : Γ(X, V)) (x' : X') (hx : π.base x' ∈ V) :
    schemeDef_114 η' val_fld_128 x' (X'.presheaf.germ (π ⁻¹ᵁ V) x' hx (π.app V s)) =
      schemeDef_114 η hη (π.base x') (X.presheaf.germ V (π.base x') hx s) := by
  rw [← Scheme.Hom.germ_stalkMap_apply, schemes_curves_eq_of_scheme_lem_600 π hη val_fld_128 h]

theorem schemes_curves_eq_of_mvpoly_poly_lem_118 {σ : Type} (x : σ → K) (c : σ) {p : MvPolynomial σ k} {d : ℕ}
    (hp : p.IsHomogeneous d) : aeval (fun i => x i / x c) p = aeval x p / x c ^ d := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.sum_div, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have IsPolyCoeffNatDegLePred6 : (m.sum fun _ e => e) = d := by
    have := hp (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [mul_div_assoc]
  congr 1
  simp only [Finsupp.prod, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← IsPolyCoeffNatDegLePred6]
  rfl

theorem schemes_curves_mem_of_mvpoly_poly_lem_28 (Y : ArtinGaloisNs80 k K) (c : Fin (Y.M + 1)) {p : MvPolynomial (Fin (Y.M + 1)) k}
    {d : ℕ} (hp : p.IsHomogeneous d) : aeval Y.x p / Y.x c ^ d ∈ Y.artin_galois_eq_lem_7100 c := by
  rw [← schemes_curves_eq_of_mvpoly_poly_lem_118 _ _ hp, ArtinGaloisNs80.artin_galois_eq_lem_7100, Algebra.adjoin_range_eq_range_aeval]
  exact ⟨p, rfl⟩

theorem schemes_curves_prop_of_scheme_lem_774 {Y : ArtinGaloisNs80 k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X} (hι : IsSchemePropPred14 Y f η ι)
    (b : Fin (Y.M + 1)) : QuasiCompact (ι b) := by
  have hO : ∀ c, IsOpenImmersion (ι c) := fun c => (hι.1 c).1
  refine @HasAffineProperty.of_iSup_eq_top _ _
    AlgebraicGeometry.instHasAffinePropertyQuasiCompactCompactSpaceCarrierCarrierCommRingCat _ _
    (ι b) _ (fun c => (⟨(ι c).opensRange, isAffineOpen_opensRange _⟩ : X.affineOpens)) ?_ ?_
  · refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨c, q, hq⟩ := hι.2.1 x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨c, q, hq⟩
  · intro c
    refine isCompact_iff_compactSpace.mp ?_
    have hs : ((ι b ⁻¹ᵁ (ι c).opensRange : (Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))).Opens) :
        Set (Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)))) =
        (PrimeSpectrum.basicOpen (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.artin_galois_eq_lem_7100 b) :
          Set (PrimeSpectrum (Y.artin_galois_eq_lem_7100 b))) :=
      Set.ext fun q => hι.2.2 b c q
    have hc := PrimeSpectrum.isCompact_basicOpen
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.artin_galois_eq_lem_7100 b)
    rw [← hs] at hc
    exact hc

def mvpolyPolyDef_1100 (Y : ArtinGaloisNs80 k K) (c : Fin (Y.M + 1)) {p : MvPolynomial (Fin (Y.M + 1)) k} {d : ℕ}
    (hp : p.IsHomogeneous d) : Y.artin_galois_eq_lem_7100 c :=
  ⟨aeval Y.x p / Y.x c ^ d, schemes_curves_mem_of_mvpoly_poly_lem_28 Y c hp⟩

def idealMvpolyPolyDef_6 (Y : ArtinGaloisNs80 k K) (c : Fin (Y.M + 1)) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d) :
    (Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 c))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop ((Ideal.span (Set.range fun l => mvpolyPolyDef_1100 Y c (hg l))).map
    (Scheme.ΓSpecIso (CommRingCat.of (Y.artin_galois_eq_lem_7100 c))).inv.hom)

section WittSubspaceNs1084

variable {Y : ArtinGaloisNs80 k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
  {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X}
  [∀ b, IsOpenImmersion (ι b)]

theorem schemes_curves_mem_lem_156 (hι : IsSchemePropPred14 Y f η ι) (c : Fin (Y.M + 1)) :
    η.base (schemeDef_232 K) ∈ (ι c) ''ᵁ ⊤ := by
  rw [← (hι.1 c).2.2]
  exact ⟨_, trivial, rfl⟩

theorem scheme_mem_of_mvpoly_poly_lem (hι : IsSchemePropPred14 Y f η ι) (hη : IsIdealPrimeSchemeEqPred η) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d)
    (b c : Fin (Y.M + 1)) (l : Fin s) (H : IsAffineOpen ((ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤))) :
    (ι b).app ((ι c) ''ᵁ ⊤) (((ι c).appIso ⊤).inv
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.artin_galois_eq_lem_7100 c))).inv (mvpolyPolyDef_1100 Y c (hg l)))) ∈
      (idealMvpolyPolyDef_6 Y b hg).ideal ⟨_, H⟩ := by
  set t : Y.artin_galois_eq_lem_7100 b := ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ with ht
  have h_le_hyp_9018 : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ (Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))).inv t) := by
    intro q hq
    rw [basicOpen_eq_of_affine]
    obtain ⟨q', -, hq'⟩ := hq
    exact (hι.2.2 b c q).mp ⟨q', hq'⟩
  have hu : IsUnit ((Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))).presheaf.map
        (homOfLE (le_top : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ ⊤)).op
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))).inv t)) := by
    have h0 := RingedSpace.isUnit_res_basicOpen (Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))).toRingedSpace
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))).inv t)
    have h1 := h0.map ((Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))).presheaf.map (homOfLE h_le_hyp_9018).op).hom
    convert h1 using 1
    exact (ConcreteCategory.congr_hom ((Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))).presheaf.map_comp _ _)
      _)
  obtain ⟨u, hu⟩ := hu
  have polynomial_rings_eq_lem_1442 : (Spec.map (CommRingCat.ofHom (Y.artin_galois_eq_lem_7100 b).val.toRingHom)).base (schemeDef_232 K) ∈
      (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) := by
    have e : (ι b).base ((Spec.map (CommRingCat.ofHom (Y.artin_galois_eq_lem_7100 b).val.toRingHom)).base (schemeDef_232 K)) =
        η.base (schemeDef_232 K) := by
      rw [← (hι.1 b).2.2]
      rfl
    change (ι b).base _ ∈ (ι c) ''ᵁ ⊤
    rw [e]
    exact schemes_curves_mem_lem_156 hι c
  have polynomial_rings_eq_lem_774 : (ι c).base ((Spec.map (CommRingCat.ofHom (Y.artin_galois_eq_lem_7100 c).val.toRingHom)).base (schemeDef_232 K)) ∈
      (ι c) ''ᵁ ⊤ := ⟨_, trivial, rfl⟩
  have h_step_hyp_37908 : ∀ a : Y.artin_galois_eq_lem_7100 b, schemeDef_114 _ (schemes_curves_prop_lem_1336 (Y.artin_galois_eq_lem_7100 b)) _
      ((Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))).presheaf.germ _ _ polynomial_rings_eq_lem_1442
        ((Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))).presheaf.map
        (homOfLE (le_top : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))).inv a))) = (a : K) := fun a => by
    rw [TopCat.Presheaf.germ_res_apply]
    exact scheme_eq_lem_270 _ _ a
  have val_iff_lem_340 : schemeDef_114 _ (schemes_curves_prop_lem_1336 (Y.artin_galois_eq_lem_7100 b)) _
      ((Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))).presheaf.germ _ _ polynomial_rings_eq_lem_1442 u.inv) =
      (Y.x c / Y.x b)⁻¹ := by
    have h1 := congrArg (fun z => schemeDef_114 _ (schemes_curves_prop_lem_1336 (Y.artin_galois_eq_lem_7100 b)) _
      ((Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))).presheaf.germ _ _ polynomial_rings_eq_lem_1442 z)) u.val_inv
    simp only [map_mul, map_one, hu, h_step_hyp_37908 t] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have core_arithmetic_eq_lem_9548 : schemeDef_114 _ (schemes_curves_prop_lem_1336 (Y.artin_galois_eq_lem_7100 b)) _
      ((Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))).presheaf.germ _ _ polynomial_rings_eq_lem_1442
        ((ι b).app ((ι c) ''ᵁ ⊤) (((ι c).appIso ⊤).inv
          ((Scheme.ΓSpecIso (CommRingCat.of (Y.artin_galois_eq_lem_7100 c))).inv (mvpolyPolyDef_1100 Y c (hg l)))))) =
      aeval Y.x (g l) / Y.x c ^ d := by
    refine (schemes_curves_eq_of_scheme_lem_498 (ι b) hη (schemes_curves_prop_lem_1336 (Y.artin_galois_eq_lem_7100 b)) (hι.1 b).2.2 _ _ _ polynomial_rings_eq_lem_1442).trans ?_
    refine (schemes_curves_eq_of_scheme_lem_352 η hη _ _ polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_774).trans ?_
    refine (schemes_curves_eq_of_scheme_lem_498 (ι c) hη (schemes_curves_prop_lem_1336 (Y.artin_galois_eq_lem_7100 c)) (hι.1 c).2.2 _ _ _
      polynomial_rings_eq_lem_774).symm.trans ?_
    rw [Scheme.Hom.appIso_inv_app_apply]
    erw [TopCat.Presheaf.germ_res_apply]
    exact scheme_eq_lem_270 _ _ _
  have key : (ι b).app ((ι c) ''ᵁ ⊤) (((ι c).appIso ⊤).inv
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.artin_galois_eq_lem_7100 c))).inv (mvpolyPolyDef_1100 Y c (hg l)))) =
      (Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))).presheaf.map
        (homOfLE (le_top : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))).inv (mvpolyPolyDef_1100 Y b (hg l))) *
        u.inv ^ d := by
    apply (inj_prop_of_scheme_lem _ (schemes_curves_prop_lem_1336 (Y.artin_galois_eq_lem_7100 b)) _).comp
      (germ_injective_of_isIntegral _ _ polynomial_rings_eq_lem_1442)
    simp only [Function.comp_apply, map_mul, map_pow]
    rw [core_arithmetic_eq_lem_9548, h_step_hyp_37908, val_iff_lem_340]
    have hb := Y.x_ne b
    have hc := Y.x_ne c
    simp only [mvpolyPolyDef_1100, inv_div, div_pow]
    field_simp
  rw [key, idealMvpolyPolyDef_6, Scheme.IdealSheafData.ofIdealTop_ideal]
  exact Ideal.mul_mem_right _ _
    (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)))

theorem schemes_curves_prop_lem_652 (hι : IsSchemePropPred14 Y f η ι) (b c : Fin (Y.M + 1)) :
    IsAffineOpen ((ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤)) := by
  have e : (ι b) ⁻¹ᵁ ((ι c) ''ᵁ ⊤) = (Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))).basicOpen
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.artin_galois_eq_lem_7100 b))).inv
        ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩) := by
    rw [basicOpen_eq_of_affine]
    ext q
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨q', -, hq'⟩ := h
      exact (hι.2.2 b c q).mp ⟨q', hq'⟩
    · obtain ⟨q', hq'⟩ := (hι.2.2 b c q).mpr h
      exact ⟨q', trivial, hq'⟩
  rw [e]
  exact (isAffineOpen_top _).basicOpen _

variable (ι) in
def idealMvpolyPolyDef_4 {s d : ℕ} {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k}
    (hg : ∀ l, (g l).IsHomogeneous d) : X.IdealSheafData :=
  ⨅ b, (idealMvpolyPolyDef_6 Y b hg).map (ι b)

theorem schemes_curves_eq_of_mvpoly_poly_lem_36 (hι : IsSchemePropPred14 Y f η ι) (hη : IsIdealPrimeSchemeEqPred η) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d)
    (c : Fin (Y.M + 1)) : (idealMvpolyPolyDef_4 ι hg).comap (ι c) = idealMvpolyPolyDef_6 Y c hg := by
  apply le_antisymm
  · exact (Scheme.IdealSheafData.comap_mono (ι c) (iInf_le _ c)).trans
      (Scheme.IdealSheafData.comap_map_le _ _)
  · apply Scheme.IdealSheafData.le_of_isAffine
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, idealMvpolyPolyDef_6,
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap,
      Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    rw [idealMvpolyPolyDef_4, Scheme.IdealSheafData.ideal_iInf, iInf_apply, Ideal.mem_iInf]
    intro b
    have := schemes_curves_prop_of_scheme_lem_774 hι b
    rw [Scheme.IdealSheafData.ideal_map _ _ _ (schemes_curves_prop_lem_652 hι b c), Ideal.mem_comap]
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply]
    exact scheme_mem_of_mvpoly_poly_lem hι hη hg b c l _

theorem ideal_eq_of_mvpoly_poly_lem_20 (hι : IsSchemePropPred14 Y f η ι) (hη : IsIdealPrimeSchemeEqPred η) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y.M + 1)) k} (hg : ∀ l, (g l).IsHomogeneous d)
    (c : Fin (Y.M + 1)) (q : Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 c))) :
    ∃ e : Fin s → X.presheaf.stalk ((ι c).base q),
      (∀ l, schemeDef_114 η hη _ (e l) = aeval Y.x (g l) / Y.x c ^ d) ∧
        IsIdealPrimeAbsExistsPred4 (idealMvpolyPolyDef_4 ι hg) ((ι c).base q) = Ideal.span (Set.range e) := by
  have hψ : Function.Bijective ((ι c).stalkMap q).hom :=
    ConcreteCategory.bijective_of_isIso ((ι c).stalkMap q)
  let mvpoly_poly_eventually_lem_40 : Fin s → (Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 c))).presheaf.stalk q := fun l =>
    (Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 c))).presheaf.germ ⊤ q trivial
      ((Scheme.ΓSpecIso (CommRingCat.of (Y.artin_galois_eq_lem_7100 c))).inv (mvpolyPolyDef_1100 Y c (hg l)))
  have hinv : ∀ l, ((ι c).stalkMap q).hom ((inv ((ι c).stalkMap q)).hom (mvpoly_poly_eventually_lem_40 l)) = mvpoly_poly_eventually_lem_40 l :=
    fun l => by rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]
  refine ⟨fun l => (inv ((ι c).stalkMap q)).hom (mvpoly_poly_eventually_lem_40 l), fun l => ?_, ?_⟩
  · rw [← schemes_curves_eq_of_scheme_lem_600 (ι c) hη (schemes_curves_prop_lem_1336 (Y.artin_galois_eq_lem_7100 c)) (hι.1 c).2.2 q, hinv]
    exact scheme_eq_lem_270 _ _ _
  · have h1 := schemes_curves_eq_of_ideal_scheme_lem_734 (ι c) (idealMvpolyPolyDef_4 ι hg) q
    rw [schemes_curves_eq_of_mvpoly_poly_lem_36 hι hη hg c,
      schemes_curves_eq_of_ideal_scheme_lem_866 (idealMvpolyPolyDef_6 Y c hg) ⟨⊤, isAffineOpen_top _⟩ (x := q) trivial,
      idealMvpolyPolyDef_6, Scheme.IdealSheafData.ofIdealTop_ideal] at h1
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
      Ideal.map_span, ← Set.range_comp] at h1
    rw [← Ideal.comap_map_of_bijective _ hψ (I := Ideal.span (Set.range _)), Ideal.map_span,
      ← Set.range_comp]
    have hcomp : (((ι c).stalkMap q).hom ∘ fun l => (inv ((ι c).stalkMap q)).hom (mvpoly_poly_eventually_lem_40 l)) =
        mvpoly_poly_eventually_lem_40 := funext hinv
    rw [hcomp]
    have h2 : Ideal.span (Set.range mvpoly_poly_eventually_lem_40) = Ideal.map ((ι c).stalkMap q).hom
        (IsIdealPrimeAbsExistsPred4 (idealMvpolyPolyDef_4 ι hg) ((ι c).base q)) := by
      rw [← h1]
      rfl
    rw [h2, Ideal.comap_map_of_bijective _ hψ]

end WittSubspaceNs1084

theorem schemes_curves_eq_of_mvpoly_poly_lem_148 {Y : ArtinGaloisNs80 k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X}
    (hι : IsSchemePropPred14 Y f η ι) (hη : IsIdealPrimeSchemeEqPred η) {s d : ℕ} (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k)
    (hg : ∀ l, (g l).IsHomogeneous d) : ∃ J : X.IdealSheafData, ∀ (x : X) (c : Fin (Y.M + 1))
      (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 c)), (ι c).base q = x → ∃ e : Fin s → X.presheaf.stalk x,
        (∀ l, schemeDef_114 η hη x (e l) = aeval Y.x (g l) / Y.x c ^ d) ∧
          IsIdealPrimeAbsExistsPred4 J x = Ideal.span (Set.range e) := by
  have : ∀ b, IsOpenImmersion (ι b) := fun b => (hι.1 b).1
  refine ⟨idealMvpolyPolyDef_4 ι hg, fun x c q hx => ?_⟩
  subst hx
  exact ideal_eq_of_mvpoly_poly_lem_20 hι hη hg c q

end Arithmetic2.Hyperbolic.Log2.SchemesCurvesNs440
