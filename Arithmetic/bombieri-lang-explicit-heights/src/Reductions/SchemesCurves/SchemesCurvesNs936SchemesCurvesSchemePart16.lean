import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves874
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart15
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart20
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeStruct72
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart75
import Reductions.SchemesCurves.SchemesCurvesNs936SuppIffIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1408
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart9
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart61
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme38
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart9
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEqPred18
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq254
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs838
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs656
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme102
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart15
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart50
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves80
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyMvpoly
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSubsetPart2
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNonempty
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1424
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936Abs292
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1064
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

private theorem schemes_curves_prop_of_scheme_lem_72 {X : Scheme.{u}} (U : X.Opens) :
    AlgebraicGeometry.Smooth U.ι := by
  rw [← AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff]
  apply le_antisymm le_top
  intro x _
  have hg : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  exact hg

private theorem schemes_curves_prop_of_scheme_lem_310 {X Z : Scheme.{u}} (f : X ⟶ Z)
    [AlgebraicGeometry.LocallyOfFinitePresentation f] (U : X.Opens)
    (hU : U ≤ AlgebraicGeometry.Scheme.Hom.smoothLocus f) :
    AlgebraicGeometry.Smooth (U.ι ≫ f) := by
  rw [← AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff]
  apply le_antisymm le_top
  intro x _
  have hx : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap f (U.ι x))).FormallySmooth := hU x.2
  have hg : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have heq : (CommRingCat.Hom.hom
        (AlgebraicGeometry.Scheme.Hom.stalkMap (U.ι ≫ f) x)).FormallySmooth =
      (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.stalkMap f (U.ι x) ≫
        AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    congrArg (fun φ => (CommRingCat.Hom.hom φ).FormallySmooth)
      (AlgebraicGeometry.Scheme.Hom.stalkMap_comp U.ι f x)
  exact Eq.mpr heq (RingHom.FormallySmooth.comp hx hg)

private theorem scheme_iff_lem_22 {X Z : Scheme.{u}} (f : X ⟶ Z)
    [AlgebraicGeometry.LocallyOfFinitePresentation f] (x : ↥X) :
    x ∈ (↑(schemeDef_152 f) : Set ↥X) ↔
      x ∉ (↑(AlgebraicGeometry.Scheme.Hom.smoothLocus f) : Set ↥X) :=
  Iff.rfl

private theorem scheme_dvd_of_closed_lem {X W : Scheme.{u}} (f : X ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] (V : W.Opens) :
    AlgebraicGeometry.Scheme.Hom.ker (f ∣_ V) =
      (AlgebraicGeometry.Scheme.Hom.ker f).comap V.ι :=
  SchemesCurvesNs368.scheme_eq_lem_168 f V.ι (f ∣_ V) ((f ⁻¹ᵁ V).ι)
    (AlgebraicGeometry.isPullback_morphismRestrict f V).flip

private theorem schemes_curves_eq_of_scheme_lem_198 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492)
    (h : S.IsSchemesCurvesLtPred8) : S.schemesCurvesDef_126 h = (S.schemesCurvesDef_326 h).schemesCurvesDef_272 := rfl

private noncomputable def schemeSchemeDef_16 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492)
    (h_step_hyp_50980 : SchemeStruct72.{u}) (r : Γ(D.schemeDef_56, ⊤)) :
    SchemesCurvesNs736 k (D.emb ⁻¹ᵁ D.schemeDef_56.basicOpen r).toScheme
      ((D.emb ⁻¹ᵁ D.schemeDef_56.basicOpen r).ι ≫ polynomial_rings_eq_lem_6492) where
  schemeDef_56 := (D.schemeDef_56.basicOpen r).toScheme
  idealSchemeDef_48 := (D.schemeDef_56.basicOpen r).ι ≫ D.idealSchemeDef_48
  emb := D.emb ∣_ D.schemeDef_56.basicOpen r
  val_fld_3576 := (AlgebraicGeometry.isAffineOpen_top D.schemeDef_56).basicOpen r
  val_fld_2460 := by
    have := D.val_fld_2460
    have := schemes_curves_prop_of_scheme_lem_72 (D.schemeDef_56.basicOpen r)
    infer_instance
  val_fld_3324 := inferInstance
  val_fld_5944 := by
    have : AlgebraicGeometry.IsAffine (D.schemeDef_56.basicOpen r).toScheme :=
      (AlgebraicGeometry.isAffineOpen_top D.schemeDef_56).basicOpen r
    exact inferInstance
  closed_fld := inferInstance
  val_fld_4150 := by
    rw [scheme_dvd_of_closed_lem]
    exact D.val_fld_4150.schemes_curves_prop_of_ideal_scheme_lem_424 _
  comp_eq := by
    rw [← Category.assoc, AlgebraicGeometry.morphismRestrict_ι, Category.assoc, D.comp_eq]
  val_fld_760 := by
    have := D.val_fld_2460
    have := schemes_curves_prop_of_scheme_lem_72 (D.schemeDef_56.basicOpen r)
    exact h_step_hyp_50980 k _ _ inferInstance

private theorem schemes_curves_prop_of_scheme_lem_128
    (A : IdealSchemeStruct58.{u}) (hA : SchemesCurvesNs956 A) (hw : SchemeStruct58 A)
    (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : SchemesCurvesNs736 k Y p) (D' : SchemesCurvesNs736 k Y' p')
    (φ : D'.schemeDef_56 ⟶ D.schemeDef_56) (h_step_hyp_27762 : AlgebraicGeometry.Smooth φ) (ψ : Y' ⟶ Y)
    (hφ : φ ≫ D.idealSchemeDef_48 = D'.idealSchemeDef_48)
    (hsq : IsPullback D'.emb ψ φ D.emb) :
    SchemesCurvesNs566 ψ (schemeDef_78 A hw k Y' p' D')
      (schemeDef_78 A hw k Y p D) := by
  have := h_step_hyp_27762
  exact schemes_curves_prop_of_scheme_lem_782 A hA hw k Y Y' p p' D D' φ ψ hφ hsq

private theorem schemes_curves_prop_of_scheme_lem_516 {X : Scheme.{u}} (s : SchemesCurvesNs174 X) (Z : Set ↥X)
    (h : s.schemesCurvesDef_272.IsSuppSchemeLtPred4 Z) : s.IsSuppSchemeLtPred4 Z := by
  intro i hi x hx
  have coeff_ne_zero_of_val_lem : s.center i ≠ ⊤ := by
    intro h0
    have h1 : (s.center i).support = ⊥ :=
      (AlgebraicGeometry.Scheme.IdealSheafData.support_eq_bot_iff _).mpr h0
    have h2 : x ∈ ((⊥ : TopologicalSpace.Closeds ↥(s.IsAbsEqPred4 i)) : Set ↥(s.IsAbsEqPred4 i)) := by
      rw [← h1]; exact hx
    exact h2
  obtain ⟨j, hj, hji⟩ := s.schemes_curves_exists_lem_96 hi coeff_ne_zero_of_val_lem
  subst hji
  have h1 := h j (by rw [SchemesCurvesNs174.schemes_curves_eq_lem_620]; exact hj) x
    (by rw [SchemesCurvesNs174.schemes_curves_eq_lem_2184]; exact hx)
  rwa [SchemesCurvesNs174.schemes_curves_eq_lem_1998] at h1

private theorem schemes_curves_prop_of_scheme_lem_786 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] {S T : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492} (e : S = T)
    (hS : S.IsSchemesCurvesLtPred8) (hT : T.IsSchemesCurvesLtPred8) (Z : Set ↥Y)
    (h : (S.schemesCurvesDef_326 hS).IsSuppSchemeLtPred4 Z) : (T.schemesCurvesDef_326 hT).IsSuppSchemeLtPred4 Z := by
  subst e
  exact h

private theorem schemes_curves_prop_of_scheme_lem_634 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) :
    AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492 := by
  rw [← D.comp_eq]
  infer_instance

theorem schemes_curves_prop_of_scheme_lem_796
    (hres : SchemesCurvesNs810.{u}) (hB : (schemesCurvesDef_550 hres).CoreArithmeticStruct52)
    (h_integral_hyp_2 : IdealSuppSchemeStruct4.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth polynomial_rings_eq_lem_6492) (t : ℕ)
    (ht : t < (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).mvpolyPolySuppDef) :
    (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).idealSchemeDef_58 t = ⊤ := by
  have : AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492 := schemes_curves_prop_of_scheme_lem_634 D
  have hiso := SchemesCurvesNs368.schemes_curves_prop_of_scheme_lem_640 SchemesCurvesNs368.irred_scheme_mem_lem hres hB h_integral_hyp_2
    (SchemesCurvesNs368.schemes_curves_prop_lem_1564 (schemesCurvesDef_532 hres h_integral_hyp_2)) k Y polynomial_rings_eq_lem_6492 D
  have hle : t ≤ (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).mvpolyPolySuppDef := le_of_lt ht
  have h_step_hyp_30736 : NoetherianSpace
      ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 t) :=
    SchemesCurvesNs560.schemes_curves_prop_lem_696 _
      (SchemesCurvesNs560.schemes_curves_prop_lem_1424 (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2))) t hle
  have hopen : IsOpen ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemesCurvesDef_544 t) :=
    hiso t ht
  apply (Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 _).mpr
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  have h1 := SchemesCurvesNs560.supp_subset_lem_38
    (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)) t hy
  have h2 : y ∈ (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemesCurvesDef_544 t :=
    SchemesCurvesNs368.schemes_curves_prop_of_scheme_lem_806 hres hB h_integral_hyp_2 D polynomial_rings_eq_of_mvpoly_poly_lem_560 t ht y h1
  have h3 := SchemesCurvesNs560.supp_subset_lem_60
    (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)) t h_step_hyp_30736 hopen hy
  rw [SchemesCurvesNs560.schemes_curves_eq_lem_2500, SchemesCurvesNs560.schemes_curves_eq_lem_754] at h3
  exact h3 h2

theorem schemes_curves_prop_of_scheme_lem_476
    (hres : SchemesCurvesNs810.{u}) (hB : (schemesCurvesDef_550 hres).CoreArithmeticStruct52)
    (h_integral_hyp_2 : IdealSuppSchemeStruct4.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth polynomial_rings_eq_lem_6492)
    (hbl : (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLtPred8) (t : ℕ)
    (ht : t < (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).mvpolyPolySuppDef) :
    ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemesCurvesDef_326 hbl).center t = ⊤ := by
  rw [SchemesCurvesNs560.schemes_curves_eq_lem_1286, SchemesCurvesNs560.scheme_eq_lem_206,
    schemes_curves_prop_of_scheme_lem_796 hres hB h_integral_hyp_2 D polynomial_rings_eq_of_mvpoly_poly_lem_560 t ht]
  exact AlgebraicGeometry.Scheme.ker_eq_top_of_isEmpty ..

private theorem schemes_curves_prop_of_scheme_lem_632
    (hres : SchemesCurvesNs810.{u}) (hB : (schemesCurvesDef_550 hres).CoreArithmeticStruct52)
    (h_integral_hyp_2 : IdealSuppSchemeStruct4.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth polynomial_rings_eq_lem_6492)
    (hbl : (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLtPred8) :
    ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemesCurvesDef_326 hbl).IsSchemesCurvesLePred46 = 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have h0 : 0 < ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemesCurvesDef_326 hbl).IsSchemesCurvesLePred46 :=
    Nat.pos_of_ne_zero coeff_ne_zero_of_val_lem
  have h1 := SchemesCurvesNs174.schemes_curves_lt_lem_88 _ h0
  have h2 := SchemesCurvesNs174.schemes_curves_ne_lem _ h0
  rw [SchemesCurvesNs560.schemes_curves_eq_lem_2852] at h1
  exact h2 (schemes_curves_prop_of_scheme_lem_476 hres hB h_integral_hyp_2 D polynomial_rings_eq_of_mvpoly_poly_lem_560 hbl _ h1)

private theorem schemes_curves_prop_of_scheme_lem_824
    (hres : SchemesCurvesNs810.{u}) (hB : (schemesCurvesDef_550 hres).CoreArithmeticStruct52)
    (h_integral_hyp_2 : IdealSuppSchemeStruct4.{u})
    (hA : SchemesCurvesNs956 (schemesCurvesDef_532 hres h_integral_hyp_2))
    (hw : SchemeStruct58 (schemesCurvesDef_532 hres h_integral_hyp_2))
    (h_step_hyp_50980 : SchemeStruct72.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.LocallyOfFinitePresentation polynomial_rings_eq_lem_6492]
    (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) :
    (schemeDef_78 (schemesCurvesDef_532 hres h_integral_hyp_2) hw k Y polynomial_rings_eq_lem_6492 D).IsSuppSchemeLtPred4
      (↑(schemeDef_152 polynomial_rings_eq_lem_6492) : Set ↥Y) := by
  intro i hi x hx
  by_contra hns
  have hy : (schemeDef_78 (schemesCurvesDef_532 hres h_integral_hyp_2) hw k Y polynomial_rings_eq_lem_6492 D).schemesCurvesDef_52 i x ∈
      (↑(AlgebraicGeometry.Scheme.Hom.smoothLocus polynomial_rings_eq_lem_6492) : Set ↥Y) := by
    by_contra h
    exact hns ((scheme_iff_lem_22 polynomial_rings_eq_lem_6492 _).mpr h)
  obtain ⟨W, h_step_hyp_44176, hW⟩ :=
    ((AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding D.emb).isInducing).isOpen_iff.mp
      (AlgebraicGeometry.Scheme.Hom.smoothLocus polynomial_rings_eq_lem_6492).isOpen
  have h_exp_norm_hyp :
      D.emb
        ((schemeDef_78 (schemesCurvesDef_532 hres h_integral_hyp_2) hw k Y polynomial_rings_eq_lem_6492 D).schemesCurvesDef_52 i x)
        ∈ W := by
    have h2 :
        (schemeDef_78 (schemesCurvesDef_532 hres h_integral_hyp_2) hw k Y polynomial_rings_eq_lem_6492 D).schemesCurvesDef_52 i x ∈
          ⇑D.emb ⁻¹' W := by
      rw [hW]; exact hy
    exact h2
  obtain ⟨U', h_step_hyp_5152, h_eq_hyp_1782, h_le_hyp_5774⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (AlgebraicGeometry.isBasis_basicOpen D.schemeDef_56)
      (show D.emb
          ((schemeDef_78 (schemesCurvesDef_532 hres h_integral_hyp_2) hw k Y polynomial_rings_eq_lem_6492 D).schemesCurvesDef_52 i x)
          ∈ (⟨W, h_step_hyp_44176⟩ : D.schemeDef_56.Opens) from h_exp_norm_hyp)
  obtain ⟨r, hr⟩ := h_step_hyp_5152
  have hyV : (schemeDef_78 (schemesCurvesDef_532 hres h_integral_hyp_2) hw k Y polynomial_rings_eq_lem_6492 D).schemesCurvesDef_52 i x ∈
      D.emb ⁻¹ᵁ D.schemeDef_56.basicOpen r := by
    have h3 :
        D.emb
          ((schemeDef_78 (schemesCurvesDef_532 hres h_integral_hyp_2) hw k Y polynomial_rings_eq_lem_6492 D).schemesCurvesDef_52 i x)
          ∈ D.schemeDef_56.basicOpen r := by
      rw [hr]; exact h_eq_hyp_1782
    exact h3
  have h_step_hyp_33630 : (D.emb ⁻¹ᵁ D.schemeDef_56.basicOpen r) ≤
      AlgebraicGeometry.Scheme.Hom.smoothLocus polynomial_rings_eq_lem_6492 := by
    intro z hz
    have h3 : D.emb z ∈ D.schemeDef_56.basicOpen r := hz
    rw [hr] at h3
    have h5 : z ∈ ⇑D.emb ⁻¹' W := h_le_hyp_5774 h3
    rw [hW] at h5
    exact h5
  have h_step_hyp_28078 : AlgebraicGeometry.IsAffine (D.emb ⁻¹ᵁ D.schemeDef_56.basicOpen r).toScheme :=
    ((AlgebraicGeometry.isAffineOpen_top D.schemeDef_56).basicOpen r).preimage D.emb
  have h_eq_hyp_9404 : AlgebraicGeometry.Smooth ((D.emb ⁻¹ᵁ D.schemeDef_56.basicOpen r).ι ≫ polynomial_rings_eq_lem_6492) :=
    schemes_curves_prop_of_scheme_lem_310 polynomial_rings_eq_lem_6492 _ h_step_hyp_33630
  have h_step_hyp_16502 : AlgebraicGeometry.QuasiCompact ((D.emb ⁻¹ᵁ D.schemeDef_56.basicOpen r).ι ≫ polynomial_rings_eq_lem_6492) :=
    inferInstance
  have hlen0 : (schemeDef_78 (schemesCurvesDef_532 hres h_integral_hyp_2) hw k
      (D.emb ⁻¹ᵁ D.schemeDef_56.basicOpen r).toScheme
      ((D.emb ⁻¹ᵁ D.schemeDef_56.basicOpen r).ι ≫ polynomial_rings_eq_lem_6492) (schemeSchemeDef_16 D h_step_hyp_50980 r)).length = 0 := by
    rw [schemes_curves_eq_of_scheme_lem_934, schemes_curves_eq_of_scheme_lem_198, SchemesCurvesNs174.schemes_curves_eq_lem_620]
    exact schemes_curves_prop_of_scheme_lem_632 hres hB h_integral_hyp_2 (schemeSchemeDef_16 D h_step_hyp_50980 r) h_eq_hyp_9404 _
  have hps := schemes_curves_prop_of_scheme_lem_128 (schemesCurvesDef_532 hres h_integral_hyp_2) hA hw k Y
      (D.emb ⁻¹ᵁ D.schemeDef_56.basicOpen r).toScheme polynomial_rings_eq_lem_6492
      ((D.emb ⁻¹ᵁ D.schemeDef_56.basicOpen r).ι ≫ polynomial_rings_eq_lem_6492) D (schemeSchemeDef_16 D h_step_hyp_50980 r)
      (D.schemeDef_56.basicOpen r).ι (schemes_curves_prop_of_scheme_lem_72 (D.schemeDef_56.basicOpen r))
      (D.emb ⁻¹ᵁ D.schemeDef_56.basicOpen r).ι rfl
      (AlgebraicGeometry.isPullback_morphismRestrict D.emb (D.schemeDef_56.basicOpen r))
  obtain ⟨ρ, e, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := hps
  have h_eq_hyp_3558 :
      (schemeDef_78 (schemesCurvesDef_532 hres h_integral_hyp_2) hw k Y polynomial_rings_eq_lem_6492 D).schemesCurvesDef_52 i x ∈
        Set.range ⇑(D.emb ⁻¹ᵁ D.schemeDef_56.basicOpen r).ι := by
    rw [AlgebraicGeometry.Scheme.Opens.range_ι]
    exact hyV
  obtain ⟨x', h_step_hyp_2490⟩ := h_eq_hyp_3558
  obtain ⟨z, matrix_linear_eq_lem_13028, hz2⟩ :=
    AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
      (f := (D.emb ⁻¹ᵁ D.schemeDef_56.basicOpen r).ι)
      (g := (schemeDef_78 (schemesCurvesDef_532 hres h_integral_hyp_2) hw k Y polynomial_rings_eq_lem_6492 D).schemesCurvesDef_52 i)
      x' x h_step_hyp_2490
  have hex : ∃ w, w ∈
      (((schemeDef_78 (schemesCurvesDef_532 hres h_integral_hyp_2) hw k Y polynomial_rings_eq_lem_6492 D).center i).comap
        (Limits.pullback.snd (D.emb ⁻¹ᵁ D.schemeDef_56.basicOpen r).ι
          ((schemeDef_78 (schemesCurvesDef_532 hres h_integral_hyp_2) hw k Y polynomial_rings_eq_lem_6492 D).schemesCurvesDef_52
            i))).support := by
    refine ⟨z, ?_⟩
    have hmem : z ∈
        (↑((((schemeDef_78 (schemesCurvesDef_532 hres h_integral_hyp_2) hw k Y polynomial_rings_eq_lem_6492 D).center
          i).comap (Limits.pullback.snd (D.emb ⁻¹ᵁ D.schemeDef_56.basicOpen r).ι
            ((schemeDef_78 (schemesCurvesDef_532 hres h_integral_hyp_2) hw k Y polynomial_rings_eq_lem_6492 D).schemesCurvesDef_52
              i))).support) : Set _) := by
      rw [SchemesCurvesNs936.supp_eq_of_ideal_scheme_lem]
      show (Limits.pullback.snd (D.emb ⁻¹ᵁ D.schemeDef_56.basicOpen r).ι
          ((schemeDef_78 (schemesCurvesDef_532 hres h_integral_hyp_2) hw k Y polynomial_rings_eq_lem_6492 D).schemesCurvesDef_52 i)) z
          ∈ (↑((schemeDef_78 (schemesCurvesDef_532 hres h_integral_hyp_2) hw k Y polynomial_rings_eq_lem_6492 D).center
                i).support : Set _)
      rw [hz2]
      exact hx
    exact hmem
  obtain ⟨j, hj, -⟩ := (h4 i hi).mp hex
  rw [hlen0] at hj
  exact absurd hj (Nat.not_lt_zero j)

theorem schemes_curves_prop_of_scheme_lem_408
    (hres : SchemesCurvesNs810.{u}) (hB : (schemesCurvesDef_550 hres).CoreArithmeticStruct52)
    (h_integral_hyp_2 : IdealSuppSchemeStruct4.{u})
    (hA : SchemesCurvesNs956 (schemesCurvesDef_532 hres h_integral_hyp_2))
    (hw : SchemeStruct58 (schemesCurvesDef_532 hres h_integral_hyp_2))
    (h_step_hyp_50980 : SchemeStruct72.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.LocallyOfFinitePresentation polynomial_rings_eq_lem_6492]
    (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492)
    (hbl : (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLtPred8) :
    ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemesCurvesDef_326 hbl).IsSuppSchemeLtPred4
      (↑(schemeDef_152 polynomial_rings_eq_lem_6492) : Set ↥Y) := by
  apply schemes_curves_prop_of_scheme_lem_516
  have h := schemes_curves_prop_of_scheme_lem_824 hres hB h_integral_hyp_2 hA hw h_step_hyp_50980 D
  rw [schemes_curves_eq_of_scheme_lem_934] at h
  exact h

theorem schemes_curves_prop_lem_824 :
    IsSchemesCurvesPropPred14.{u} schemesCurvesDef_586 schemes_curves_eq_lem_1326
      schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770 schemes_curves_prop_lem_1338 := by
  intro k _ _ Y polynomial_rings_eq_lem_6492 _ _ _ _
  unfold SchemesCurvesNs936.SchemesCurvesNs374.IsSchemesCurvesEqPred244
  have h_step_hyp_43250 :
      ((schemeDef_188 schemes_curves_eq_lem_1326 schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770
          k Y polynomial_rings_eq_lem_6492).schemesCurvesDef_384 schemesCurvesDef_586).IsSchemesCurvesLtPred8 :=
    schemes_curves_prop_lem_1316 k Y polynomial_rings_eq_lem_6492 _
  have key := schemes_curves_prop_of_scheme_lem_408 schemes_curves_eq_lem_3930
    schemes_curves_prop_lem_1064 schemes_curves_eq_lem_1328
    (schemes_curves_prop_lem_1382 schemes_curves_eq_lem_3930 schemes_curves_prop_lem_1064
      schemes_curves_eq_lem_1328
      (schemes_curves_prop_lem_1288 (schemesCurvesDef_550 schemes_curves_eq_lem_3930) schemes_curves_prop_lem_1064))
    schemes_curves_prop_lem_1316 schemes_curves_eq_lem_1744
    (schemeDef_188 schemes_curves_eq_lem_1326 schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770
      k Y polynomial_rings_eq_lem_6492) h_step_hyp_43250
  rw [← SchemesCurvesNs374.schemes_curves_eq_lem_4092]
  exact schemes_curves_prop_of_scheme_lem_786
    (schemes_curves_eq_of_scheme_lem_920 schemesCurvesDef_586 schemes_curves_eq_lem_1326
      schemes_curves_eq_lem_2028 mvpoly_poly_eq_lem_1770 k Y polynomial_rings_eq_lem_6492) h_step_hyp_43250 _ _ key

end SchemesCurvesNs936
