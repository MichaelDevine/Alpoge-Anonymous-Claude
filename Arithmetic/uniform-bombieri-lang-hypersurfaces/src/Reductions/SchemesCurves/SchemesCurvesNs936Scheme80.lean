import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs174SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme258
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart7
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart2
import Reductions.SchemesCurves.IsOpenMapSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart61
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme38
import Reductions.SchemesCurves.SchemesCurvesNs368ClosedIrredStruct
import Reductions.SchemesCurves.SchemesCurvesNs368IdealScheme52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart9
import Reductions.SchemesCurves.SchemesCurvesNs368SchemesCurvesLe
import Reductions.SchemesCurves.SchemesCurvesNs368IdealScheme98
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme102
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart48
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936DisjointSchemeStruct
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves80
import Reductions.SchemesCurves.SchemesCurvesNs936SuppEqIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNonempty
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1424
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesClosedPart4
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs368

def schemeDef_80 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492]
    (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (A : IdealSchemeStruct58.{u}) (t : ℕ) :
    (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).IsAbsEqPred4 t ⟶ Spec (CommRingCat.of k) :=
  (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).schemesCurvesDef_434 t

theorem schemes_curves_eq_of_scheme_lem_1184 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492]
    (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (A : IdealSchemeStruct58.{u}) (t : ℕ) :
    schemeDef_80 k Y polynomial_rings_eq_lem_6492 D A t = (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).schemesCurvesDef_434 t :=
  rfl

theorem schemes_curves_subset_of_scheme_lem_8 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492] (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (t : ℕ)
    {C : Set ↥(S.schemeDef_268 t)} (hC : C ∈ S.IsSuppAbsIffPred2 t) :
    C ⊆ S.schemesCurvesDef_544 t := by
  rw [SchemesCurvesNs560.closed_eq_lem_30]
  exact Set.subset_sUnion_of_mem hC

theorem schemes_curves_eq_of_closed_scheme_lem_16 {X X' W : Scheme.{u}} (f : X ⟶ W) (g : X' ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (h : AlgebraicGeometry.Scheme.Hom.ker f = AlgebraicGeometry.Scheme.Hom.ker g) :
    ∃ e : X ≅ X', e.hom ≫ g = f := by
  have hgf : AlgebraicGeometry.Scheme.Hom.ker f ≤ AlgebraicGeometry.Scheme.Hom.ker g :=
    le_of_eq h
  have hfg : AlgebraicGeometry.Scheme.Hom.ker g ≤ AlgebraicGeometry.Scheme.Hom.ker f :=
    le_of_eq h.symm
  obtain ⟨ψ, h_step_hyp_63120⟩ : ∃ ψ : X ⟶ X', ψ ≫ g = f :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift g f hfg,
      AlgebraicGeometry.IsClosedImmersion.lift_fac g f hfg⟩
  obtain ⟨φ, h_ne_zero_hyp_570⟩ : ∃ φ : X' ⟶ X, φ ≫ f = g :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift f g hgf,
      AlgebraicGeometry.IsClosedImmersion.lift_fac f g hgf⟩
  have : CategoryTheory.Mono f := inferInstance
  have : CategoryTheory.Mono g := inferInstance
  have h1 : ψ ≫ φ = 𝟙 X := by
    apply (CategoryTheory.cancel_mono f).1
    rw [Category.assoc, h_ne_zero_hyp_570, h_step_hyp_63120, Category.id_comp]
  have h2 : φ ≫ ψ = 𝟙 X' := by
    apply (CategoryTheory.cancel_mono g).1
    rw [Category.assoc, h_step_hyp_63120, h_ne_zero_hyp_570, Category.id_comp]
  exact ⟨⟨ψ, φ, h1, h2⟩, h_step_hyp_63120⟩

theorem scheme_eq_lem_168 {X₁ Y₁ U V : Scheme.{u}}
    (f : X₁ ⟶ Y₁) [AlgebraicGeometry.QuasiCompact f] (g : V ⟶ Y₁)
    [AlgebraicGeometry.IsOpenImmersion g] (f' : U ⟶ V) (g' : U ⟶ X₁)
    (H : CategoryTheory.IsPullback g' f' f g) :
    AlgebraicGeometry.Scheme.Hom.ker f' =
      (AlgebraicGeometry.Scheme.Hom.ker f).comap g := by
  have : AlgebraicGeometry.QuasiCompact f' := SchemesCurvesNs936.schemes_curves_prop_of_scheme_lem_746 H
  exact SchemesCurvesNs936.schemes_curves_eq_of_scheme_lem_1090 H

private theorem schemes_curves_prop_of_scheme_lem_648 {X X' Sc : Scheme.{u}} (e : X ≅ X') (g : X' ⟶ Sc)
    (h : AlgebraicGeometry.Smooth (e.hom ≫ g)) : AlgebraicGeometry.Smooth g := by
  have := h
  have hg : AlgebraicGeometry.Smooth (e.inv ≫ (e.hom ≫ g)) := inferInstance
  rwa [← Category.assoc, e.inv_hom_id, Category.id_comp] at hg

theorem schemes_curves_prop_of_scheme_lem_788 {A B V W Sc : Scheme.{u}} (e : A ≅ B)
    (ι₀ : A ⟶ V) (a : V ⟶ W) (g : B ⟶ W) (q : W ⟶ Sc)
    (he : e.hom ≫ g = ι₀ ≫ a)
    (h : AlgebraicGeometry.Smooth (ι₀ ≫ a ≫ q)) :
    AlgebraicGeometry.Smooth (g ≫ q) := by
  refine schemes_curves_prop_of_scheme_lem_648 e (g ≫ q) ?_
  have key : e.hom ≫ g ≫ q = ι₀ ≫ a ≫ q := by
    rw [← Category.assoc, he, Category.assoc]
  rw [key]
  exact h

theorem scheme_eq_lem_172 {W Z : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (f : W ⟶ Z) :
    (AlgebraicGeometry.Scheme.Hom.ker f).radical = AlgebraicGeometry.Scheme.Hom.ker f := by
  have hle : (AlgebraicGeometry.Scheme.Hom.ker f).radical
      ≤ AlgebraicGeometry.Scheme.Hom.ker f := by
    show (AlgebraicGeometry.Scheme.Hom.ker f).radical ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals
        (fun U : Z.affineOpens =>
          RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)))
    rw [AlgebraicGeometry.Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U
    have h1 : (AlgebraicGeometry.Scheme.Hom.ker f).ideal U ≤
        RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.ideal_ofIdeals_le _ U
    refine le_trans (Ideal.radical_mono h1) ?_
    exact Ideal.isRadical_bot.comap _
  exact le_antisymm hle (AlgebraicGeometry.Scheme.IdealSheafData.le_radical _)

theorem schemes_curves_le_lem_90 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {E : List X.IdealSheafData}
    (s : SchemesCurvesNs936.SchemesCurvesNs226 p I E) (hI : SchemesCurvesNs936.SchemesCurvesNs420 I) :
    ∀ i : ℕ, i ≤ s.toSchemesCurvesNs174.length → SchemesCurvesNs936.SchemesCurvesNs420 (s.ideal i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : s.ideal 0 = I.comap s.toSchemesCurvesNs174.isoZero.hom := by
      rw [s.matrix_linear_eq_zero_of_mvpoly_poly_lem_48, SchemesCurvesNs936.SchemesCurvesNs174.schemes_curves_eq_lem_120]
    rw [h0]
    exact SchemesCurvesNs936.schemes_curves_prop_of_ideal_scheme_lem_230 s.toSchemesCurvesNs174.isoZero I hI
  | succ i ih =>
    intro hi
    have hi' : i < s.toSchemesCurvesNs174.length := hi
    have matrix_linear_mem_lem_1702 : (s.toSchemesCurvesNs174.center i).comap (s.toSchemesCurvesNs174.schemesCurvesDef_78 i) ^ 1 * s.ideal (i + 1)
        = (s.ideal i).comap (s.toSchemesCurvesNs174.schemesCurvesDef_78 i) := by
      have h2 := s.prop_fld_1732 i hi'
      rw [SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_404] at h2
      rw [pow_one]
      exact h2
    exact SchemesCurvesNs936.schemes_curves_prop_of_ideal_scheme_lem_534 SchemesCurvesNs936.ideal_scheme_eq_lem_54
      (s.toSchemesCurvesNs174.schemesCurvesDef_78 i) (s.toSchemesCurvesNs174.center i)
      (s.toSchemesCurvesNs174.schemes_curves_prop_lem_1402 i hi') 1 (s.ideal i) (s.ideal (i + 1)) matrix_linear_mem_lem_1702
      (ih (Nat.le_of_succ_le hi))

theorem schemes_curves_prop_of_ideal_closed_lem_12 {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    (I Z : W.IdealSheafData) (Mem : Set ↥W)
    (h_eq_hyp_6184 : SchemesCurvesNs936.SchemesCurvesNs542 W p I 1 Mem Z)
    (T : Set ↥W) (h_closed_hyp_58 : IsClosed T) (h_irred_hyp_10 : IsIrreducible T)
    (ξ x : ↥W) (hξ : IsGenericPoint ξ T) (hx : x ∈ T)
    (h_step_hyp_51266 : AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
        (⟨T, h_closed_hyp_58⟩ : TopologicalSpace.Closeds ↥W)).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ T)
    (hxi : ξ ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint T Mem)
    (h_step_hyp_48690 : ∀ z ∈ T, IsIdealSchemeIdealIffPred2 I
      (Scheme.IdealSheafData.vanishingIdeal (⟨T, h_closed_hyp_58⟩ : TopologicalSpace.Closeds ↥W)) z)
    (matrix_linear_exists_lem_288 : x ∈ (Z.support : Set ↥W)) : False := by
  have h_step_hyp_42678 := schemes_curves_prop_of_ideal_scheme_lem_174
    (h_eq_hyp_6184.schemes_curves_prop_of_ideal_scheme_lem_342 (⊤ : W.Opens).ι)
  refine schemes_curves_prop_of_ideal_scheme_lem_68 irred_scheme_mem_lem schemes_curves_prop_lem_1604 p I Z 1 Mem
    ⟨T, ξ, x, h_closed_hyp_58, h_irred_hyp_10, hξ, hx⟩ ⊤ ?_ h_step_hyp_42678 hp rfl ?_ hcomp hxi hdisj ?_ matrix_linear_exists_lem_288
  · simp
  · rw [ideal_scheme_eq_lem_12]
    exact h_step_hyp_51266
  · intro z hz
    rw [ideal_scheme_eq_lem_12]
    exact h_step_hyp_48690 z hz

private theorem schemes_curves_prop_of_scheme_lem_738 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth polynomial_rings_eq_lem_6492) :
    AlgebraicGeometry.Smooth (S.IsSchemesCurvesLePred14 0 ≫ S.schemesCurvesDef_80 0) := by
  have : AlgebraicGeometry.Smooth polynomial_rings_eq_lem_6492 := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have det_exists_lem_30 : AlgebraicGeometry.Scheme.Hom.ker (S.IsSchemesCurvesLePred14 0)
      = AlgebraicGeometry.Scheme.Hom.ker (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv) := by
    rw [SchemesCurvesNs560.schemes_curves_eq_lem_3502, Scheme.IdealSheafData.ker_subschemeι,
      SchemesCurvesNs560.scheme_eq_lem_268]
  obtain ⟨e, he⟩ :=
    schemes_curves_eq_of_closed_scheme_lem_16 (S.IsSchemesCurvesLePred14 0) (S.emb ≫ S.schemesCurvesDef_470.isoZero.inv) det_exists_lem_30
  have h_step_hyp_11072 : S.schemesCurvesDef_470.isoZero.inv ≫ S.schemesCurvesDef_80 0 = S.idealSchemeDef_48 := by
    rw [SchemesCurvesNs560.schemes_curves_eq_lem_660, SchemesCurvesNs936.SchemesCurvesNs174.schemes_curves_eq_lem_120,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have key : e.hom ≫ polynomial_rings_eq_lem_6492 = S.IsSchemesCurvesLePred14 0 ≫ S.schemesCurvesDef_80 0 := by
    rw [← he]
    simp only [Category.assoc]
    rw [h_step_hyp_11072, S.val_fld_658]
  rw [← key]
  infer_instance

private theorem schemes_curves_prop_of_scheme_lem_752 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492)
    (hN : ∀ j ≤ S.mvpolyPolySuppDef, AlgebraicGeometry.IsNoetherian (S.artinGaloisDef_40 j))
    (i : ℕ) (hi' : i < S.mvpolyPolySuppDef)
    (ih' : AlgebraicGeometry.Smooth (S.IsSchemesCurvesLePred14 i ≫ S.schemesCurvesDef_80 i))
    (polynomial_rings_eq_lem_148 : ∀ y : ↥(S.schemeDef_268 (i + 1)),
      (S.idealDef_10 i).base ((S.IsSchemesCurvesLePred14 (i + 1)).base y) ∉
        ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i))) :
    AlgebraicGeometry.Smooth (S.IsSchemesCurvesLePred14 (i + 1) ≫ S.schemesCurvesDef_80 (i + 1)) := by
  have := ih'
  have h_step_hyp_25630 : AlgebraicGeometry.IsReduced (S.schemeDef_268 i) :=
    SchemesCurvesNs560.schemes_curves_prop_lem_1004 S hN i (Nat.le_of_lt hi')
  have h_step_hyp_28384 : AlgebraicGeometry.IsReduced (S.schemeDef_268 (i + 1)) :=
    SchemesCurvesNs560.schemes_curves_prop_lem_1004 S hN (i + 1) hi'
  set U : (S.artinGaloisDef_40 (i + 1)).Opens :=
    (TopologicalSpace.Opens.map (S.idealDef_10 i).base).obj (S.IsSuppIffPred6 i) with h_closed_hyp_8
  have h_step_hyp_29072 : (U : Set ↥(S.artinGaloisDef_40 (i + 1))) ⊆
      ⇑(S.idealDef_10 i).base ⁻¹'
        ((S.IsSuppIffPred6 i : (S.artinGaloisDef_40 i).Opens) : Set ↥(S.artinGaloisDef_40 i)) := fun _ hx => hx
  have hgi : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ S.idealDef_10 i) :=
    SchemesCurvesNs560.schemes_curves_prop_lem_106 S i hi' U h_step_hyp_29072
  have h_step_hyp_10996 : Set.range ⇑(S.IsSchemesCurvesLePred14 (i + 1)).base ⊆ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro z ⟨y, rfl⟩
    exact (S.supp_iff_lem_62 i _).mpr (polynomial_rings_eq_lem_148 y)
  set j := AlgebraicGeometry.IsOpenImmersion.lift U.ι (S.IsSchemesCurvesLePred14 (i + 1)) h_step_hyp_10996 with h_step_hyp_51794
  have hj : j ≫ U.ι = S.IsSchemesCurvesLePred14 (i + 1) :=
    AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
  have hjc : AlgebraicGeometry.IsClosedImmersion (j ≫ U.ι) := by
    rw [hj]; infer_instance
  have : AlgebraicGeometry.IsClosedImmersion j :=
    AlgebraicGeometry.IsClosedImmersion.of_comp j U.ι
  have hbase : ∀ y : ↥(S.schemeDef_268 (i + 1)),
      U.ι.base (j.base y) = (S.IsSchemesCurvesLePred14 (i + 1)).base y := by
    intro y
    rw [show U.ι.base (j.base y) = (j ≫ U.ι).base y from rfl, hj]
  have h_step_hyp_20488 : ∀ y : ↥(S.schemeDef_268 (i + 1)),
      (S.idealDef_10 i).base ((S.IsSchemesCurvesLePred14 (i + 1)).base y)
        = (S.IsSchemesCurvesLePred14 i).base ((S.schemesCurvesDef_570 i).base y) := by
    intro y
    have h : (S.schemesCurvesDef_570 i ≫ S.IsSchemesCurvesLePred14 i).base y
        = (S.IsSchemesCurvesLePred14 (i + 1) ≫ S.idealDef_10 i).base y := by
      rw [S.schemes_curves_eq_lem_3074 i]
    exact h.symm
  set pre : Set ↥(U.toScheme) := ⇑(U.ι ≫ S.idealDef_10 i).base ⁻¹'
      (((S.idealDef_222 i).support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 i)) :
        Set ↥(S.artinGaloisDef_40 i)) with hpre
  have h_closed_hyp_4 : IsClosed pre := by
    rw [hpre]
    exact (S.idealDef_222 i).support.2.preimage
      (U.ι ≫ S.idealDef_10 i).base.hom.continuous
  have h_step_hyp_40558 : S.idealDef_222 i = AlgebraicGeometry.Scheme.Hom.ker (S.IsSchemesCurvesLePred14 i) := by
    rw [SchemesCurvesNs560.schemes_curves_eq_lem_3502, Scheme.IdealSheafData.ker_subschemeι]
  have h1 : Scheme.IdealSheafData.vanishingIdeal
      ((S.idealDef_222 i).support) = S.idealDef_222 i := by
    rw [Scheme.IdealSheafData.vanishingIdeal_support, h_step_hyp_40558]
    exact scheme_eq_lem_172 (S.IsSchemesCurvesLePred14 i)
  have h_step_hyp_8792 : (S.idealDef_222 i).comap (U.ι ≫ S.idealDef_10 i)
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨pre, h_closed_hyp_4⟩ : TopologicalSpace.Closeds ↥(U.toScheme)) := by
    calc (S.idealDef_222 i).comap (U.ι ≫ S.idealDef_10 i)
        = (Scheme.IdealSheafData.vanishingIdeal
            ((S.idealDef_222 i).support)).comap (U.ι ≫ S.idealDef_10 i) := by rw [h1]
      _ = Scheme.IdealSheafData.vanishingIdeal
            (⟨pre, h_closed_hyp_4⟩ : TopologicalSpace.Closeds ↥(U.toScheme)) :=
          ideal_scheme_eq_lem_38 (U.ι ≫ S.idealDef_10 i) _ _ rfl
  have h_step_hyp_23710 : Set.range ⇑j.base = pre := by
    rw [hpre]
    ext z
    simp only [Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨y, rfl⟩
      rw [show (U.ι ≫ S.idealDef_10 i).base (j.base y)
          = (S.idealDef_10 i).base (U.ι.base (j.base y)) from rfl, hbase y, h_step_hyp_20488 y,
        ← Scheme.IdealSheafData.range_subschemeι (S.idealDef_222 i)]
      exact ⟨(S.schemesCurvesDef_570 i).base y, rfl⟩
    · intro hz
      have h_mem_hyp_1992 : U.ι.base z ∈ ((U : (S.artinGaloisDef_40 (i + 1)).Opens) :
          Set ↥(S.artinGaloisDef_40 (i + 1))) := by
        rw [← Scheme.Opens.range_ι U]
        exact ⟨z, rfl⟩
      have hnc : (S.idealDef_10 i).base (U.ι.base z) ∉
          (((S.idealDef_184 i).support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 i)) :
            Set ↥(S.artinGaloisDef_40 i)) :=
        (S.supp_iff_lem_62 i _).mp (h_step_hyp_29072 h_mem_hyp_1992)
      have core_arithmetic_prop_lem_2620 : (S.idealDef_10 i).base (U.ι.base z) ∈
          (((S.idealDef_222 i).support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 i)) :
            Set ↥(S.artinGaloisDef_40 i)) := hz
      have h_eq_hyp_2206 : Set.range ⇑(S.IsSchemesCurvesLePred14 (i + 1)).base
          = closure (⇑(S.idealDef_10 i).base ⁻¹'
              ((((S.idealDef_222 i).support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 i)) :
                  Set ↥(S.artinGaloisDef_40 i)) \
                (((S.idealDef_184 i).support : TopologicalSpace.Closeds ↥(S.artinGaloisDef_40 i)) :
                  Set ↥(S.artinGaloisDef_40 i)))) :=
        SchemesCurvesNs560.supp_eq_lem_48 S hN i hi'
      have hx : U.ι.base z ∈ Set.range ⇑(S.IsSchemesCurvesLePred14 (i + 1)).base := by
        rw [h_eq_hyp_2206]
        exact subset_closure ⟨core_arithmetic_prop_lem_2620, hnc⟩
      obtain ⟨w, hw⟩ := hx
      refine ⟨w, ?_⟩
      apply U.ι.isOpenEmbedding.injective
      rw [hbase w, hw]
  have h_step_hyp_29562 : Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
      (⟨pre, h_closed_hyp_4⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι.base
        = pre := by
    rw [SchemesCurvesNs936.supp_eq_of_ideal_scheme_lem_44,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨pre, h_closed_hyp_4⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.ideal_scheme_prop_lem _ _
  obtain ⟨e, he⟩ := SchemesCurvesNs936.schemes_curves_eq_of_closed_scheme_lem_24 j
    (Scheme.IdealSheafData.vanishingIdeal
      (⟨pre, h_closed_hyp_4⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι
    (h_step_hyp_23710.trans h_step_hyp_29562.symm)
  have h_step_hyp_52990 : AlgebraicGeometry.Smooth
      ((S.idealDef_222 i).subschemeι ≫ S.schemesCurvesDef_80 i) := by
    rw [← SchemesCurvesNs560.schemes_curves_eq_lem_3502]
    exact ih'
  have h_step_hyp_45354 := schemes_curves_prop_of_ideal_scheme_lem_386
    (U.ι ≫ S.idealDef_10 i) (S.idealDef_222 i) (S.schemesCurvesDef_80 i) h_step_hyp_52990
  rw [h_step_hyp_8792] at h_step_hyp_45354
  have h_step_hyp_24042 : S.idealDef_10 i ≫ S.schemesCurvesDef_80 i = S.schemesCurvesDef_80 (i + 1) := by
    rw [SchemesCurvesNs560.schemes_curves_eq_lem_660, SchemesCurvesNs560.schemes_curves_eq_lem_660, ← Category.assoc,
      ← SchemesCurvesNs936.SchemesCurvesNs174.schemes_curves_eq_lem_3602]
  have hgoal : S.IsSchemesCurvesLePred14 (i + 1) ≫ S.schemesCurvesDef_80 (i + 1)
      = e.hom ≫ ((Scheme.IdealSheafData.vanishingIdeal
          (⟨pre, h_closed_hyp_4⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι
          ≫ ((U.ι ≫ S.idealDef_10 i) ≫ S.schemesCurvesDef_80 i)) := by
    rw [← hj, ← h_step_hyp_24042, ← he]
    simp only [Category.assoc]
  rw [hgoal]
  have := h_step_hyp_45354
  infer_instance

private theorem schemes_curves_prop_of_scheme_lem_462
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (A : IdealSchemeStruct58.{u})
    (h_step_hyp_30268 : ∀ C₁ C₂ : Set ↥((D.schemesCurvesDef_384 A).schemeDef_268 0),
      C₁ ∈ irreducibleComponents ↥((D.schemesCurvesDef_384 A).schemeDef_268 0) →
      C₂ ∈ irreducibleComponents ↥((D.schemesCurvesDef_384 A).schemeDef_268 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂) :
    ∀ (t : ℕ),
      (∀ s, s ≤ t → ∀ y : ↥((D.schemesCurvesDef_384 A).schemeDef_268 s),
        (D.schemesCurvesDef_384 A).IsMvpolyPolyLogHeightExistsPred s (((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 s).base y)) →
      t ≤ (D.schemesCurvesDef_384 A).mvpolyPolySuppDef →
      ∀ C : Set ↥((D.schemesCurvesDef_384 A).schemeDef_268 t),
        C ∈ irreducibleComponents ↥((D.schemesCurvesDef_384 A).schemeDef_268 t) →
        ∀ h_subset_hyp_198 : IsClosed (⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 t).base '' C),
        ∀ x : ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 t),
          x ∈ ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 t).base '' C →
          IsIdealSchemeIdealIffPred2 ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal t)
            (Scheme.IdealSheafData.vanishingIdeal
              (⟨⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 t).base '' C, h_subset_hyp_198⟩ :
                TopologicalSpace.Closeds ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 t))) x := by
  intro t
  induction t with
  | zero =>
    intro _ _ C hC h_subset_hyp_198 x hx
    classical
    have h_step_hyp_52980 : TopologicalSpace.NoetherianSpace ↥((D.schemesCurvesDef_384 A).schemeDef_268 0) :=
      (D.schemesCurvesDef_384 A).schemes_curves_prop_lem_696 (schemes_curves_le_lem_346 D A) 0
        (Nat.zero_le _)
    have h_eq_hyp_2418 := (D.schemesCurvesDef_384 A).closed_prop_lem_32 0
    have h_closed_hyp_114 : IsClosed (Set.range ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base) := h_eq_hyp_2418.isClosed_range
    have h_eq_hyp_4574 := ideal_scheme_eq_of_closed_lem_6 D A h_closed_hyp_114
    obtain ⟨ArtinGaloisNs2700, h_step_hyp_26782⟩ : ∃ B : Set ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 0),
        B = ⋃ C'' ∈ (irreducibleComponents ↥((D.schemesCurvesDef_384 A).schemeDef_268 0) \ {C}),
          ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base '' C'' := ⟨_, rfl⟩
    have hfin : (irreducibleComponents ↥((D.schemesCurvesDef_384 A).schemeDef_268 0) \ {C}).Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset
    have h_closed_hyp_124 : IsClosed ArtinGaloisNs2700 := by
      rw [h_step_hyp_26782]
      exact hfin.isClosed_biUnion fun C'' hC'' =>
        h_eq_hyp_2418.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hC''.1)
    have hxU : x ∈ ArtinGaloisNs2700ᶜ := by
      intro hmem
      rw [h_step_hyp_26782] at hmem
      obtain ⟨C'', h_step_hyp_10924, hxim⟩ := Set.mem_iUnion₂.mp hmem
      obtain ⟨z, h_step_hyp_44258, hz⟩ := hxim
      obtain ⟨w, h_step_hyp_59352, hw⟩ := hx
      have hzw : z = w := h_eq_hyp_2418.injective (hz.trans hw.symm)
      rw [hzw] at h_step_hyp_44258
      have coeff_ne_zero_of_val_lem : C'' ≠ C := fun h => h_step_hyp_10924.2 (Set.mem_singleton_iff.mpr h)
      exact Set.disjoint_left.mp (h_step_hyp_30268 C'' C h_step_hyp_10924.1 hC coeff_ne_zero_of_val_lem) h_step_hyp_44258 h_step_hyp_59352
    have h_exists_hyp_82 : (Set.range ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base) ∩ ArtinGaloisNs2700ᶜ
        = (⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 0).base '' C) ∩ ArtinGaloisNs2700ᶜ := by
      ext z
      constructor
      · rintro ⟨⟨w, rfl⟩, hz⟩
        refine ⟨?_, hz⟩
        by_cases hw : w ∈ C
        · exact ⟨w, hw, rfl⟩
        · refine absurd ?_ hz
          rw [h_step_hyp_26782]
          refine Set.mem_biUnion ⟨irreducibleComponent_mem_irreducibleComponents w, ?_⟩
            ⟨w, mem_irreducibleComponent, rfl⟩
          intro h
          exact hw (h ▸ mem_irreducibleComponent)
      · rintro ⟨⟨w, h_step_hyp_59352, rfl⟩, hz⟩
        exact ⟨⟨w, rfl⟩, hz⟩
    rw [h_eq_hyp_4574]
    exact ideal_scheme_prop_lem_6 _ _ ⟨ArtinGaloisNs2700ᶜ, h_closed_hyp_124.isOpen_compl⟩ _ hxU h_exists_hyp_82
  | succ i ih =>
    intro polynomial_rings_eq_lem_148 hi C hC h_subset_hyp_198 x hx
    classical
    have hN := schemes_curves_le_lem_346 D A
    have hi' : i < (D.schemesCurvesDef_384 A).mvpolyPolySuppDef := Nat.lt_of_succ_le hi
    have hilt : i < (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).length := hi'
    obtain ⟨η, h_step_hyp_41352⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
    obtain ⟨C', h_step_hyp_60758, val_fld_128, _⟩ :=
      (D.schemesCurvesDef_384 A).schemes_curves_mem_lem_230 hN i hi' C hC η h_step_hyp_41352
    have h_closed_hyp_108 : IsClosed (⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C') :=
      ((D.schemesCurvesDef_384 A).closed_prop_lem_32 i).isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ h_step_hyp_60758)
    obtain ⟨y, h_step_hyp_36306, hxy⟩ := hx
    have h_step_hyp_30372 : (D.schemesCurvesDef_384 A).IsMvpolyPolyLogHeightExistsPred (i + 1) x := by
      rw [← hxy]
      exact polynomial_rings_eq_lem_148 (i + 1) le_rfl y
    have hnot := (((D.schemesCurvesDef_384 A).supp_iff_lem_76 i x).mp h_step_hyp_30372).1
    have val_fld_2040 : ((D.schemesCurvesDef_384 A).idealDef_10 i).base x ∈
        ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C' :=
      SchemesCurvesNs560.schemes_curves_mem_lem_68 (D.schemesCurvesDef_384 A) i C η h_step_hyp_41352
        C' val_fld_128 x ⟨y, h_step_hyp_36306, hxy⟩
    obtain ⟨V, hxV, h_step_hyp_53082⟩ := (schemes_curves_mem_of_ideal_scheme_lem_52 _ _ _).mp
      (ih (fun s hs => polynomial_rings_eq_lem_148 s (le_trans hs (Nat.le_succ i))) (Nat.le_of_succ_le hi)
        C' h_step_hyp_60758 h_closed_hyp_108 _ val_fld_2040)
    obtain ⟨V', hV'⟩ : ∃ V' : ((D.schemesCurvesDef_384 A).artinGaloisDef_40 i).Opens, V' = V := ⟨V, rfl⟩
    have h_mem_hyp_364 : ((D.schemesCurvesDef_384 A).idealDef_10 i).base x ∈ V' := by
      rw [hV']; exact hxV
    have h_step_hyp_35184 : ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal i).comap V'.ι
        = (Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C', h_closed_hyp_108⟩ :
              TopologicalSpace.Closeds ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 i))).comap V'.ι := by
      rw [hV']; exact h_step_hyp_53082
    obtain ⟨U, h_step_hyp_7584⟩ : ∃ U : ((D.schemesCurvesDef_384 A).artinGaloisDef_40 (i + 1)).Opens,
        U = (TopologicalSpace.Opens.map ((D.schemesCurvesDef_384 A).idealDef_10 i).base).obj
          (V' ⊓ (D.schemesCurvesDef_384 A).IsSuppIffPred6 i) := ⟨_, rfl⟩
    have h_step_hyp_29072 : (U : Set ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 (i + 1))) ⊆
        ⇑((D.schemesCurvesDef_384 A).idealDef_10 i).base ⁻¹'
          (((D.schemesCurvesDef_384 A).IsSuppIffPred6 i : ((D.schemesCurvesDef_384 A).artinGaloisDef_40 i).Opens) :
            Set ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 i)) := by
      rw [h_step_hyp_7584]
      intro z hz
      exact hz.2
    have h_mem_hyp_3358 : ∀ z : ↥U, ((D.schemesCurvesDef_384 A).idealDef_10 i).base (U.ι.base z) ∉
        (((D.schemesCurvesDef_384 A).idealDef_184 i).support :
          Set ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 i)) := by
      intro z
      exact h_step_hyp_29072 z.2
    have hxU : x ∈ U := by
      rw [h_step_hyp_7584]
      exact ⟨h_mem_hyp_364, ((D.schemesCurvesDef_384 A).supp_iff_lem_62 i _).mpr hnot⟩
    have : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i) :=
      SchemesCurvesNs560.schemes_curves_prop_lem_106 (D.schemesCurvesDef_384 A) i hi' U h_step_hyp_29072
    have h_step_hyp_41356 : ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).mvpoly_poly_tot_deg_ne_zero_lem_28 i).comap U.ι = ⊤ := by
      refine SchemesCurvesNs936.schemes_curves_eq_of_ideal_disjoint_lem_2 _ _ ?_
      rw [Set.disjoint_left]
      intro z hz hmem
      rw [(schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal_eq_lem_180 i] at hmem
      exact absurd (supp_mem_of_ideal_lem_8
        ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).schemesCurvesDef_78 i) _ z hmem) (h_step_hyp_29072 hz)
    have matrix_eq_zero_lem_168 : ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal (i + 1)).comap U.ι
        = ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal i).comap
            (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i) :=
      schemes_curves_eq_of_ideal_scheme_lem_484 _ U _ _ _
        ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).prop_fld_1732 i hilt) h_step_hyp_41356
    have hle : U ≤ (TopologicalSpace.Opens.map
        ((D.schemesCurvesDef_384 A).idealDef_10 i).base).obj V' := by
      rw [h_step_hyp_7584]
      intro z hz
      exact hz.1
    have h_step_hyp_23964 : ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal i).comap
          (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i)
        = (Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C', h_closed_hyp_108⟩ :
              TopologicalSpace.Closeds ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 i))).comap
            (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i) :=
      AlgebraicGeometry.Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_456
        ((D.schemesCurvesDef_384 A).idealDef_10 i) V' U hle _ _ h_step_hyp_35184
    have hLHS : (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C', h_closed_hyp_108⟩ :
            TopologicalSpace.Closeds ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 i))).comap
          (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i)
        = Scheme.IdealSheafData.vanishingIdeal
            (SchemesCurvesNs936.schemeDef_258 U.ι
              (⟨⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 (i + 1)).base '' C, h_subset_hyp_198⟩ :
                TopologicalSpace.Closeds ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 (i + 1)))) := by
      refine SchemesCurvesNs936.ideal_scheme_eq_lem_32
        (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i) _ _ ?_
      ext z
      have hcb : (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i).base z
          = ((D.schemesCurvesDef_384 A).idealDef_10 i).base (U.ι.base z) := rfl
      have hiff := SchemesCurvesNs560.schemes_curves_prop_of_supp_lem
        (D.schemesCurvesDef_384 A) hN i hi' C η h_step_hyp_41352 C' val_fld_128 (U.ι.base z) (h_mem_hyp_3358 z)
      constructor
      · intro hz
        have matrix_linear_eq_lem_13028 : U.ι.base z ∈ ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 (i + 1)).base '' C := hz
        have hz2 : ((D.schemesCurvesDef_384 A).idealDef_10 i).base (U.ι.base z)
            ∈ ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C' := hiff.mpr matrix_linear_eq_lem_13028
        have hz3 : (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i).base z
            ∈ ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C' := by
          rw [hcb]; exact hz2
        exact hz3
      · intro hz
        have matrix_linear_eq_lem_13028 : (U.ι ≫ (D.schemesCurvesDef_384 A).idealDef_10 i).base z
            ∈ ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C' := hz
        have hz2 : ((D.schemesCurvesDef_384 A).idealDef_10 i).base (U.ι.base z)
            ∈ ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C' := by
          rw [← hcb]; exact matrix_linear_eq_lem_13028
        exact hiff.mp hz2
    refine (schemes_curves_mem_of_ideal_scheme_lem_52 _ _ _).mpr ⟨U, hxU, ?_⟩
    exact matrix_eq_zero_lem_168.trans (h_step_hyp_23964.trans (hLHS.trans
      (SchemesCurvesNs936.ideal_scheme_eq_lem_38 U.ι
        (⟨⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 (i + 1)).base '' C, h_subset_hyp_198⟩ :
          TopologicalSpace.Closeds ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 (i + 1)))).symm))

private theorem schemes_curves_prop_of_scheme_lem_598
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (A : IdealSchemeStruct58.{u})
    (t : ℕ) (ht : t ≤ (D.schemesCurvesDef_384 A).mvpolyPolySuppDef)
    (h_step_hyp_12524 : AlgebraicGeometry.Smooth
      ((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 t ≫ schemeDef_80 k Y polynomial_rings_eq_lem_6492 D A t))
    (C : Set ↥((D.schemesCurvesDef_384 A).schemeDef_268 t))
    (hC : C ∈ irreducibleComponents ↥((D.schemesCurvesDef_384 A).schemeDef_268 t))
    (h_subset_hyp_198 : IsClosed (⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 t).base '' C)) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 t).base '' C, h_subset_hyp_198⟩ :
            TopologicalSpace.Closeds ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 t))).subschemeι ≫
        schemeDef_80 k Y polynomial_rings_eq_lem_6492 D A t) := by
  have := h_step_hyp_12524
  have h_step_hyp_34140 : (D.schemesCurvesDef_384 A).schemesCurvesDef_80 t = schemeDef_80 k Y polynomial_rings_eq_lem_6492 D A t := rfl
  have h_finite_hyp_4 : AlgebraicGeometry.LocallyOfFiniteType
      ((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 t ≫ schemeDef_80 k Y polynomial_rings_eq_lem_6492 D A t) := by
    have h1 := (D.schemesCurvesDef_384 A).schemes_curves_finite_lem_8 t ht
    rw [SchemesCurvesNs936.SchemesCurvesNs560.schemes_curves_eq_lem_1262, h_step_hyp_34140] at h1
    exact h1
  have hclopen : IsClopen C :=
    SchemesCurvesNs936.schemes_curves_prop_of_scheme_lem_198
      ((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 t ≫ schemeDef_80 k Y polynomial_rings_eq_lem_6492 D A t) C hC
  have hsub := SchemesCurvesNs936.ideal_scheme_prop_lem_8
      ((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 t ≫ schemeDef_80 k Y polynomial_rings_eq_lem_6492 D A t) C hclopen
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hclopen.isClosed⟩ :
          TopologicalSpace.Closeds ↥((D.schemesCurvesDef_384 A).schemeDef_268 t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.ideal_scheme_prop_lem _ _
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 t).base '' C, h_subset_hyp_198⟩ :
          TopologicalSpace.Closeds ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.ideal_scheme_prop_lem _ _
  have hrange :
      Set.range ⇑((Scheme.IdealSheafData.vanishingIdeal
            (⟨C, hclopen.isClosed⟩ :
              TopologicalSpace.Closeds
                ↥((D.schemesCurvesDef_384 A).schemeDef_268 t))).subschemeι ≫
          (D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 t).base
        = Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 t).base '' C, h_subset_hyp_198⟩ :
              TopologicalSpace.Closeds ↥((D.schemesCurvesDef_384 A).artinGaloisDef_40 t))).subschemeι.base := by
    rw [Scheme.Hom.schemes_curves_eq_of_scheme_lem_816, SchemesCurvesNs936.supp_eq_of_ideal_scheme_lem_44,
      SchemesCurvesNs936.supp_eq_of_ideal_scheme_lem_44,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨e, he⟩ := SchemesCurvesNs936.schemes_curves_eq_of_closed_scheme_lem_24 _ _ hrange
  exact schemes_curves_prop_of_scheme_lem_788 e _ _ _ _ he hsub

private theorem schemes_curves_prop_of_scheme_lem_456
    (hres : SchemesCurvesNs810.{u}) (hB : (schemesCurvesDef_550 hres).CoreArithmeticStruct52)
    (h_integral_hyp_2 : IdealSuppSchemeStruct4.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492)
    (t : ℕ) (ht : t < (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).mvpolyPolySuppDef)
    (h_step_hyp_12524 : AlgebraicGeometry.Smooth
      ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 t ≫
        schemeDef_80 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2) t))
    (polynomial_rings_eq_lem_148 : ∀ s, s ≤ t →
      ∀ y : ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 s),
      (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsMvpolyPolyLogHeightExistsPred s
        (((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 s).base y))
    (h_step_hyp_30268 : ∀ C₁ C₂ :
        Set ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 0),
      C₁ ∈ irreducibleComponents
        ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 0) →
      C₂ ∈ irreducibleComponents
        ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    (C : Set ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 t))
    (hC : C ∈ irreducibleComponents
      ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 t))
    (hfr : C ∉ (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSuppAbsIffPred2 t)
    (z : ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 t)) (hz : z ∈ C) :
    ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 t).base z ∉
      (((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).idealDef_184 t).support :
        Set ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).artinGaloisDef_40 t)) := by
  classical
  intro hmem
  have h_eq_hyp_2418 := (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).closed_prop_lem_32 t
  have h_subset_hyp_198 : IsClosed
      (⇑((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 t).base '' C) :=
    h_eq_hyp_2418.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hC)
  obtain ⟨η, hη⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
  have h_step_hyp_48690 := schemes_curves_prop_of_scheme_lem_462 D (schemesCurvesDef_532 hres h_integral_hyp_2) h_step_hyp_30268 t polynomial_rings_eq_lem_148
    (le_of_lt ht) C hC h_subset_hyp_198
  have h_eq_hyp_9404 := schemes_curves_prop_of_scheme_lem_598 D
    (schemesCurvesDef_532 hres h_integral_hyp_2) t (le_of_lt ht) h_step_hyp_12524 C hC h_subset_hyp_198
  have h_step_hyp_37210 : AlgebraicGeometry.Smooth
      (schemeDef_80 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2) t) := by
    rw [schemes_curves_eq_of_scheme_lem_1184]
    exact SchemesCurvesNs226.schemes_curves_prop_lem_1084
      (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2)) t (le_of_lt ht)
  have hspec := (SchemesCurvesNs706.core_arithmetic_le_lem_1882 (schemesCurvesDef_550 hres) hB
      (schemeSchemeDef_8 D.schemeDef_56)).cert
      (idealSchemeDef_102 k D.schemeDef_56 D.idealSchemeDef_48 (AlgebraicGeometry.Scheme.Hom.ker D.emb) [])
      (schemes_curves_prop_of_ideal_scheme_lem_298 k D.schemeDef_56 D.idealSchemeDef_48
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) D.val_fld_4150 [] D.val_fld_760)
      (le_of_eq (schemes_curves_eq_of_ideal_scheme_lem_430 k D.schemeDef_56 D.idealSchemeDef_48
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) []))
      t ht
  have h_eq_hyp_6184 : SchemesCurvesNs936.SchemesCurvesNs542
      ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).artinGaloisDef_40 t)
      (schemeDef_80 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2) t)
      ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2)).ideal t) 1
      (⋃ E ∈ (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2)).boundary t,
        (E.support :
          Set ↥((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2)).IsAbsEqPred4 t)))
      ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).idealDef_184 t) := hspec
  have hgen : IsGenericPoint
      (((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 t).base η)
      (⇑((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 t).base '' C) :=
    SchemesCurvesNs936.schemes_curves_prop_of_closed_lem h_eq_hyp_2418 hη
  have hirr : IsIrreducible
      (⇑((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 t).base '' C) :=
    hC.1.image _ h_eq_hyp_2418.continuous.continuousOn
  have h_step_hyp_39026 :
      (⇑((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 t).base '' C) ⊆
      ((((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2)).ideal t).support) :
        Set ↥((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2)).IsAbsEqPred4 t)) := by
    refine supp_subset_of_ideal_closed_lem irred_scheme_mem_lem _ _ _ h_subset_hyp_198 ?_
    intro x hx
    rw [ideal_scheme_eq_lem_12]
    exact h_step_hyp_48690 x hx
  have hnz : SchemesCurvesNs936.SchemesCurvesNs420
      ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2)).ideal t) :=
    schemes_curves_le_lem_90 (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2))
      D.val_fld_4150 t (le_of_lt ht)
  have hcomp : ∀ E ∈ irreducibleComponents
      ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).artinGaloisDef_40 t),
      ¬ E ⊆ (⇑((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 t).base '' C) := by
    intro E hE h_subset_hyp_258
    exact (SchemesCurvesNs936.supp_iff_of_ideal_scheme_lem _).1 hnz E hE (h_subset_hyp_258.trans h_step_hyp_39026)
  have hxi : ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 t).base η ∉
      ((((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).idealDef_184 t).support) :
        Set ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).artinGaloisDef_40 t)) :=
    (D.schemesCurvesDef_384
      (schemesCurvesDef_532 hres h_integral_hyp_2)).supp_prop_lem_8 t
      C hC hfr η hη
  have hdisj : Disjoint
      (⇑((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 t).base '' C)
      (⋃ E ∈ (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2)).boundary t,
        (E.support :
          Set ↥((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2)).IsAbsEqPred4 t))) := by
    rw [Set.disjoint_left]
    rintro a ⟨w, h_step_hyp_59352, rfl⟩ ha
    obtain ⟨E, hE, h_mem_hyp_4078⟩ := Set.mem_iUnion₂.mp ha
    exact schemes_curves_not_of_ideal_supp_lem_2 D (schemesCurvesDef_532 hres h_integral_hyp_2) t
      (le_of_lt ht) E hE _ h_mem_hyp_4078 (polynomial_rings_eq_lem_148 t le_rfl w)
  exact schemes_curves_prop_of_ideal_closed_lem_12
    (schemeDef_80 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2) t) h_step_hyp_37210
    ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2)).ideal t)
    ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).idealDef_184 t)
    (⋃ E ∈ (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2)).boundary t,
      (E.support :
        Set ↥((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2)).IsAbsEqPred4 t)))
    h_eq_hyp_6184
    (⇑((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 t).base '' C) h_subset_hyp_198 hirr
    (((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 t).base η)
    (((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 t).base z)
    hgen ⟨z, hz, rfl⟩ h_eq_hyp_9404 hcomp hxi hdisj h_step_hyp_48690 hmem

theorem schemes_curves_prop_of_scheme_lem_318
    (hres : SchemesCurvesNs810.{u}) (hB : (schemesCurvesDef_550 hres).CoreArithmeticStruct52)
    (h_integral_hyp_2 : IdealSuppSchemeStruct4.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth polynomial_rings_eq_lem_6492) (t : ℕ)
    (ht : t ≤ (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).mvpolyPolySuppDef)
    (y : ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 t)) :
    (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsMvpolyPolyLogHeightExistsPred t
      (((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 t).base y) := by
  classical
  have := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have hN := schemes_curves_le_lem_346 D (schemesCurvesDef_532 hres h_integral_hyp_2)
  have h_le_hyp_5208 : AlgebraicGeometry.Smooth
      ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 0 ≫
        (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemesCurvesDef_80 0) :=
    schemes_curves_prop_of_scheme_lem_738 (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)) polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_step_hyp_30268 : ∀ C₁ C₂ :
        Set ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 0),
      C₁ ∈ irreducibleComponents
        ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 0) →
      C₂ ∈ irreducibleComponents
        ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ C₂ h₁ h₂ coeff_ne_zero_of_val_lem
    exact SchemesCurvesNs936.schemes_curves_eq_lem_2506 k _ _ h_le_hyp_5208 C₁ h₁ C₂ h₂ coeff_ne_zero_of_val_lem
  have main : ∀ s : ℕ, s ≤ (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).mvpolyPolySuppDef →
      AlgebraicGeometry.Smooth
        ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 s ≫
          (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemesCurvesDef_80 s) ∧
      ∀ r, r ≤ s →
        ∀ w : ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 r),
        (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsMvpolyPolyLogHeightExistsPred r
          (((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 r).base w) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨h_le_hyp_5208, ?_⟩
      intro r hr w
      obtain rfl : r = 0 := Nat.le_zero.mp hr
      exact (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).supp_iff_lem_24 _
    | succ i ih =>
      intro hi
      have hi' : i < (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).mvpolyPolySuppDef :=
        Nat.lt_of_succ_le hi
      obtain ⟨h_step_hyp_16542, h_step_hyp_37224⟩ := ih (Nat.le_of_succ_le hi)
      have h_step_hyp_51102 : AlgebraicGeometry.Smooth
          ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 i ≫
            schemeDef_80 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2) i) := h_step_hyp_16542
      have h_step_hyp_50840 : ∀ w :
          ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 (i + 1)),
          (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsMvpolyPolyLogHeightExistsPred (i + 1)
            (((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 (i + 1)).base w) := by
        intro w
        have h_le_hyp_8244 : irreducibleComponent w ∈ irreducibleComponents
            ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 (i + 1)) :=
          irreducibleComponent_mem_irreducibleComponents w
        obtain ⟨η₁, hη₁⟩ :=
          QuasiSober.sober h_le_hyp_8244.1 (isClosed_of_mem_irreducibleComponents _ h_le_hyp_8244)
        obtain ⟨C', h_step_hyp_60758, val_fld_128, hfr⟩ :=
          (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemes_curves_mem_lem_230 hN i hi'
            (irreducibleComponent w) h_le_hyp_8244 η₁ hη₁
        have hcont : Continuous
            ⇑((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemesCurvesDef_570 i).base :=
          ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemesCurvesDef_570 i).base.hom.continuous
        have h_step_hyp_34262 : closure ({η₁} :
            Set ↥((D.schemesCurvesDef_384
              (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 (i + 1))) ⊆
            ⇑((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemesCurvesDef_570 i).base ⁻¹'
              closure ({((D.schemesCurvesDef_384
                  (schemesCurvesDef_532 hres h_integral_hyp_2)).schemesCurvesDef_570 i).base η₁} :
                Set ↥((D.schemesCurvesDef_384
                  (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 i)) := by
          refine closure_minimal ?_ (isClosed_closure.preimage hcont)
          intro v core_arithmetic_eq_lem_15176
          have hv' : v = η₁ := core_arithmetic_eq_lem_15176
          subst hv'
          exact subset_closure rfl
        have h_step_hyp_59352 : w ∈ closure ({η₁} :
            Set ↥((D.schemesCurvesDef_384
              (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 (i + 1))) := by
          rw [hη₁]; exact mem_irreducibleComponent
        have h_step_hyp_47528 : ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemesCurvesDef_570 i).base w
            ∈ C' := by
          have hmm := h_step_hyp_34262 h_step_hyp_59352
          rw [Set.mem_preimage, val_fld_128] at hmm
          exact hmm
        have h_eq_hyp_322 : ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 i).base
            (((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemesCurvesDef_570 i).base w)
            = ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).idealDef_10 i).base
                (((D.schemesCurvesDef_384
                  (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 (i + 1)).base w) := by
          have h : (((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemesCurvesDef_570 i) ≫
              ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 i)).base w
              = (((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 (i + 1)) ≫
                ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).idealDef_10 i)).base w := by
            rw [(D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemes_curves_eq_lem_3074 i]
          simpa using h
        refine ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).supp_iff_lem_76 i _).mpr
          ⟨?_, ?_⟩
        · rw [← h_eq_hyp_322]
          exact schemes_curves_prop_of_scheme_lem_456 hres hB h_integral_hyp_2 D i hi'
            h_step_hyp_51102 h_step_hyp_37224 h_step_hyp_30268 C' h_step_hyp_60758 hfr _ h_step_hyp_47528
        · rw [← h_eq_hyp_322]
          exact h_step_hyp_37224 i le_rfl _
      refine ⟨schemes_curves_prop_of_scheme_lem_752 (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)) hN i hi'
        h_step_hyp_16542 ?_, ?_⟩
      · intro w
        exact (((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).supp_iff_lem_76 i _).mp
          (h_step_hyp_50840 w)).1
      · intro r hr w
        rcases Nat.lt_or_ge r (i + 1) with hlt | IsSumExistsPred28
        · exact h_step_hyp_37224 r (Nat.lt_succ_iff.mp hlt) w
        · obtain rfl : r = i + 1 := le_antisymm hr IsSumExistsPred28
          exact h_step_hyp_50840 w
  exact (main t ht).2 t le_rfl y

theorem schemes_curves_prop_of_scheme_lem_878
    (hres : SchemesCurvesNs810.{u}) (hB : (schemesCurvesDef_550 hres).CoreArithmeticStruct52)
    (h_integral_hyp_2 : IdealSuppSchemeStruct4.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth polynomial_rings_eq_lem_6492) (t : ℕ)
    (ht : t ≤ (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).mvpolyPolySuppDef)
    (y : ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 t))
    (E : ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2)).IsAbsEqPred4 t).IdealSheafData)
    (hE : E ∈ (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2)).boundary t) :
    ((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSchemesCurvesLePred14 t).base y ∉
      (E.support :
        Set ↥((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2)).IsAbsEqPred4 t)) := by
  intro hx
  exact schemes_curves_not_of_ideal_supp_lem_2 D (schemesCurvesDef_532 hres h_integral_hyp_2) t ht E hE _ hx
    (schemes_curves_prop_of_scheme_lem_318 hres hB h_integral_hyp_2 D polynomial_rings_eq_of_mvpoly_poly_lem_560 t ht y)

end SchemesCurvesNs368

end SchemesCurvesNs936

end
