import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesFinite
import Reductions.SchemesCurves.IsOpenMapSchemesCurvesMem
import Reductions.SchemesCurves.SchemesCurvesNs368IdealScheme52
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542
import Reductions.CoreArithmetic.SchemesCurvesNs936SchemesCurvesNs706
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart80
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme102
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeStruct58
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1424
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs560
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs374
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs368

abbrev schemeSchemeDef_38 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (A : IdealSchemeStruct58.{u}) :
    SchemesCurvesNs226 D.idealSchemeDef_48 (AlgebraicGeometry.Scheme.Hom.ker D.emb) [] :=
  A k D.schemeDef_56 D.idealSchemeDef_48 (AlgebraicGeometry.Scheme.Hom.ker D.emb)
    D.val_fld_4150 [] D.val_fld_760

theorem schemes_curves_eq_of_scheme_lem_208 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (A : IdealSchemeStruct58.{u}) :
    (D.schemesCurvesDef_384 A).schemesCurvesDef_470 = (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).toSchemesCurvesNs174 :=
  D.schemes_curves_eq_lem_4060 A

structure SchemeStruct52 (V : idealSchemeDef_52.{u}) (A : IdealSchemeStruct58.{u}) : Prop where
  schemes_curves_prop_lem_696 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
      [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (i : ℕ),
      i ≤ (D.schemesCurvesDef_384 A).mvpolyPolySuppDef →
        TopologicalSpace.NoetherianSpace ↥((D.schemesCurvesDef_384 A).schemeDef_268 i)
  closed_prop_lem_32 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
      [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (i : ℕ),
      i ≤ (D.schemesCurvesDef_384 A).mvpolyPolySuppDef →
        Topology.IsClosedEmbedding ⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base
  scheme_fld_10 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
      [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (i : ℕ),
      i ≤ (D.schemesCurvesDef_384 A).mvpolyPolySuppDef →
      ∀ C ∈ irreducibleComponents ↥((D.schemesCurvesDef_384 A).schemeDef_268 i),
      ∀ ξ : ↥((D.schemesCurvesDef_384 A).schemeDef_268 i), IsGenericPoint ξ C →
      ∀ E ∈ (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).boundary i,
        ((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base ξ ∉
          (E.support : Set ↥((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).IsAbsEqPred4 i))
  scheme_fld_36 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
      [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (i : ℕ),
      i ≤ (D.schemesCurvesDef_384 A).mvpolyPolySuppDef →
      ∀ C ∈ irreducibleComponents ↥((D.schemesCurvesDef_384 A).schemeDef_268 i),
      ∀ ξ : ↥((D.schemesCurvesDef_384 A).schemeDef_268 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C),
        IsIdealSchemeIdealIffPred2 ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal i)
            (V ((D.schemesCurvesDef_384 A).artinGaloisDef_40 i)
              ⟨⇑((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base '' C, hC⟩)
            (((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base ξ) ∧
          idealIdealDef_62 ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D A).ideal i)
            (((D.schemesCurvesDef_384 A).IsSchemesCurvesLePred14 i).base ξ) = 1

theorem schemes_curves_prop_of_ideal_closed_lem_20
    {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i)]
    (I : (S.artinGaloisDef_40 i).IdealSheafData) (Mem : Set ↥(S.artinGaloisDef_40 i))
    (polynomial_rings_eq_lem_148 : Topology.IsClosedEmbedding ⇑(S.IsSchemesCurvesLePred14 i).base)
    (hmem : ∀ C ∈ irreducibleComponents ↥(S.schemeDef_268 i),
      ∀ ξ : ↥(S.schemeDef_268 i), IsGenericPoint ξ C → ((S.IsSchemesCurvesLePred14 i).base ξ) ∉ Mem)
    (h_step_hyp_48690 : ∀ C ∈ irreducibleComponents ↥(S.schemeDef_268 i),
      ∀ ξ : ↥(S.schemeDef_268 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑(S.IsSchemesCurvesLePred14 i).base '' C),
        IsIdealSchemeIdealIffPred2 I (V (S.artinGaloisDef_40 i) ⟨⇑(S.IsSchemesCurvesLePred14 i).base '' C, hC⟩) ((S.IsSchemesCurvesLePred14 i).base ξ) ∧
          idealIdealDef_62 I ((S.IsSchemesCurvesLePred14 i).base ξ) = 1)
    (h_eq_hyp_6184 : ∃ q : S.artinGaloisDef_40 i ⟶ Spec (CommRingCat.of k),
      SchemesCurvesNs542 (S.artinGaloisDef_40 i) q I 1 Mem (S.idealDef_184 i))
    {C₁ C₂ : Set ↥(S.schemeDef_268 i)}
    (h₁ : C₁ ∈ S.IsSuppAbsIffPred2 i)
    (h₂ : C₂ ∈ irreducibleComponents ↥(S.schemeDef_268 i))
    (h₂' : C₂ ∉ S.IsSuppAbsIffPred2 i) :
    Disjoint C₁ C₂ := by
  obtain ⟨q, hq⟩ := h_eq_hyp_6184
  have hiso := schemes_curves_prop_of_ideal_scheme_lem_492 (V := V) hV hq
  have h_eq_hyp_3722 := ((S.supp_iff_lem_74 i C₁).1 h₁).1
  have h_eq_hyp_2924 := ((S.supp_iff_lem_74 i C₁).1 h₁).2
  have h_closed_hyp_6 : IsClosed C₁ := isClosed_of_mem_irreducibleComponents _ h_eq_hyp_3722
  have h_closed_hyp_18 : IsClosed C₂ := isClosed_of_mem_irreducibleComponents _ h₂
  obtain ⟨ξ₁, h_step_hyp_42484⟩ := QuasiSober.sober h_eq_hyp_3722.1 h_closed_hyp_6
  obtain ⟨ξ₂, h_step_hyp_55156⟩ := QuasiSober.sober h₂.1 h_closed_hyp_18
  have h_le_hyp_7180 : IsClosed (⇑(S.IsSchemesCurvesLePred14 i).base '' C₁) := polynomial_rings_eq_lem_148.isClosedMap _ h_closed_hyp_6
  have h_closed_hyp_36 : IsClosed (⇑(S.IsSchemesCurvesLePred14 i).base '' C₂) := polynomial_rings_eq_lem_148.isClosedMap _ h_closed_hyp_18
  have h_irred_hyp_90 : IsIrreducible (⇑(S.IsSchemesCurvesLePred14 i).base '' C₁) :=
    h_eq_hyp_3722.1.image _ polynomial_rings_eq_lem_148.continuous.continuousOn
  have h_irred_hyp_54 : IsIrreducible (⇑(S.IsSchemesCurvesLePred14 i).base '' C₂) :=
    h₂.1.image _ polynomial_rings_eq_lem_148.continuous.continuousOn
  have hg1 : IsGenericPoint ((S.IsSchemesCurvesLePred14 i).base ξ₁) (⇑(S.IsSchemesCurvesLePred14 i).base '' C₁) :=
    schemes_curves_prop_of_closed_lem polynomial_rings_eq_lem_148 h_step_hyp_42484
  have hg2 : IsGenericPoint ((S.IsSchemesCurvesLePred14 i).base ξ₂) (⇑(S.IsSchemesCurvesLePred14 i).base '' C₂) :=
    schemes_curves_prop_of_closed_lem polynomial_rings_eq_lem_148 h_step_hyp_55156
  obtain ⟨h_step_hyp_4204, h_step_hyp_4112⟩ := h_step_hyp_48690 C₁ h_eq_hyp_3722 ξ₁ h_step_hyp_42484 h_le_hyp_7180
  obtain ⟨h_le_hyp_7158, h_eq_hyp_3662⟩ := h_step_hyp_48690 C₂ h₂ ξ₂ h_step_hyp_55156 h_closed_hyp_36
  have h_step_hyp_46266 :
      ((S.IsSchemesCurvesLePred14 i).base ξ₂) ∉ ((S.idealDef_184 i).support : Set ↥(S.artinGaloisDef_40 i)) := by
    intro h_mem_hyp_668
    apply h₂'
    rw [S.supp_iff_lem_74 i C₂]
    exact ⟨h₂, (hg2.mem_closed_set_iff
      (hV.isClosed_support (S.artinGaloisDef_40 i) (S.idealDef_184 i))).mp h_mem_hyp_668⟩
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact hiso
    ⟨⇑(S.IsSchemesCurvesLePred14 i).base '' C₁, ⇑(S.IsSchemesCurvesLePred14 i).base '' C₂,
      (S.IsSchemesCurvesLePred14 i).base ξ₁, (S.IsSchemesCurvesLePred14 i).base ξ₂, (S.IsSchemesCurvesLePred14 i).base x,
      h_le_hyp_7180, h_closed_hyp_36, h_irred_hyp_90, h_irred_hyp_54, hg1, hg2, ⟨x, hx1, rfl⟩, ⟨x, hx2, rfl⟩⟩
    rfl h_eq_hyp_2924 h_step_hyp_46266 (hmem C₁ h_eq_hyp_3722 ξ₁ h_step_hyp_42484) (hmem C₂ h₂ ξ₂ h_step_hyp_55156) h_step_hyp_4204 h_step_hyp_4112
    ((supp_iff_of_ideal_lem_12 I ((S.IsSchemesCurvesLePred14 i).base ξ₂)).1 (le_of_eq h_eq_hyp_3662.symm))

theorem schemes_curves_prop_of_ideal_closed_lem_44
    {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    {polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    (S : SchemesCurvesNs560 k Y polynomial_rings_eq_lem_6492) (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.schemeDef_268 i)]
    (I : (S.artinGaloisDef_40 i).IdealSheafData) (Mem : Set ↥(S.artinGaloisDef_40 i))
    (polynomial_rings_eq_lem_148 : Topology.IsClosedEmbedding ⇑(S.IsSchemesCurvesLePred14 i).base)
    (hmem : ∀ C ∈ irreducibleComponents ↥(S.schemeDef_268 i),
      ∀ ξ : ↥(S.schemeDef_268 i), IsGenericPoint ξ C → ((S.IsSchemesCurvesLePred14 i).base ξ) ∉ Mem)
    (h_step_hyp_48690 : ∀ C ∈ irreducibleComponents ↥(S.schemeDef_268 i),
      ∀ ξ : ↥(S.schemeDef_268 i), IsGenericPoint ξ C →
      ∀ hC : IsClosed (⇑(S.IsSchemesCurvesLePred14 i).base '' C),
        IsIdealSchemeIdealIffPred2 I (V (S.artinGaloisDef_40 i) ⟨⇑(S.IsSchemesCurvesLePred14 i).base '' C, hC⟩) ((S.IsSchemesCurvesLePred14 i).base ξ) ∧
          idealIdealDef_62 I ((S.IsSchemesCurvesLePred14 i).base ξ) = 1)
    (h_eq_hyp_6184 : ∃ q : S.artinGaloisDef_40 i ⟶ Spec (CommRingCat.of k),
      SchemesCurvesNs542 (S.artinGaloisDef_40 i) q I 1 Mem (S.idealDef_184 i)) :
    IsOpen (S.schemesCurvesDef_544 i) := by
  rw [SchemesCurvesNs560.closed_eq_lem_30]
  exact schemes_curves_prop_of_disjoint_lem _
    (fun C₁ hC₁ C₂ hC₂ h_eq_hyp_5486 =>
      schemes_curves_prop_of_ideal_closed_lem_20 hV S i I Mem polynomial_rings_eq_lem_148 hmem h_step_hyp_48690 h_eq_hyp_6184 hC₁ hC₂ h_eq_hyp_5486)

theorem schemes_curves_prop_of_scheme_lem_54
    {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    (hres : SchemesCurvesNs810.{u}) (hB : (schemesCurvesDef_550 hres).CoreArithmeticStruct52)
    (h_integral_hyp_2 : IdealSuppSchemeStruct4.{u})
    (hind : SchemeStruct52 V (schemesCurvesDef_532 hres h_integral_hyp_2))
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) (i : ℕ)
    (hi : i < (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).mvpolyPolySuppDef)
    {C₁ C₂ : Set ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 i)}
    (h₁ : C₁ ∈ (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSuppAbsIffPred2 i)
    (h₂ : C₂ ∈ irreducibleComponents
      ↥((D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).schemeDef_268 i))
    (h₂' : C₂ ∉ (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)).IsSuppAbsIffPred2 i) :
    Disjoint C₁ C₂ := by
  have := hind.schemes_curves_prop_lem_696 k Y polynomial_rings_eq_lem_6492 D i (le_of_lt hi)
  have hspec := (SchemesCurvesNs706.core_arithmetic_le_lem_1882 (schemesCurvesDef_550 hres) hB
      (schemeSchemeDef_8 D.schemeDef_56)).cert
      (idealSchemeDef_102 k D.schemeDef_56 D.idealSchemeDef_48 (AlgebraicGeometry.Scheme.Hom.ker D.emb) [])
      (schemes_curves_prop_of_ideal_scheme_lem_298 k D.schemeDef_56 D.idealSchemeDef_48
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) D.val_fld_4150 [] D.val_fld_760)
      (le_of_eq (schemes_curves_eq_of_ideal_scheme_lem_430 k D.schemeDef_56 D.idealSchemeDef_48
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) []))
      i hi
  refine schemes_curves_prop_of_ideal_closed_lem_20 hV
    (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)) i
    ((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2)).ideal i)
    (⋃ E ∈ (schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2)).boundary i,
      (E.support : Set ↥((schemeSchemeDef_38 k Y polynomial_rings_eq_lem_6492 D (schemesCurvesDef_532 hres h_integral_hyp_2)).IsAbsEqPred4 i)))
    (hind.closed_prop_lem_32 k Y polynomial_rings_eq_lem_6492 D i (le_of_lt hi)) ?_ ?_ ⟨_, hspec⟩ h₁ h₂ h₂'
  · intro C hC ξ hξ hx
    obtain ⟨E, hE, hxE⟩ := Set.mem_iUnion₂.mp hx
    exact hind.scheme_fld_10 k Y polynomial_rings_eq_lem_6492 D i (le_of_lt hi) C hC ξ hξ E hE hxE
  · exact hind.scheme_fld_36 k Y polynomial_rings_eq_lem_6492 D i (le_of_lt hi)

theorem schemes_curves_prop_of_scheme_lem_640
    {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    (hres : SchemesCurvesNs810.{u}) (hB : (schemesCurvesDef_550 hres).CoreArithmeticStruct52)
    (h_integral_hyp_2 : IdealSuppSchemeStruct4.{u})
    (hind : SchemeStruct52 V (schemesCurvesDef_532 hres h_integral_hyp_2))
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType polynomial_rings_eq_lem_6492]
    [AlgebraicGeometry.QuasiCompact polynomial_rings_eq_lem_6492] (D : SchemesCurvesNs736 k Y polynomial_rings_eq_lem_6492) :
    SchemesCurvesNs560.IsSchemePropPred26 (D.schemesCurvesDef_384 (schemesCurvesDef_532 hres h_integral_hyp_2)) := by
  intro i hi
  have := hind.schemes_curves_prop_lem_696 k Y polynomial_rings_eq_lem_6492 D i (le_of_lt hi)
  rw [SchemesCurvesNs560.closed_eq_lem_30]
  exact schemes_curves_prop_of_disjoint_lem _
    (fun C₁ hC₁ C₂ hC₂ h_eq_hyp_5486 =>
      schemes_curves_prop_of_scheme_lem_54 hV hres hB h_integral_hyp_2 hind k Y polynomial_rings_eq_lem_6492 D i hi hC₁ hC₂ h_eq_hyp_5486)

theorem schemes_curves_prop_lem_1018
    {V : idealSchemeDef_52.{u}} (hV : IdealSchemeStruct22 V)
    (hres : SchemesCurvesNs810.{u}) (hB : (schemesCurvesDef_550 hres).CoreArithmeticStruct52)
    (h_integral_hyp_2 : IdealSuppSchemeStruct4.{u})
    (hind : SchemeStruct52 V (schemesCurvesDef_532 hres h_integral_hyp_2)) :
    SchemeStruct18 (schemesCurvesDef_532 hres h_integral_hyp_2) := by
  intro k _ _ Y polynomial_rings_eq_lem_6492 _ _ _ _ D
  exact schemes_curves_prop_of_scheme_lem_640 hV hres hB h_integral_hyp_2 hind k Y polynomial_rings_eq_lem_6492 D

end SchemesCurvesNs368

end SchemesCurvesNs936

end
