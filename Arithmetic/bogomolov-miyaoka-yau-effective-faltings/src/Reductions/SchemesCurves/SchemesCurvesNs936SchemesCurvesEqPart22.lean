import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936Surj8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart73
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart6
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

theorem schemes_curves_eq_of_ideal_scheme_lem_438 {X : Scheme.{u}} (I J : X.IdealSheafData) (U : X.Opens) :
    idealSchemeIdealDef_4 (I * J) U = idealSchemeIdealDef_4 I U * idealSchemeIdealDef_4 J U :=
  Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502 I J U.ι

private theorem schemes_curves_eq_of_scheme_lem_986 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : SchemesCurvesNs632 p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U) :
    (π.resLE U V hV ≫ c.map) ≫ schemesCurvesDef_378 k m = V.ι ≫ (π ≫ p) := by
  have h1 : π.resLE U V hV ≫ U.ι = V.ι ≫ π := by simp
  rw [Category.assoc, c.val_fld_5964, ← Category.assoc, h1, Category.assoc]

private theorem schemes_curves_prop_of_scheme_lem_672 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : SchemesCurvesNs632 p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) :
    AlgebraicGeometry.Etale (π.resLE U V hV ≫ c.map) := by
  have := he
  have := c.val_fld_5402
  infer_instance

def SchemesCurvesNs632.schemeDef_44 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : SchemesCurvesNs632 p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) : SchemesCurvesNs632 (π ≫ p) V m where
  map := π.resLE U V hV ≫ c.map
  val_fld_5964 := schemes_curves_eq_of_scheme_lem_986 p π c V hV
  val_fld_5402 := schemes_curves_prop_of_scheme_lem_672 p π c V hV he

theorem SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_946 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : SchemesCurvesNs632 p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) :
    (SchemesCurvesNs632.schemeDef_44 p π c V hV he).map = π.resLE U V hV ≫ c.map := rfl

theorem SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_30 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : SchemesCurvesNs632 p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) (S : Finset (Fin m)) :
    (SchemesCurvesNs632.schemeDef_44 p π c V hV he).mvpolyPolyIdealDef_54 S =
      (c.mvpolyPolyIdealDef_54 S).comap (π.resLE U V hV) := by
  rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_946,
    Scheme.IdealSheafData.comap_comp]

theorem schemes_curves_prop_of_ideal_disjoint_lem_4 {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (A B : X.IdealSheafData) (hA : IsIdealSchemePropPred2 p A) (hB : IsIdealSchemePropPred2 p B)
    (hAB : Disjoint (A.support : Set X) (B.support : Set X)) :
    IsIdealSchemePropPred2 p (A * B) := by
  refine schemes_curves_prop_of_ideal_lem_132 (p := p) (A * B) ?_
  intro x
  by_cases hxA : x ∈ A.support
  · have hxB : x ∉ B.support := fun h => Set.disjoint_left.mp hAB hxA h
    obtain ⟨U, m, c, j, hxU, hAU⟩ :=
      schemes_curves_exists_of_ideal_supp_lem_2 p A hA x hxA
    refine ⟨U ⊓ B.support.compl, ⟨hxU, hxB⟩, m, c.core_arithmetic_prop_of_inj_lem inf_le_left, Or.inr ⟨j, ?_⟩⟩
    have h_ne_hyp_104 : idealSchemeIdealDef_4 B (U ⊓ B.support.compl) = ⊤ := by
      refine (supp_mem_of_ideal_scheme_lem_16 ..).mpr ?_
      intro y hy
      exact hy.2
    have hc := schemes_curves_eq_of_ideal_lem_314 (U := U) (V := U ⊓ B.support.compl)
      inf_le_left c A {j} hAU
    rw [schemes_curves_eq_of_ideal_scheme_lem_438, h_ne_hyp_104, Scheme.IdealSheafData.mul_top, hc]
  · by_cases hxB : x ∈ B.support
    · obtain ⟨U, m, c, j, hxU, h_supp_subset_hyp_34⟩ :=
        schemes_curves_exists_of_ideal_supp_lem_2 p B hB x hxB
      refine ⟨U ⊓ A.support.compl, ⟨hxU, hxA⟩, m, c.core_arithmetic_prop_of_inj_lem inf_le_left, Or.inr ⟨j, ?_⟩⟩
      have h_ne_hyp_24 : idealSchemeIdealDef_4 A (U ⊓ A.support.compl) = ⊤ := by
        refine (supp_mem_of_ideal_scheme_lem_16 ..).mpr ?_
        intro y hy
        exact hy.2
      have hc := schemes_curves_eq_of_ideal_lem_314 (U := U) (V := U ⊓ A.support.compl)
        inf_le_left c B {j} h_supp_subset_hyp_34
      rw [schemes_curves_eq_of_ideal_scheme_lem_438, h_ne_hyp_24, Scheme.IdealSheafData.top_mul, hc]
    · obtain ⟨U, m, hxU, hUW, -, ⟨c⟩⟩ :=
        schemes_curves_exists_of_scheme_lem_24 p x (A.support.compl ⊓ B.support.compl) ⟨hxA, hxB⟩
      refine ⟨U, hxU, m, c, Or.inl ?_⟩
      have h_step_hyp_52680 : idealSchemeIdealDef_4 A (A.support.compl ⊓ B.support.compl) = ⊤ := by
        refine (supp_mem_of_ideal_scheme_lem_16 ..).mpr ?_
        intro y hy
        exact hy.1
      have h_step_hyp_35374 : idealSchemeIdealDef_4 B (A.support.compl ⊓ B.support.compl) = ⊤ := by
        refine (supp_mem_of_ideal_scheme_lem_16 ..).mpr ?_
        intro y hy
        exact hy.2
      have h_ne_hyp_24 : idealSchemeIdealDef_4 A U = ⊤ := schemes_curves_eq_of_ideal_scheme_lem_806 A hUW h_step_hyp_52680
      have h_ne_hyp_104 : idealSchemeIdealDef_4 B U = ⊤ := schemes_curves_eq_of_ideal_scheme_lem_806 B hUW h_step_hyp_35374
      rw [schemes_curves_eq_of_ideal_scheme_lem_438, h_ne_hyp_24, h_ne_hyp_104, Scheme.IdealSheafData.mul_top]

private theorem schemes_curves_eq_of_ideal_supp_lem_34 {X X' : Scheme.{u}} (π : X' ⟶ X)
    (B : X.IdealSheafData) (V : X'.Opens) (hV : ∀ y : X', y ∈ V → π.base y ∉ B.support) :
    idealSchemeIdealDef_4 (B.comap π) V = ⊤ := by
  have hcc : B.comap (V.ι ≫ π) = (B.comap π).comap V.ι := by
    rw [Scheme.IdealSheafData.comap_comp]
  have htop : B.comap (V.ι ≫ π) = ⊤ := by
    refine schemes_curves_eq_of_ideal_supp_lem_40 (V.ι ≫ π) B ?_
    intro y
    have hy : V.ι.base y ∈ Set.range V.ι.base := Set.mem_range_self y
    rw [Scheme.Opens.range_ι] at hy
    have h2 : π.base (V.ι.base y) ∉ B.support := hV _ hy
    simpa using h2
  rw [schemes_curves_eq_of_ideal_scheme_lem_962, ← hcc]
  exact htop

theorem schemes_curves_prop_of_ideal_disjoint_lem_2 {X X' : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X' ⟶ X) [AlgebraicGeometry.Smooth (π ≫ p)] (Z B : X.IdealSheafData)
    (hπ : SchemesCurvesNs742 π Z) (hB : IsIdealSchemePropPred2 p B)
    (h_disjoint_hyp_40 : Disjoint (Z.support : Set X) (B.support : Set X)) :
    IsIdealSchemePropPred2 (π ≫ p) (B.comap π) := by
  refine schemes_curves_prop_of_ideal_lem_132 (B.comap π) ?_
  intro x'
  by_cases hx : π.base x' ∈ B.support
  · obtain ⟨U, m, c, j, hxU, h_supp_subset_hyp_34⟩ :=
      schemes_curves_exists_of_ideal_supp_lem_2 p B hB (π.base x') hx
    have h_step_hyp_54742 : π.base x' ∉ Z.support := fun IsConvexMeasureExistsPred82 => (Set.disjoint_left.mp h_disjoint_hyp_40 IsConvexMeasureExistsPred82) hx
    have h_le_hyp_9018 : (U ⊓ Z.support.compl : X.Opens) ≤ U := inf_le_left
    have h_step_hyp_32476 : ∀ y : X, y ∈ (U ⊓ Z.support.compl : X.Opens) → y ∉ Z.support :=
      fun y hy => hy.2
    have hiso : IsIso (π ∣_ (U ⊓ Z.support.compl : X.Opens)) :=
      schemes_curves_dvd_of_ideal_supp_lem hπ (U ⊓ Z.support.compl : X.Opens) h_step_hyp_32476
    have h_step_hyp_52338 : IsIso (π.resLE (U ⊓ Z.support.compl : X.Opens)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl) := by
      rw [Scheme.Hom.resLE_eq_morphismRestrict]
      exact hiso
    have he : AlgebraicGeometry.Etale (π.resLE (U ⊓ Z.support.compl : X.Opens)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl) := inferInstance
    have hxV : x' ∈ (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) := ⟨hxU, h_step_hyp_54742⟩
    refine ⟨π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens), hxV, m,
      SchemesCurvesNs632.schemeDef_44 p π (c.core_arithmetic_prop_of_inj_lem h_le_hyp_9018)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl he, Or.inr ⟨j, ?_⟩⟩
    rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_30,
      schemes_curves_eq_of_ideal_scheme_lem_1102 π B (U ⊓ Z.support.compl : X.Opens)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl,
      schemes_curves_eq_of_ideal_lem_314 h_le_hyp_9018 c B {j} h_supp_subset_hyp_34]
  · obtain ⟨U, m, hxU, hUW, -, ⟨c⟩⟩ :=
      schemes_curves_exists_of_scheme_lem_24 (π ≫ p) x' (π ⁻¹ᵁ B.support.compl) hx
    refine ⟨U, hxU, m, c, Or.inl ?_⟩
    refine schemes_curves_eq_of_ideal_supp_lem_34 π B U ?_
    intro y hy
    have hy' : y ∈ π ⁻¹ᵁ B.support.compl := hUW hy
    exact hy'

theorem schemes_curves_eq_of_ideal_disjoint_lem {X X' : Scheme.{u}} [IsLocallyNoetherian X']
    (π : X' ⟶ X) (Z A B : X.IdealSheafData)
    (h_step_hyp_11636 : Disjoint (B.support : Set X) (Z.support : Set X)) :
    idealIdealSchemeDef_4 π Z (A * B) = idealIdealSchemeDef_4 π Z A * B.comap π := by
  have h_step_hyp_25622 : QuasiCompact (schemeIdealSchemeDef_16 π Z (A * B)) :=
    SchemesCurvesNs936.schemes_curves_prop_of_ideal_scheme_lem_256 π Z (A * B)
  have h_mem_hyp_18 : QuasiCompact (schemeIdealSchemeDef_16 π Z A) :=
    SchemesCurvesNs936.schemes_curves_prop_of_ideal_scheme_lem_256 π Z A
  refine schemes_curves_eq_of_ideal_scheme_lem_168 _ _ ?_
  intro x
  by_cases hx : π.base x ∈ Z.support
  · have hxB : π.base x ∉ B.support := fun hB => (Set.disjoint_left.mp h_step_hyp_11636 hB) hx
    refine ⟨π ⁻¹ᵁ B.support.compl, ?_, ?_⟩
    · exact hxB
    · have h_step_hyp_35314 : ∀ y : X', y ∈ π ⁻¹ᵁ B.support.compl → π.base y ∉ B.support := by
        intro y hy
        exact hy
      have h_ne_hyp_104 : idealSchemeIdealDef_4 (B.comap π) (π ⁻¹ᵁ B.support.compl) = ⊤ :=
        schemes_curves_eq_of_ideal_supp_lem_34 π B _ h_step_hyp_35314
      have h_step_hyp_58168 : B.comap ((π ⁻¹ᵁ B.support.compl).ι ≫ π) = ⊤ := by
        rw [Scheme.IdealSheafData.comap_comp]
        exact h_ne_hyp_104
      have hD : (A * B).comap ((π ⁻¹ᵁ B.support.compl).ι ≫ π)
          = A.comap ((π ⁻¹ᵁ B.support.compl).ι ≫ π) := by
        rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, h_step_hyp_58168, Scheme.IdealSheafData.mul_top]
      rw [schemes_curves_eq_of_ideal_scheme_lem_438, h_ne_hyp_104, Scheme.IdealSheafData.mul_top,
        schemes_curves_eq_of_ideal_scheme_lem_514 π Z (A * B) (π ⁻¹ᵁ B.support.compl),
        schemes_curves_eq_of_ideal_scheme_lem_514 π Z A (π ⁻¹ᵁ B.support.compl)]
      exact schemes_curves_eq_of_ideal_scheme_lem_256 _ _ Z (A * B) Z A rfl hD
  · refine ⟨π ⁻¹ᵁ Z.support.compl, ?_, ?_⟩
    · exact hx
    · have h_step_hyp_35314 : ∀ y : X', y ∈ π ⁻¹ᵁ Z.support.compl → π.base y ∉ Z.support := by
        intro y hy
        exact hy
      rw [schemes_curves_eq_of_ideal_supp_lem π Z (A * B) _ h_step_hyp_35314,
        Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, schemes_curves_eq_of_ideal_scheme_lem_438, schemes_curves_eq_of_ideal_scheme_lem_438,
        schemes_curves_eq_of_ideal_supp_lem π Z A _ h_step_hyp_35314]

end SchemesCurvesNs936

end
