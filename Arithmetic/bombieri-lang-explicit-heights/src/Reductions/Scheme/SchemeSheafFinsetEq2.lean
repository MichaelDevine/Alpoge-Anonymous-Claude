import Mathlib
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafIdeal16
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafSubmoduleSurjective
import Reductions.Scheme.SchemeSheafListEq21
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationMem
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

theorem eq_of_scheme_sheaf_lem_149 {X : Scheme.{u}} (I J : X.IdealSheafData) (U : X.Opens) :
    schemeSheafComapDef_13 (I * J) U = schemeSheafComapDef_13 I U * schemeSheafComapDef_13 J U :=
  Scheme.IdealSheafData.aux_sym_10190 I J U.ι

private theorem eq_of_scheme_lem_444 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : AuxNs4495 p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U) :
    (π.resLE U V hV ≫ c.map) ≫ schemeDef_107 k m = V.ι ≫ (π ≫ p) := by
  have h1 : π.resLE U V hV ≫ U.ι = V.ι ≫ π := by simp
  rw [Category.assoc, c.fld_2632, ← Category.assoc, h1, Category.assoc]

private theorem of_scheme_lem_403 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : AuxNs4495 p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) :
    AlgebraicGeometry.Etale (π.resLE U V hV ≫ c.map) := by
  have := he
  have := c.fld_2378
  infer_instance

def AuxNs4495.aux_decl_549 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : AuxNs4495 p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) : AuxNs4495 (π ≫ p) V m where
  map := π.resLE U V hV ≫ c.map
  fld_2632 := eq_of_scheme_lem_444 p π c V hV
  fld_2378 := of_scheme_lem_403 p π c V hV he

theorem AuxNs4495.eq_of_scheme_lem_425 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : AuxNs4495 p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) :
    (AuxNs4495.aux_decl_549 p π c V hV he).map = π.resLE U V hV ≫ c.map := rfl

theorem AuxNs4495.comap_of_scheme_finset_lem {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : AuxNs4495 p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) (S : Finset (Fin m)) :
    (AuxNs4495.aux_decl_549 p π c V hV he).finsetDef_119 S =
      (c.finsetDef_119 S).comap (π.resLE U V hV) := by
  rw [AuxNs4495.comap_eq_of_scheme_finset_lem_2, AuxNs4495.comap_eq_of_scheme_finset_lem_2, AuxNs4495.eq_of_scheme_lem_425,
    Scheme.IdealSheafData.comap_comp]

theorem of_scheme_sheaf_lem_61 {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (A B : X.IdealSheafData) (hA : schemeSheafDef_14 p A) (hB : schemeSheafDef_14 p B)
    (hAB : Disjoint (A.support : Set X) (B.support : Set X)) :
    schemeSheafDef_14 p (A * B) := by
  refine of_sheaf_lem_19 (p := p) (A * B) ?_
  intro x
  by_cases hxA : x ∈ A.support
  · have hxB : x ∉ B.support := fun h => Set.disjoint_left.mp hAB hxA h
    obtain ⟨U, m, c, j, hxU, hAU⟩ :=
      finset_eq_of_scheme_sheaf_lem p A hA x hxA
    refine ⟨U ⊓ B.support.compl, ⟨hxU, hxB⟩, m, c.aux_decl_105 inf_le_left, Or.inr ⟨j, ?_⟩⟩
    have h_step_12852 : schemeSheafComapDef_13 B (U ⊓ B.support.compl) = ⊤ := by
      refine (iff_of_scheme_sheaf_lem_37 ..).mpr ?_
      intro y hy
      exact hy.2
    have hc := eq_of_sheaf_finset_lem_3 (U := U) (V := U ⊓ B.support.compl)
      inf_le_left c A {j} hAU
    rw [eq_of_scheme_sheaf_lem_149, h_step_12852, Scheme.IdealSheafData.mul_top, hc]
  · by_cases hxB : x ∈ B.support
    · obtain ⟨U, m, c, j, hxU, h_step_49234⟩ :=
        finset_eq_of_scheme_sheaf_lem p B hB x hxB
      refine ⟨U ⊓ A.support.compl, ⟨hxU, hxA⟩, m, c.aux_decl_105 inf_le_left, Or.inr ⟨j, ?_⟩⟩
      have h_step_3440 : schemeSheafComapDef_13 A (U ⊓ A.support.compl) = ⊤ := by
        refine (iff_of_scheme_sheaf_lem_37 ..).mpr ?_
        intro y hy
        exact hy.2
      have hc := eq_of_sheaf_finset_lem_3 (U := U) (V := U ⊓ A.support.compl)
        inf_le_left c B {j} h_step_49234
      rw [eq_of_scheme_sheaf_lem_149, h_step_3440, Scheme.IdealSheafData.top_mul, hc]
    · obtain ⟨U, m, hxU, hUW, -, ⟨c⟩⟩ :=
        le_of_scheme_lem_46 p x (A.support.compl ⊓ B.support.compl) ⟨hxA, hxB⟩
      refine ⟨U, hxU, m, c, Or.inl ?_⟩
      have h_step_46644 : schemeSheafComapDef_13 A (A.support.compl ⊓ B.support.compl) = ⊤ := by
        refine (iff_of_scheme_sheaf_lem_37 ..).mpr ?_
        intro y hy
        exact hy.1
      have h_step_31183 : schemeSheafComapDef_13 B (A.support.compl ⊓ B.support.compl) = ⊤ := by
        refine (iff_of_scheme_sheaf_lem_37 ..).mpr ?_
        intro y hy
        exact hy.2
      have h_step_3440 : schemeSheafComapDef_13 A U = ⊤ := eq_of_scheme_sheaf_lem_278 A hUW h_step_46644
      have h_step_12852 : schemeSheafComapDef_13 B U = ⊤ := eq_of_scheme_sheaf_lem_278 B hUW h_step_31183
      rw [eq_of_scheme_sheaf_lem_149, h_step_3440, h_step_12852, Scheme.IdealSheafData.mul_top]

private theorem comap_eq_of_scheme_sheaf_lem_156 {X X' : Scheme.{u}} (π : X' ⟶ X)
    (B : X.IdealSheafData) (V : X'.Opens) (hV : ∀ y : X', y ∈ V → π.base y ∉ B.support) :
    schemeSheafComapDef_13 (B.comap π) V = ⊤ := by
  have hcc : B.comap (V.ι ≫ π) = (B.comap π).comap V.ι := by
    rw [Scheme.IdealSheafData.comap_comp]
  have htop : B.comap (V.ι ≫ π) = ⊤ := by
    refine comap_eq_of_scheme_sheaf_lem_177 (V.ι ≫ π) B ?_
    intro y
    have hy : V.ι.base y ∈ Set.range V.ι.base := Set.mem_range_self y
    rw [Scheme.Opens.range_ι] at hy
    have h2 : π.base (V.ι.base y) ∉ B.support := hV _ hy
    simpa using h2
  rw [comap_eq_of_scheme_sheaf_lem_196, ← hcc]
  exact htop

theorem comap_of_scheme_sheaf_lem_17 {X X' : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X' ⟶ X) [AlgebraicGeometry.Smooth (π ≫ p)] (Z B : X.IdealSheafData)
    (hπ : AuxNs5124 π Z) (hB : schemeSheafDef_14 p B)
    (h_step_50309 : Disjoint (Z.support : Set X) (B.support : Set X)) :
    schemeSheafDef_14 (π ≫ p) (B.comap π) := by
  refine of_sheaf_lem_19 (B.comap π) ?_
  intro x'
  by_cases hx : π.base x' ∈ B.support
  · obtain ⟨U, m, c, j, hxU, h_step_49234⟩ :=
      finset_eq_of_scheme_sheaf_lem p B hB (π.base x') hx
    have h_step_48475 : π.base x' ∉ Z.support := fun aux_sym_5944 => (Set.disjoint_left.mp h_step_50309 aux_sym_5944) hx
    have h_step_32225 : (U ⊓ Z.support.compl : X.Opens) ≤ U := inf_le_left
    have h_step_28627 : ∀ y : X, y ∈ (U ⊓ Z.support.compl : X.Opens) → y ∉ Z.support :=
      fun y hy => hy.2
    have hiso : IsIso (π ∣_ (U ⊓ Z.support.compl : X.Opens)) :=
      of_scheme_sheaf_lem_254 hπ (U ⊓ Z.support.compl : X.Opens) h_step_28627
    have h_step_46319 : IsIso (π.resLE (U ⊓ Z.support.compl : X.Opens)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl) := by
      rw [Scheme.Hom.resLE_eq_morphismRestrict]
      exact hiso
    have he : AlgebraicGeometry.Etale (π.resLE (U ⊓ Z.support.compl : X.Opens)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl) := inferInstance
    have hxV : x' ∈ (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) := ⟨hxU, h_step_48475⟩
    refine ⟨π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens), hxV, m,
      AuxNs4495.aux_decl_549 p π (c.aux_decl_105 h_step_32225)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl he, Or.inr ⟨j, ?_⟩⟩
    rw [AuxNs4495.comap_of_scheme_finset_lem,
      comap_eq_of_scheme_sheaf_lem_215 π B (U ⊓ Z.support.compl : X.Opens)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl,
      eq_of_sheaf_finset_lem_3 h_step_32225 c B {j} h_step_49234]
  · obtain ⟨U, m, hxU, hUW, -, ⟨c⟩⟩ :=
      le_of_scheme_lem_46 (π ≫ p) x' (π ⁻¹ᵁ B.support.compl) hx
    refine ⟨U, hxU, m, c, Or.inl ?_⟩
    refine comap_eq_of_scheme_sheaf_lem_156 π B U ?_
    intro y hy
    have hy' : y ∈ π ⁻¹ᵁ B.support.compl := hUW hy
    exact hy'

theorem comap_eq_of_scheme_sheaf_lem_43 {X X' : Scheme.{u}} [IsLocallyNoetherian X']
    (π : X' ⟶ X) (Z A B : X.IdealSheafData)
    (h_step_10233 : Disjoint (B.support : Set X) (Z.support : Set X)) :
    schemeSheafDef_9 π Z (A * B) = schemeSheafDef_9 π Z A * B.comap π := by
  have h_step_22645 : QuasiCompact (schemeSheafComapDef_18 π Z (A * B)) :=
    AuxNs6572.of_scheme_sheaf_lem_135 π Z (A * B)
  have h_step_290 : QuasiCompact (schemeSheafComapDef_18 π Z A) :=
    AuxNs6572.of_scheme_sheaf_lem_135 π Z A
  refine eq_of_scheme_sheaf_lem_58 _ _ ?_
  intro x
  by_cases hx : π.base x ∈ Z.support
  · have hxB : π.base x ∉ B.support := fun hB => (Set.disjoint_left.mp h_step_10233 hB) hx
    refine ⟨π ⁻¹ᵁ B.support.compl, ?_, ?_⟩
    · exact hxB
    · have h_step_31131 : ∀ y : X', y ∈ π ⁻¹ᵁ B.support.compl → π.base y ∉ B.support := by
        intro y hy
        exact hy
      have h_step_12852 : schemeSheafComapDef_13 (B.comap π) (π ⁻¹ᵁ B.support.compl) = ⊤ :=
        comap_eq_of_scheme_sheaf_lem_156 π B _ h_step_31131
      have h_step_51475 : B.comap ((π ⁻¹ᵁ B.support.compl).ι ≫ π) = ⊤ := by
        rw [Scheme.IdealSheafData.comap_comp]
        exact h_step_12852
      have hD : (A * B).comap ((π ⁻¹ᵁ B.support.compl).ι ≫ π)
          = A.comap ((π ⁻¹ᵁ B.support.compl).ι ≫ π) := by
        rw [Scheme.IdealSheafData.aux_sym_10190, h_step_51475, Scheme.IdealSheafData.mul_top]
      rw [eq_of_scheme_sheaf_lem_149, h_step_12852, Scheme.IdealSheafData.mul_top,
        eq_of_scheme_sheaf_lem_172 π Z (A * B) (π ⁻¹ᵁ B.support.compl),
        eq_of_scheme_sheaf_lem_172 π Z A (π ⁻¹ᵁ B.support.compl)]
      exact eq_of_scheme_sheaf_lem_88 _ _ Z (A * B) Z A rfl hD
  · refine ⟨π ⁻¹ᵁ Z.support.compl, ?_, ?_⟩
    · exact hx
    · have h_step_31131 : ∀ y : X', y ∈ π ⁻¹ᵁ Z.support.compl → π.base y ∉ Z.support := by
        intro y hy
        exact hy
      rw [comap_eq_of_scheme_sheaf_lem_9 π Z (A * B) _ h_step_31131,
        Scheme.IdealSheafData.aux_sym_10190, eq_of_scheme_sheaf_lem_149, eq_of_scheme_sheaf_lem_149,
        comap_eq_of_scheme_sheaf_lem_9 π Z A _ h_step_31131]

end AuxNs6572

end
