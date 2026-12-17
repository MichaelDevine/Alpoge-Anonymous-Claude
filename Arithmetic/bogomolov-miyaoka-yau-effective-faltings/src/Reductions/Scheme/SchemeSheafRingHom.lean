import Mathlib
import Reductions.Scheme.SchemeSheafIdeal11
import Reductions.Scheme.SchemeSheafSubmoduleEq6
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq9
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListEq14
import Reductions.Scheme.SchemeSheafList2
import Reductions.Scheme.SchemeSheafIdeal24
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHomNe
import Reductions.Scheme.SchemeSheafList12
import Reductions.Scheme.SchemeSheafRingHom12
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeMod12
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

theorem aux_lem_19125 (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    (j : ℕ) (hj : j < T.boundary.length) (z : ↥(T.boundary.get ⟨j, hj⟩).subscheme) :
    IsIrreducible (connectedComponent z) := by
  have : TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    aux_lem_32990 T hV j hj
  have aux_sym_4289 : schemeSheafDef_14 T.aux_sym_535 (T.boundary.get ⟨j, hj⟩) :=
    aux_lem_27809 T hV j hj
  have aux_sym_4595 : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) :=
    ((iff_of_scheme_sheaf_lem_36 T.aux_sym_535 (T.boundary.get ⟨j, hj⟩)).mp aux_sym_4289).2
  have hsep := aux_lem_20295 T.base (T.boundary.get ⟨j, hj⟩).subscheme
    ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) aux_sym_4595
  have h1 : connectedComponent z ⊆ irreducibleComponent z :=
    aux_subset_lem_184 hsep
      (irreducibleComponent_mem_irreducibleComponents z) mem_irreducibleComponent
  have h2 : irreducibleComponent z ⊆ connectedComponent z :=
    (isIrreducible_irreducibleComponent (x := z)).2.isPreconnected.subset_connectedComponent
      mem_irreducibleComponent
  have he : connectedComponent z = irreducibleComponent z := Set.Subset.antisymm h1 h2
  rw [he]
  exact isIrreducible_irreducibleComponent

theorem comap_subset_of_scheme_sheaf_lem_3 {X Y : Scheme.{u}} (g : Y ⟶ X)
    [AlgebraicGeometry.Flat g] (D : X.IdealSheafData) (A : Set X) (hA : IsClosed A)
    (hirr : ∀ w : ↥D.subscheme, IsIrreducible (connectedComponent w))
    (hN : TopologicalSpace.NoetherianSpace ↥D.subscheme)
    (hN' : TopologicalSpace.NoetherianSpace ↥(D.comap g).subscheme)
    (hopen : IsOpen {w : ↥D.subscheme | connectedComponent w ⊆ ⇑D.subschemeι.base ⁻¹' A})
    (h_step_16893 : IsOpen {w : ↥(D.comap g).subscheme |
      connectedComponent w ⊆ ⇑(D.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)}) :
    schemeSheafDef_45 (D.comap g)
        ⟨{w : ↥(D.comap g).subscheme |
            connectedComponent w ⊆ ⇑(D.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A)}, h_step_16893⟩ =
      (schemeSheafDef_45 D
        ⟨{w : ↥D.subscheme | connectedComponent w ⊆ ⇑D.subschemeι.base ⁻¹' A}, hopen⟩).comap g := by
  have := hN
  have := hN'
  exact comap_eq_of_scheme_sheaf_lem_94 g D A hA ⟨_, hopen⟩ ⟨_, h_step_16893⟩ rfl rfl
    (TopologicalSpace.NoetherianSpace.aux_subset_lem_150 ↥D.subscheme
      (⇑D.subschemeι.base ⁻¹' A))
    (TopologicalSpace.NoetherianSpace.aux_subset_lem_150
      ↥(D.comap g).subscheme
      (⇑(D.comap g).subschemeι.base ⁻¹' (⇑g.base ⁻¹' A))) hirr

private theorem comap_eq_of_scheme_sheaf_lem_205 {X Y : Scheme.{u}} (g : Y ⟶ X) (E : List X.IdealSheafData)
    (F : List Y.IdealSheafData) (hF : F = E.map (fun D => D.comap g)) (j : ℕ)
    (hj : j < E.length) (hj' : j < F.length) :
    F.get ⟨j, hj'⟩ = (E.get ⟨j, hj⟩).comap g := by
  subst hF
  simp [List.get_eq_getElem]

private theorem comap_eq_lem_15 (T T' : AuxNs6492.{u}) (hV : T.AuxNs91)
    (hV' : T'.AuxNs91) (g : T'.scheme ⟶ T.scheme) (aux_sym_10493 : AlgebraicGeometry.Flat g) (j : ℕ)
    (hj : j < T.boundary.length) (hj' : j < T'.boundary.length)
    (hD : T'.boundary.get ⟨j, hj'⟩ = (T.boundary.get ⟨j, hj⟩).comap g)
    (hcs : aux_sym_2398 T'.ideal T'.mult = ⇑g.base ⁻¹' aux_sym_2398 T.ideal T.mult)
    (aux_sym_446 : IsClosed (aux_sym_2398 T.ideal T.mult)) :
    aux_sym_694.schemeSheafDef_33 T' j hj' = (aux_sym_694.schemeSheafDef_33 T j hj).comap g := by
  have := aux_sym_10493
  have hopen := aux_sym_4263 T hV j hj
  have h_step_16893 := aux_sym_4263 T' hV' j hj'
  have hirr : ∀ w : ↥(T.boundary.get ⟨j, hj⟩).subscheme, IsIrreducible (connectedComponent w) :=
    fun w => aux_lem_19125 T hV j hj w
  have hN : TopologicalSpace.NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    aux_lem_32990 T hV j hj
  have hN' : TopologicalSpace.NoetherianSpace ↥(T'.boundary.get ⟨j, hj'⟩).subscheme :=
    aux_lem_32990 T' hV' j hj'
  have key : ∀ (D' : T'.scheme.IdealSheafData), D' = (T.boundary.get ⟨j, hj⟩).comap g →
      ∀ (S' : Set ↥D'.subscheme),
        S' = {w : ↥D'.subscheme | connectedComponent w ⊆
            ⇑D'.subschemeι.base ⁻¹' (⇑g.base ⁻¹' aux_sym_2398 T.ideal T.mult)} →
        ∀ (h_step_39707 : IsOpen S'), TopologicalSpace.NoetherianSpace ↥D'.subscheme →
          schemeSheafDef_45 D' ⟨S', h_step_39707⟩ =
            (schemeSheafDef_45 (T.boundary.get ⟨j, hj⟩) ⟨auxDef_4421 T j hj, hopen⟩).comap g := by
    rintro D' rfl S' rfl h_step_39707 hNN
    exact comap_subset_of_scheme_sheaf_lem_3 g (T.boundary.get ⟨j, hj⟩)
      (aux_sym_2398 T.ideal T.mult) aux_sym_446 hirr hN hNN hopen h_step_39707
  have h_step_10179 : auxDef_4421 T' j hj' =
      {w : ↥(T'.boundary.get ⟨j, hj'⟩).subscheme | connectedComponent w ⊆
        ⇑(T'.boundary.get ⟨j, hj'⟩).subschemeι.base ⁻¹'
          (⇑g.base ⁻¹' aux_sym_2398 T.ideal T.mult)} :=
    congrArg (fun A : Set ↥T'.scheme =>
      {w : ↥(T'.boundary.get ⟨j, hj'⟩).subscheme | connectedComponent w ⊆
        ⇑(T'.boundary.get ⟨j, hj'⟩).subschemeι.base ⁻¹' A}) hcs
  rw [aux_lem_10212 T j hj hopen, aux_lem_10212 T' j hj' h_step_16893]
  exact key _ hD _ h_step_10179 h_step_16893 hN'

theorem comap_of_scheme_lem (T : AuxNs6492.{u}) (hV : T.AuxNs91) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.aux_sym_535 = q) (hV' : (T.aux_sym_1880 Y q h).AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) (hj' : j < (T.aux_sym_1880 Y q h).boundary.length) :
    aux_sym_694.schemeSheafDef_33 (T.aux_sym_1880 Y q h) j hj' =
      (aux_sym_694.schemeSheafDef_33 T j hj).comap h := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.aux_sym_535 := hV.smooth
  have hfl : AlgebraicGeometry.Flat h := inferInstance
  have hD : (T.aux_sym_1880 Y q h).boundary.get ⟨j, hj'⟩ =
      (T.boundary.get ⟨j, hj⟩).comap h :=
    comap_eq_of_scheme_sheaf_lem_205 h T.boundary (T.aux_sym_1880 Y q h).boundary
      (AuxNs6492.comap_eq_of_scheme_lem_41 T Y q h) j hj hj'
  have hcs : aux_sym_2398 (T.aux_sym_1880 Y q h).ideal (T.aux_sym_1880 Y q h).mult =
      ⇑h.base ⁻¹' aux_sym_2398 T.ideal T.mult :=
    aux_sym_694.comap_eq_of_scheme_lem_20 T hV Y q h hq T.mult
  have aux_sym_446 : IsClosed (aux_sym_2398 T.ideal T.mult) :=
    of_scheme_sheaf_lem_9 T.base T.aux_sym_535 T.ideal T.mult
  exact comap_eq_lem_15 T (T.aux_sym_1880 Y q h) hV hV' h hfl j hj hj' hD hcs aux_sym_446

theorem comap_of_ring_hom_lem_7 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) (hV' : (T.aux_sym_125 L f).AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) (hj' : j < (T.aux_sym_125 L f).boundary.length) :
    aux_sym_694.schemeSheafDef_33 (T.aux_sym_125 L f) j hj' =
      (aux_sym_694.schemeSheafDef_33 T j hj).comap
        (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.aux_sym_535 := hV.smooth
  have hfl : AlgebraicGeometry.Flat (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) :=
    ring_hom_lem_8 T L f
  have hD : (T.aux_sym_125 L f).boundary.get ⟨j, hj'⟩ =
      (T.boundary.get ⟨j, hj⟩).comap (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) :=
    comap_eq_of_scheme_sheaf_lem_205 (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) T.boundary
      (T.aux_sym_125 L f).boundary (AuxNs6492.comap_of_ring_hom_lem_6 T L f) j hj hj'
  have hcs : aux_sym_2398 (T.aux_sym_125 L f).ideal (T.aux_sym_125 L f).mult =
      ⇑(pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)).base ⁻¹'
        aux_sym_2398 T.ideal T.mult :=
    scheme_comap_of_sheaf_lem_18 T.aux_sym_535 (CommRingCat.ofHom f) T.ideal T.mult
  have aux_sym_446 : IsClosed (aux_sym_2398 T.ideal T.mult) :=
    of_scheme_sheaf_lem_9 T.base T.aux_sym_535 T.ideal T.mult
  exact comap_eq_lem_15 T (T.aux_sym_125 L f) hV hV'
    (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f)) hfl j hj hj' hD hcs aux_sym_446

end AuxNs6572

end
