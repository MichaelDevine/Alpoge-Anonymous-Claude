import Mathlib
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs6492

def aux_sym_4451 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) : AuxNs6492.{u} where
  base := k'
  instField := inferInstance
  scheme := Y
  aux_sym_535 := q
  ideal := T.ideal.comap h
  mult := T.mult
  boundary := T.boundary.map fun D => D.comap h

theorem eq_of_scheme_lem_150 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.aux_sym_4451 Y k' q h).base = k' := rfl

@[simp] theorem eq_of_scheme_lem_20 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.aux_sym_4451 Y k' q h).scheme = Y := rfl

theorem eq_of_scheme_lem_421 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.aux_sym_4451 Y k' q h).aux_sym_535 = q := rfl

@[simp] theorem comap_eq_of_scheme_lem_14 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.aux_sym_4451 Y k' q h).ideal = T.ideal.comap h := rfl

@[simp] theorem eq_of_scheme_lem_110 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.aux_sym_4451 Y k' q h).mult = T.mult := rfl

@[simp] theorem comap_eq_of_scheme_lem_9 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.aux_sym_4451 Y k' q h).boundary = T.boundary.map fun D => D.comap h := rfl

theorem eq_of_scheme_lem_452 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    T.aux_sym_4451 Y T.base q h = T.aux_sym_1880 Y q h :=
  rfl

theorem eq_of_scheme_lem_155 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    (T.aux_sym_4451 Y k' q h).boundary.length = T.boundary.length :=
  List.length_map _

theorem eq_of_scheme_lem_44 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    (T.aux_sym_1880 Y q h).boundary.length = T.boundary.length :=
  (congrArg List.length (AuxNs6492.comap_eq_of_scheme_lem_41 T Y q h)).trans (List.length_map _)

end AuxNs6492

def schemeDef_32 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.aux_sym_4451 Y k' q h).boundary.length :=
  Fin.cast (AuxNs6492.eq_of_scheme_lem_155 T Y k' q h).symm

theorem eq_of_scheme_lem_264 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (h : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((schemeDef_32 T Y k' q h j : Fin (T.aux_sym_4451 Y k' q h).boundary.length) : ℕ)
      = (j : ℕ) := rfl

def schemeDef_286 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.aux_sym_1880 Y q h).boundary.length :=
  Fin.cast (AuxNs6492.eq_of_scheme_lem_44 T Y q h).symm

theorem eq_of_scheme_lem_506 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((schemeDef_286 T Y q h j : Fin (T.aux_sym_1880 Y q h).boundary.length) : ℕ)
      = (j : ℕ) := rfl

def AuxNs1347 {Y : Scheme.{u}} (C S : Set ↥Y) : Prop :=
  IsIrreducible C ∧ C ⊆ S ∧ ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ S → C' = C

theorem iff_of_scheme_sheaf_lem_5 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (C : Set ↥Y) :
    C ∈ aux_decl_433 L J ↔ AuxNs1347 C ↑(sheafFinsetListDef L J).support :=
  Iff.rfl

abbrev schemeSheafListDef_23 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : List X'.IdealSheafData :=
  L.map (schemeSheafDef_9 π Z) ++ [schemeSheafComapDef_21 π Z]

theorem eq_of_scheme_sheaf_lem_8 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) :
    (schemeSheafListDef_23 π Z L).length = L.length + 1 := by
  simp [schemeSheafListDef_23]

def schemeSheafListDef_12 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    Fin (schemeSheafListDef_23 π Z L).length :=
  Fin.cast (eq_of_scheme_sheaf_lem_8 π Z L).symm j.castSucc

theorem eq_of_scheme_sheaf_lem_126 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) (j : Fin L.length) :
    ((schemeSheafListDef_12 π Z L j : Fin (schemeSheafListDef_23 π Z L).length) : ℕ) = (j : ℕ) := rfl

def schemeSheafListDef_36 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) : Fin (schemeSheafListDef_23 π Z L).length :=
  Fin.cast (eq_of_scheme_sheaf_lem_8 π Z L).symm (Fin.last L.length)

theorem eq_of_scheme_sheaf_lem_204 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData) :
    ((schemeSheafListDef_36 π Z L : Fin (schemeSheafListDef_23 π Z L).length) : ℕ) = L.length := rfl

def schemeSheafFinsetDef {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (schemeSheafListDef_23 π Z L).length)) : Finset (Fin L.length) :=
  Finset.univ.filter fun j => schemeSheafListDef_12 π Z L j ∈ J'

theorem iff_of_scheme_sheaf_lem_6 {X' X : Scheme.{u}} (π : X' ⟶ X) (Z : X.IdealSheafData)
    (L : List X.IdealSheafData)
    (J' : Finset (Fin (schemeSheafListDef_23 π Z L).length)) (j : Fin L.length) :
    j ∈ schemeSheafFinsetDef π Z L J' ↔ schemeSheafListDef_12 π Z L j ∈ J' := by
  simp [schemeSheafFinsetDef]

def schemeSheafFinsetDef_2 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (J : Finset (Fin L.length))
    (𝒞 : Set (Set ↥Y)) (aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    (sheafFinsetListDef L J).subscheme.Opens :=
  ⟨⇑(sheafFinsetListDef L J).subschemeι ⁻¹' ⋃₀ 𝒞, aux_sym_9255⟩

def schemeSheafFinsetDef_4 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (J : Finset (Fin L.length))
    (𝒞 : Set (Set ↥Y)) (aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    Y.IdealSheafData :=
  Scheme.Hom.ker ((schemeSheafFinsetDef_2 L J 𝒞 aux_sym_9255).ι ≫ (sheafFinsetListDef L J).subschemeι)

theorem scheme_of_sheaf_finset_lem_2 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) (𝒞 : Set (Set ↥Y))
    (aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef L J).subschemeι ⁻¹' ⋃₀ 𝒞)) :
    schemeSheafFinsetDef_4 L J 𝒞 aux_sym_9255 =
      Scheme.Hom.ker ((schemeSheafFinsetDef_2 L J 𝒞 aux_sym_9255).ι ≫ (sheafFinsetListDef L J).subschemeι) := rfl

structure AuxNs4130 : Prop where
  fld_1278 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ J : Finset (Fin T.boundary.length),
      (aux_decl_433 T.boundary J).Nonempty → J.card < schemeDef_59 T.scheme
  aux_sym_3365 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.aux_sym_4451 Y k' q g).AuxNs91 →
      ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
        𝒞 ⊆ aux_decl_433 T.boundary J →
        ∀ aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
          ∃ h_step_39707 : IsOpen (⇑(sheafFinsetListDef (T.aux_sym_4451 Y k' q g).boundary
                  (J.image (schemeDef_32 T Y k' q g))).subschemeι ⁻¹'
                ⋃₀ {C' : Set ↥Y | C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary
                    (J.image (schemeDef_32 T Y k' q g)) ∧
                  ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
            (schemeSheafFinsetDef_4 T.boundary J 𝒞 aux_sym_9255).comap g =
              schemeSheafFinsetDef_4 (T.aux_sym_4451 Y k' q g).boundary
                (J.image (schemeDef_32 T Y k' q g))
                {C' : Set ↥Y | C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary
                    (J.image (schemeDef_32 T Y k' q g)) ∧
                  ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} h_step_39707
  aux_sym_4760 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ aux_decl_433 T.boundary J →
      ∀ aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        AlgebraicGeometry.Smooth ((schemeSheafFinsetDef_4 T.boundary J 𝒞 aux_sym_9255).subschemeι ≫ T.aux_sym_535)
  aux_sym_2162 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ aux_decl_433 T.boundary J →
      ∀ aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        AuxNs3933 T.aux_sym_535 (schemeSheafFinsetDef_4 T.boundary J 𝒞 aux_sym_9255) T.boundary
  fld_1014 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ aux_decl_433 T.boundary J →
      ∀ aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
        (↑(schemeSheafFinsetDef_4 T.boundary J 𝒞 aux_sym_9255).support : Set ↥T.scheme) = ⋃₀ 𝒞
  fld_1704 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.aux_sym_535) →
      AuxNs3933 T.aux_sym_535 Z T.boundary →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), AuxNs5124 π Z →
      ∀ D ∈ T.boundary, ∀ x' : ↥X',
        ∃ (U' : X'.Opens) (ε : ℕ), x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
          (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
            ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆ (↑D.support : Set ↥T.scheme)) ∧
          (D.comap π).comap U'.ι =
            (schemeSheafDef_9 π Z D).comap U'.ι * ((schemeSheafComapDef_21 π Z).comap U'.ι) ^ ε
  aux_sym_9355 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.aux_sym_4451 Y k' q g).AuxNs91 →
      ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y),
        C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary
            (J.image (schemeDef_32 T Y k' q g)) →
        ∃ C ∈ aux_decl_433 T.boundary J,
          Set.MapsTo (⇑g) C' C ∧
            ∀ (aux_sym_444 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint aux_sym_444 C' → IsGenericPoint ξ C → g aux_sym_444 = ξ
  aux_sym_9783 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
      (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g],
      (T.aux_sym_4451 Y k' q g).AuxNs91 →
      ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        C ∈ aux_decl_433 T.boundary J →
        ∀ y : ↥Y, g y ∈ C →
          ∃ C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary
              (J.image (schemeDef_32 T Y k' q g)),
            y ∈ C' ∧
              ∀ (aux_sym_444 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint aux_sym_444 C' → IsGenericPoint ξ C → g aux_sym_444 = ξ
  fld_1209 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h],
      h ≫ T.aux_sym_535 = q →
      (T.aux_sym_1880 Y q h).AuxNs91 →
      ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥Y),
        C' ∈ aux_decl_433 (T.aux_sym_1880 Y q h).boundary
            (J.image (schemeDef_286 T Y q h)) →
        ∃ C ∈ aux_decl_433 T.boundary J,
          Set.MapsTo (⇑h) C' C ∧
            ∀ (aux_sym_444 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint aux_sym_444 C' → IsGenericPoint ξ C → h aux_sym_444 = ξ
  fld_1118 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h],
      h ≫ T.aux_sym_535 = q →
      (T.aux_sym_1880 Y q h).AuxNs91 →
      ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
        C ∈ aux_decl_433 T.boundary J →
        ∀ y : ↥Y, h y ∈ C →
          ∃ C' ∈ aux_decl_433 (T.aux_sym_1880 Y q h).boundary
              (J.image (schemeDef_286 T Y q h)),
            y ∈ C' ∧
              ∀ (aux_sym_444 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint aux_sym_444 C' → IsGenericPoint ξ C → h aux_sym_444 = ξ
  aux_sym_1748 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ J : Finset (Fin T.boundary.length),
      ∀ C ∈ aux_decl_433 T.boundary J, ∀ C' ∈ aux_decl_433 T.boundary J, C ≠ C' → Disjoint C C'
  aux_sym_3284 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ J : Finset (Fin T.boundary.length), (aux_decl_433 T.boundary J).Finite
  aux_sym_3488 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      C ∈ aux_decl_433 T.boundary J →
      ∀ i : Fin T.boundary.length,
        (C ⊆ (↑(T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J)
  fld_1489 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (J₀ : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ aux_decl_433 T.boundary J₀ →
      ∀ aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme),
        AuxNs5124 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) →
        ∀ (J : Finset (Fin T.boundary.length)) (C' : Set ↥X'),
          C' ∈ aux_decl_433
              (schemeSheafListDef_23 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) T.boundary)
              (J.image (schemeSheafListDef_12 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255) T.boundary)) →
          ∀ aux_sym_444 : ↥X', IsGenericPoint aux_sym_444 C' →
            aux_sym_444 ∉ (schemeSheafComapDef_21 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255)).support ∧
              ∃ C ∈ aux_decl_433 T.boundary J, C ∉ 𝒞 ∧
                C' = closure ((⇑π ⁻¹' C) \
                    (↑(schemeSheafComapDef_21 π (schemeSheafFinsetDef_4 T.boundary J₀ 𝒞 aux_sym_9255)).support :
                      Set ↥X')) ∧
                  ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π aux_sym_444 = ξ
  fld_87 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (s : T.AuxNs274) (i : ℕ), i ≤ s.toAuxStruct71.length →
      schemeDef_59 (s.toAuxStruct71.auxDef_136 i) ≤ T.dim
  aux_sym_10052 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ J : Finset (Fin T.boundary.length),
      AlgebraicGeometry.Smooth ((sheafFinsetListDef T.boundary J).subschemeι ≫ T.aux_sym_535)
  fld_2573 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (s : T.AuxNs274) (i : ℕ), i ≤ s.toAuxStruct71.length → (T.aux_sym_217 s i).AuxNs91
  fld_2402 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ I : T.scheme.IdealSheafData, AuxNs2963 I →
      ∃ B : ℕ, ∀ x : ↥T.scheme, aux_sym_9990 I x ≤ (B : ℕ∞)
  fld_2101 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (Z : T.scheme.IdealSheafData), AuxNs5124 π Z →
      ∀ x' : ↥X', x' ∉ (schemeSheafComapDef_21 π Z).support →
        ∀ A : T.scheme.IdealSheafData, aux_sym_9990 (A.comap π) x' = aux_sym_9990 A (π x')
  aux_sym_8383 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ D ∈ T.boundary, ∀ x : ↥T.scheme, x ∈ D.support → aux_sym_9990 D x = 1
  fld_816 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
      𝒞 ⊆ aux_decl_433 T.boundary J →
      IsOpen (⇑(sheafFinsetListDef T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)
  fld_2172 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ E' : List T.scheme.IdealSheafData, AuxNs6492.AuxNs1775 T.boundary E' →
      (T.aux_sym_5079 E').AuxNs91

end AuxNs6572

end
