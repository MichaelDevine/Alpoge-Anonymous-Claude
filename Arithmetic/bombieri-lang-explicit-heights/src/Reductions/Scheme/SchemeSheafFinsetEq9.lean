import Mathlib
import Reductions.Scheme.SchemeSheafIdeal4
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafFinset5
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Finset.FinsetCardListLe
import Reductions.Scheme.SchemeSheafRingHom15
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs982

theorem eq_of_scheme_lem_144 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    (T.aux_sym_4451 Y k' q g).boundary.length = T.boundary.length :=
  AuxNs6492.eq_of_scheme_lem_155 T Y k' q g

def schemeDef_133 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.aux_sym_4451 Y k' q g).boundary.length :=
  schemeDef_32 T Y k' q g

@[simp]
theorem eq_of_scheme_lem_213 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((schemeDef_133 T Y k' q g j : Fin (T.aux_sym_4451 Y k' q g).boundary.length) : ℕ) = (j : ℕ) :=
  eq_of_scheme_lem_264 T Y k' q g j

def schemeDef_239 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Fin (T.aux_sym_4451 Y k' q g).boundary.length → Fin T.boundary.length :=
  Fin.cast (AuxNs6492.eq_of_scheme_lem_155 T Y k' q g)

@[simp]
theorem eq_of_scheme_lem_81 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin (T.aux_sym_4451 Y k' q g).boundary.length) :
    ((schemeDef_239 T Y k' q g j : Fin T.boundary.length) : ℕ) = (j : ℕ) :=
  rfl

@[simp]
theorem eq_of_scheme_lem_311 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    schemeDef_239 T Y k' q g (schemeDef_133 T Y k' q g j) = j := by
  apply Fin.val_injective
  rw [eq_of_scheme_lem_81, eq_of_scheme_lem_213]

@[simp]
theorem eq_of_scheme_lem_98 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (j : Fin (T.aux_sym_4451 Y k' q g).boundary.length) :
    schemeDef_133 T Y k' q g (schemeDef_239 T Y k' q g j) = j := by
  apply Fin.val_injective
  rw [eq_of_scheme_lem_213, eq_of_scheme_lem_81]

def schemeDef_173 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme) :
    Fin T.boundary.length → Fin (T.aux_sym_1880 Y q g).boundary.length :=
  schemeDef_286 T Y q g

@[simp]
theorem eq_of_scheme_lem_417 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme) (j : Fin T.boundary.length) :
    ((schemeDef_173 T Y q g j : Fin (T.aux_sym_1880 Y q g).boundary.length) : ℕ) = (j : ℕ) :=
  eq_of_scheme_lem_506 T Y q g j

theorem list_comap_mem_lem (T : AuxNs6492.{u})
    (hT : AuxNs526 T) (x : ↥T.scheme) (hx : x ∈ aux_sym_2398 T.ideal T.mult) :
    ∃ U : T.scheme.Opens, x ∈ U ∧ ∃ a : Fin T.boundary.length → ℕ,
      T.ideal.comap U.ι =
        (List.ofFn fun i : Fin T.boundary.length =>
          (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤ := by
  obtain ⟨U, hxU, a, h_step_16576⟩ := hT.fld_2710 x hx
  exact ⟨U, hxU, a, h_step_16576⟩

theorem of_list_comap_lem (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    (h : ∀ x ∈ aux_sym_2398 T.ideal T.mult,
      ∃ U : T.scheme.Opens, x ∈ U ∧ ∃ a : Fin T.boundary.length → ℕ,
        T.ideal.comap U.ι =
          (List.ofFn fun i : Fin T.boundary.length =>
            (T.boundary.get i).comap U.ι ^ a i).foldr (· * ·) ⊤) :
    AuxNs526 T := by
  refine ⟨hV, ?_⟩
  intro x hx
  obtain ⟨U, hxU, a, h_step_16576⟩ := h x hx
  exact ⟨U, hxU, a, h_step_16576⟩

def schemeFinsetComapDef (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) : Prop :=
  ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
    𝒞 ⊆ aux_decl_433 T.boundary J →
    ∀ aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∃ h_step_39707 : IsOpen (⇑(sheafFinsetListDef (T.aux_sym_4451 Y k' q g).boundary
          (Finset.image (schemeDef_133 T Y k' q g) J)).subschemeι ⁻¹'
          ⋃₀ {C' | C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary
              (Finset.image (schemeDef_133 T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
        (schemeSheafFinsetDef_4 T.boundary J 𝒞 aux_sym_9255).comap g =
          schemeSheafFinsetDef_4 (T.aux_sym_4451 Y k' q g).boundary
            (Finset.image (schemeDef_133 T Y k' q g) J)
            {C' | C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary
              (Finset.image (schemeDef_133 T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} h_step_39707

structure AuxNs4614 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) : Prop where
  finset_fld_5 : ∀ (J : Finset (Fin T.boundary.length)) (𝒞 : Set (Set ↥T.scheme)),
    𝒞 ⊆ aux_decl_433 T.boundary J →
    ∀ aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞),
      ∃ h_step_39707 : IsOpen (⇑(sheafFinsetListDef (T.aux_sym_4451 Y k' q g).boundary
          (Finset.image (schemeDef_133 T Y k' q g) J)).subschemeι ⁻¹'
          ⋃₀ {C' | C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary
              (Finset.image (schemeDef_133 T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C}),
        (schemeSheafFinsetDef_4 T.boundary J 𝒞 aux_sym_9255).comap g =
          schemeSheafFinsetDef_4 (T.aux_sym_4451 Y k' q g).boundary
            (Finset.image (schemeDef_133 T Y k' q g) J)
            {C' | C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary
              (Finset.image (schemeDef_133 T Y k' q g) J) ∧ ∃ C ∈ 𝒞, Set.MapsTo (⇑g) C' C} h_step_39707
  finset_fld_4 : ∀ (J : Finset (Fin T.boundary.length)),
    ∀ C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary (Finset.image (schemeDef_133 T Y k' q g) J),
      ∃ C ∈ aux_decl_433 T.boundary J, Set.MapsTo (⇑g) C' C ∧
        ∀ (aux_sym_444 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint aux_sym_444 C' → IsGenericPoint ξ C → g aux_sym_444 = ξ
  finset_fld : ∀ (J : Finset (Fin T.boundary.length)),
    ∀ C ∈ aux_decl_433 T.boundary J, ∀ y : ↥Y, g y ∈ C →
      ∃ C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary (Finset.image (schemeDef_133 T Y k' q g) J),
        y ∈ C' ∧
          ∀ (aux_sym_444 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint aux_sym_444 C' → IsGenericPoint ξ C → g aux_sym_444 = ξ
  sheaf_comap_fld : ∀ (I : T.scheme.IdealSheafData) (y : ↥Y), aux_sym_9990 (I.comap g) y = aux_sym_9990 I (g y)

theorem AuxNs4614.of_scheme_lem_399 {T : AuxNs6492.{u}} {Y : Scheme.{u}}
    {k' : Type u} [Field k'] {q : Y ⟶ Spec (CommRingCat.of k')} {g : Y ⟶ T.scheme}
    (hP : AuxNs4614 T Y k' q g) : schemeFinsetComapDef T Y k' q g :=
  hP.finset_fld_5

theorem aux_sym_1922 {Y Y' : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData)
    (I' : Y'.IdealSheafData) (m' : ℕ) (L' : List Y'.IdealSheafData) :
    (aux_sym_110 I m L).Le (aux_sym_110 I' m' L') ↔
      ((aux_sym_110 I m L).AuxStruct24 (aux_sym_110 I' m' L') ∨
        (sheafFinsetListDef_4 I m L = sheafFinsetListDef_4 I' m' L' ∧ auxDef_4097 I m L = auxDef_4097 I' m' L' ∧
          listDef_79 (sheafFinsetListDef_2 I m L) = listDef_79 (sheafFinsetListDef_2 I' m' L'))) :=
  Iff.rfl

theorem ne_zero_of_scheme_lem (h_step_53193 : AuxNs4130.{u}) (T : AuxNs6492.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (_hT : AuxNs526 T)
    (h_step_8125 : AuxNs526 (T.aux_sym_4451 Y k' q g))
    (hP : AuxNs4614 T Y k' q g)
    (h0 : sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary ≠ 0) :
    sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0 ∧
      sheafFinsetListDef_4 T.ideal T.mult T.boundary ≤
        sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
          (T.aux_sym_4451 Y k' q g).boundary := by
  obtain ⟨J', C', h_step_24792, h_step_25680, h_step_53778⟩ :=
    finset_exists_of_scheme_sheaf_lem (T.aux_sym_4451 Y k' q g).ideal
      (T.aux_sym_4451 Y k' q g).mult (T.aux_sym_4451 Y k' q g).boundary h0
  have hinj : Function.Injective (schemeDef_239 T Y k' q g) := by
    intro a b hab
    apply Fin.val_injective
    have h := congrArg (fun z : Fin T.boundary.length => (z : ℕ)) hab
    simpa using h
  have aux_sym_5952 : Finset.image (schemeDef_133 T Y k' q g)
      (Finset.image (schemeDef_239 T Y k' q g) J') = J' := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rwa [eq_of_scheme_lem_98]
    · intro hx
      exact Finset.mem_image.2 ⟨schemeDef_239 T Y k' q g x,
        Finset.mem_image.2 ⟨x, hx, rfl⟩, eq_of_scheme_lem_98 T Y k' q g x⟩
  obtain ⟨C, hC, -, hgen⟩ :=
    hP.finset_fld_4 (Finset.image (schemeDef_239 T Y k' q g) J') C'
      (by rw [aux_sym_5952]; exact h_step_25680)
  have h4 : g (of_scheme_sheaf_lem_231 h_step_25680).genericPoint
      = (of_scheme_sheaf_lem_231 hC).genericPoint :=
    hgen _ _ (of_scheme_sheaf_lem_95 h_step_25680)
      (of_scheme_sheaf_lem_95 hC)
  have heq : sheafDef_15 (T.aux_sym_4451 Y k' q g).ideal C' = sheafDef_15 T.ideal C := by
    have e1 : sheafDef_15 (T.aux_sym_4451 Y k' q g).ideal C'
        = aux_sym_9990 (T.aux_sym_4451 Y k' q g).ideal
            (of_scheme_sheaf_lem_231 h_step_25680).genericPoint :=
      eq_of_scheme_sheaf_lem_327 _ h_step_25680
    have e2 : aux_sym_9990 (T.aux_sym_4451 Y k' q g).ideal
          (of_scheme_sheaf_lem_231 h_step_25680).genericPoint
        = aux_sym_9990 T.ideal (g (of_scheme_sheaf_lem_231 h_step_25680).genericPoint) :=
      hP.sheaf_comap_fld T.ideal _
    have aux_sym_7858 : sheafDef_15 T.ideal C
        = aux_sym_9990 T.ideal (of_scheme_sheaf_lem_231 hC).genericPoint :=
      eq_of_scheme_sheaf_lem_327 _ hC
    rw [e1, e2, h4, aux_sym_7858]
  have h_step_20751 : (T.mult : ℕ∞) ≤ sheafDef_15 T.ideal C := by
    have hx : (T.mult : ℕ∞) ≤ sheafDef_15 (T.aux_sym_4451 Y k' q g).ideal C' := h_step_53778
    rw [heq] at hx
    exact hx
  have h_step_18668 : (Finset.image (schemeDef_239 T Y k' q g) J').card = J'.card :=
    Finset.card_image_of_injective J' hinj
  have h_step_30 : sheafFinsetCardDef_4 T.ideal T.mult T.boundary
      (sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary)
      (Finset.image (schemeDef_239 T Y k' q g) J') C :=
    ⟨h_step_18668.trans h_step_24792, hC, h_step_20751⟩
  have aux_sym_3753 : 1 ≤ sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
      (T.aux_sym_4451 Y k' q g).boundary := Nat.pos_of_ne_zero h0
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∃ (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme),
      sheafFinsetCardDef_4 T.ideal T.mult T.boundary r J C :=
    ⟨sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary, aux_sym_3753,
      Finset.image (schemeDef_239 T Y k' q g) J', C, h_step_30⟩
  have hspec := finset_le_of_scheme_sheaf_lem_2 T.ideal T.mult T.boundary hex
  refine ⟨?_, hspec.2.2 _ aux_sym_3753 _ _ h_step_30⟩
  have h1 := hspec.1
  omega

theorem le_of_scheme_lem_9 (h_step_702 : AuxNs4130.{u}) (T : AuxNs6492.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : AuxNs526 T)
    (hT' : AuxNs526 (T.aux_sym_4451 Y k' q g))
    (hP : AuxNs4614 T Y k' q g)
    (aux_sym_2099 : sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary = sheafFinsetListDef_4 T.ideal T.mult T.boundary)
    (h0 : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0) :
    auxDef_4097 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary ≤ auxDef_4097 T.ideal T.mult T.boundary := by
  have h_step_51736 : sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
      (T.aux_sym_4451 Y k' q g).boundary ≠ 0 := by
    rw [aux_sym_2099]
    exact h0
  obtain ⟨J', C', h_step_13403, h_step_53778⟩ := (finset_le_lem_14 h_step_702 hT' h_step_51736).1
  have h_step_27616 :
      J'.card = sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
          (T.aux_sym_4451 Y k' q g).boundary ∧
        C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary J' ∧
        ((T.aux_sym_4451 Y k' q g).mult : ℕ∞) ≤
          sheafDef_15 (T.aux_sym_4451 Y k' q g).ideal C' := h_step_13403
  obtain ⟨h_step_24792, h_step_17881, h_step_17254⟩ := h_step_27616
  have h_step_27565 : Function.Injective (schemeDef_239 T Y k' q g) := by
    intro a b hab
    apply Fin.val_injective
    have h := congrArg Fin.val hab
    rwa [eq_of_scheme_lem_81, eq_of_scheme_lem_81] at h
  have h_step_5657 : Finset.image (schemeDef_133 T Y k' q g)
      (Finset.image (schemeDef_239 T Y k' q g) J') = J' := by
    apply Finset.ext
    intro j
    constructor
    · intro hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rw [eq_of_scheme_lem_98]
      exact hb
    · intro hj
      exact Finset.mem_image.2 ⟨schemeDef_239 T Y k' q g j,
        Finset.mem_image.2 ⟨j, hj, rfl⟩, eq_of_scheme_lem_98 T Y k' q g j⟩
  have hmem : C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary
      (Finset.image (schemeDef_133 T Y k' q g) (Finset.image (schemeDef_239 T Y k' q g) J')) := by
    rw [h_step_5657]
    exact h_step_17881
  obtain ⟨C, hC, h_step_28300, hgen⟩ :=
    hP.finset_fld_4 (Finset.image (schemeDef_239 T Y k' q g) J') C' hmem
  have hg : g (of_scheme_sheaf_lem_231 h_step_17881).genericPoint =
      (of_scheme_sheaf_lem_231 hC).genericPoint :=
    hgen _ _ (of_scheme_sheaf_lem_95 h_step_17881)
      (of_scheme_sheaf_lem_95 hC)
  have h_step_26621 : sheafDef_15 (T.aux_sym_4451 Y k' q g).ideal C' = sheafDef_15 T.ideal C := by
    rw [eq_of_scheme_sheaf_lem_327 (T.aux_sym_4451 Y k' q g).ideal h_step_17881,
      eq_of_scheme_sheaf_lem_327 T.ideal hC, ← hg]
    exact hP.sheaf_comap_fld T.ideal (of_scheme_sheaf_lem_231 h_step_17881).genericPoint
  have h_step_18668 : (Finset.image (schemeDef_239 T Y k' q g) J').card
      = sheafFinsetListDef_4 T.ideal T.mult T.boundary := by
    rw [Finset.card_image_of_injective _ h_step_27565, h_step_24792]
    exact aux_sym_2099
  have h_step_29252 : (T.mult : ℕ∞) ≤ sheafDef_15 T.ideal C := by
    have hb := h_step_17254
    rw [h_step_26621] at hb
    exact hb
  have h_step_15501 : sheafFinsetCardDef_4 T.ideal T.mult T.boundary (sheafFinsetListDef_4 T.ideal T.mult T.boundary)
      (Finset.image (schemeDef_239 T Y k' q g) J') C :=
    And.intro h_step_18668 (And.intro hC h_step_29252)
  have h_step_26588 := (finset_le_lem_14 h_step_702 hT h0).2.1 _ _ h_step_15501
  rw [← h_step_53778, h_step_26621]
  exact h_step_26588

private theorem list_iff_of_scheme_sheaf_lem {Y Y' : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) (I' : Y'.IdealSheafData) (m' : ℕ)
    (L' : List Y'.IdealSheafData) :
    (aux_sym_110 I m L).AuxStruct24 (aux_sym_110 I' m' L') ↔
      (sheafFinsetListDef_4 I m L < sheafFinsetListDef_4 I' m' L' ∨
        (sheafFinsetListDef_4 I m L = sheafFinsetListDef_4 I' m' L' ∧
          (auxDef_4097 I' m' L' < auxDef_4097 I m L ∨
            (auxDef_4097 I m L = auxDef_4097 I' m' L' ∧
              List.Lex (· < ·) (listDef_79 (sheafFinsetListDef_2 I m L))
                (listDef_79 (sheafFinsetListDef_2 I' m' L')))))) :=
  Iff.rfl

private theorem injective_of_scheme_lem_7 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    Function.Injective (schemeDef_239 T Y k' q g) := by
  intro a b h
  apply Fin.val_injective
  rw [← eq_of_scheme_lem_81 T Y k' q g a, ← eq_of_scheme_lem_81 T Y k' q g b, h]

private theorem of_scheme_lem_285 (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) :
    StrictMono (schemeDef_133 T Y k' q g) := by
  intro a b hab
  have h : (a : ℕ) < (b : ℕ) := Fin.lt_def.mp hab
  rw [Fin.lt_def, eq_of_scheme_lem_213, eq_of_scheme_lem_213]
  exact h

private theorem finset_eq_of_scheme_lem (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (J : Finset (Fin T.boundary.length)) :
    listDef_79 (Finset.image (schemeDef_133 T Y k' q g) J) = listDef_79 J := by
  rw [le_of_finset_lem_62 (schemeDef_133 T Y k' q g)
    (of_scheme_lem_285 T Y k' q g) J]
  simp only [eq_of_scheme_lem_213]
  rfl

private theorem eq_of_scheme_finset_lem_2 (T : AuxNs6492.{u}) (Y : Scheme.{u})
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (hP : AuxNs4614 T Y k' q g) (J : Finset (Fin T.boundary.length))
    (C' : Set ↥Y) (C : Set ↥T.scheme)
    (hC' : C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary
      (Finset.image (schemeDef_133 T Y k' q g) J))
    (hC : C ∈ aux_decl_433 T.boundary J)
    (hgen : ∀ (aux_sym_444 : ↥Y) (ξ : ↥T.scheme), IsGenericPoint aux_sym_444 C' → IsGenericPoint ξ C → g aux_sym_444 = ξ) :
    sheafDef_15 (T.aux_sym_4451 Y k' q g).ideal C' = sheafDef_15 T.ideal C := by
  have h1 := eq_of_scheme_sheaf_lem_327 (T.aux_sym_4451 Y k' q g).ideal hC'
  have h2 := eq_of_scheme_sheaf_lem_327 T.ideal hC
  have hg := hgen (of_scheme_sheaf_lem_231 hC').genericPoint
      (of_scheme_sheaf_lem_231 hC).genericPoint
      (of_scheme_sheaf_lem_95 hC')
      (of_scheme_sheaf_lem_95 hC)
  have h3 := hP.sheaf_comap_fld T.ideal (of_scheme_sheaf_lem_231 hC').genericPoint
  exact h1.trans (h3.trans ((congrArg (aux_sym_9990 T.ideal) hg).trans h2.symm))

theorem aux_sym_10240 (h_step_702 : AuxNs4130.{u}) (T : AuxNs6492.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : AuxNs526 T)
    (hT' : AuxNs526 (T.aux_sym_4451 Y k' q g))
    (hP : AuxNs4614 T Y k' q g) :
    sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary = 0 ∨
      (aux_sym_110 T.ideal T.mult T.boundary).Le
        (aux_sym_110 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
          (T.aux_sym_4451 Y k' q g).boundary) := by
  by_cases h_step_51736 : sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
      (T.aux_sym_4451 Y k' q g).boundary = 0
  · exact Or.inl h_step_51736
  refine Or.inr ?_
  obtain ⟨h0, hle⟩ := ne_zero_of_scheme_lem h_step_702 T Y k' q g hT hT' hP h_step_51736
  rw [aux_sym_1922, list_iff_of_scheme_sheaf_lem]
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl (Or.inl hlt)
  have h_step_43617 := le_of_scheme_lem_9 h_step_702 T Y k' q g hT hT' hP heq.symm h0
  rcases lt_or_eq_of_le h_step_43617 with h_step_52370 | h_step_47120
  · exact Or.inl (Or.inr ⟨heq, Or.inl h_step_52370⟩)
  have h_step_47141 := finset_list_lt_lem h_step_702 hT h0
  have h_step_15168 := finset_list_lt_lem h_step_702 hT' h_step_51736
  have h_step_41205 : ∃ C : Set ↥Y,
      sheafFinsetCardDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary
        (sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
          (T.aux_sym_4451 Y k' q g).boundary)
        (sheafFinsetListDef_2 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
          (T.aux_sym_4451 Y k' q g).boundary) C ∧
        sheafDef_15 (T.aux_sym_4451 Y k' q g).ideal C =
          auxDef_4097 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
            (T.aux_sym_4451 Y k' q g).boundary := And.left h_step_15168
  obtain ⟨C', h_step_13403, h_step_53412⟩ := h_step_41205
  have h_step_17881 : C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary
      (sheafFinsetListDef_2 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary) := And.left (And.right h_step_13403)
  have h_step_3099 : ((T.aux_sym_4451 Y k' q g).mult : ℕ∞) ≤
      sheafDef_15 (T.aux_sym_4451 Y k' q g).ideal C' := And.right (And.right h_step_13403)
  have hex : ∃ B : Finset (Fin T.boundary.length),
      Finset.image (schemeDef_133 T Y k' q g) B =
          sheafFinsetListDef_2 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
            (T.aux_sym_4451 Y k' q g).boundary ∧
        B.card = (sheafFinsetListDef_2 (T.aux_sym_4451 Y k' q g).ideal
          (T.aux_sym_4451 Y k' q g).mult (T.aux_sym_4451 Y k' q g).boundary).card := by
    refine ⟨Finset.image (schemeDef_239 T Y k' q g)
      (sheafFinsetListDef_2 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary), ?_, ?_⟩
    · rw [Finset.image_image]
      have hcomp : (schemeDef_133 T Y k' q g) ∘ (schemeDef_239 T Y k' q g) = id :=
        funext (eq_of_scheme_lem_98 T Y k' q g)
      rw [hcomp, Finset.image_id]
    · exact Finset.card_image_of_injective _ (injective_of_scheme_lem_7 T Y k' q g)
  obtain ⟨B, h_step_46726, h_step_17621⟩ := hex
  have h_step_33645 : C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary
      (Finset.image (schemeDef_133 T Y k' q g) B) := by
    rw [h_step_46726]
    exact h_step_17881
  obtain ⟨C, hC, -, h_step_5847⟩ := hP.finset_fld_4 B C' h_step_33645
  have h_step_7761 : sheafDef_15 (T.aux_sym_4451 Y k' q g).ideal C' = sheafDef_15 T.ideal C :=
    eq_of_scheme_finset_lem_2 T Y k' q g hP B C' C h_step_33645 hC h_step_5847
  have h_step_21567 : B.card = sheafFinsetListDef_4 T.ideal T.mult T.boundary := by
    rw [h_step_17621, card_eq_lem_95 h_step_702 hT' h_step_51736]
    exact heq.symm
  have h_step_29252 : (T.mult : ℕ∞) ≤ sheafDef_15 T.ideal C := by
    rw [← h_step_7761]
    exact h_step_3099
  have h_step_48282 : sheafDef_15 T.ideal C = auxDef_4097 T.ideal T.mult T.boundary := by
    rw [← h_step_7761, h_step_53412]
    exact h_step_47120
  have h_step_42652 : auxDef_13083 T.ideal T.mult T.boundary B :=
    Exists.intro C (And.intro (And.intro h_step_21567 (And.intro hC h_step_29252)) h_step_48282)
  have h_step_1841 := And.right h_step_47141 B h_step_42652
  have aux_sym_2720 : listDef_79 (sheafFinsetListDef_2 (T.aux_sym_4451 Y k' q g).ideal
      (T.aux_sym_4451 Y k' q g).mult (T.aux_sym_4451 Y k' q g).boundary) =
      listDef_79 B := by
    rw [← h_step_46726]
    exact finset_eq_of_scheme_lem T Y k' q g B
  rcases trichotomous_of (List.Lex (· < ·))
      (listDef_79 (sheafFinsetListDef_2 T.ideal T.mult T.boundary))
      (listDef_79 (sheafFinsetListDef_2 (T.aux_sym_4451 Y k' q g).ideal
        (T.aux_sym_4451 Y k' q g).mult (T.aux_sym_4451 Y k' q g).boundary)) with
    h_step_20954 | h_step_45151 | h_step_20954
  · exact Or.inl (Or.inr ⟨heq, Or.inr ⟨h_step_47120.symm, h_step_20954⟩⟩)
  · exact Or.inr ⟨heq, h_step_47120.symm, h_step_45151⟩
  · rw [aux_sym_2720] at h_step_20954
    exact absurd h_step_20954 h_step_1841

theorem finset_of_scheme_lem (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u)
    [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme)
    (h : listDef_79 (sheafFinsetListDef_2 T.ideal T.mult T.boundary) =
      listDef_79 (sheafFinsetListDef_2 (T.aux_sym_4451 Y k' q g).ideal
        (T.aux_sym_4451 Y k' q g).mult (T.aux_sym_4451 Y k' q g).boundary)) :
    sheafFinsetListDef_2 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary =
      Finset.image (schemeDef_133 T Y k' q g) (sheafFinsetListDef_2 T.ideal T.mult T.boundary) := by
  apply Finset.ext
  intro j'
  constructor
  · intro hj'
    have hmem : ((j' : ℕ)) ∈ listDef_79 (sheafFinsetListDef_2 (T.aux_sym_4451 Y k' q g).ideal
        (T.aux_sym_4451 Y k' q g).mult (T.aux_sym_4451 Y k' q g).boundary) :=
      (iff_of_finset_lem_64 _ _).2 ⟨j', hj', rfl⟩
    rw [← h] at hmem
    obtain ⟨j, hj, aux_sym_1515⟩ := (iff_of_finset_lem_64 _ _).1 hmem
    refine Finset.mem_image.2 ⟨j, hj, ?_⟩
    apply Fin.val_injective
    rw [eq_of_scheme_lem_213]
    exact aux_sym_1515
  · intro hj'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hj'
    have hmem : ((j : ℕ)) ∈ listDef_79 (sheafFinsetListDef_2 T.ideal T.mult T.boundary) :=
      (iff_of_finset_lem_64 _ _).2 ⟨j, hj, rfl⟩
    rw [h] at hmem
    obtain ⟨aux_sym_4350, hj2, aux_sym_1515⟩ := (iff_of_finset_lem_64 _ _).1 hmem
    have h_step_52699 : aux_sym_4350 = schemeDef_133 T Y k' q g j := by
      apply Fin.val_injective
      rw [eq_of_scheme_lem_213]
      exact aux_sym_1515
    rwa [h_step_52699] at hj2

private theorem eq_of_scheme_sheaf_lem_316 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (J J' : Finset (Fin L.length)) (𝒞 𝒞' : Set (Set ↥Y)) (aux_sym_5952 : J = J') (h𝒞 : 𝒞 = 𝒞')
    (aux_sym_9255 : IsOpen (⇑(sheafFinsetListDef L J).subschemeι ⁻¹' ⋃₀ 𝒞))
    (h_step_39707 : IsOpen (⇑(sheafFinsetListDef L J').subschemeι ⁻¹' ⋃₀ 𝒞')) :
    schemeSheafFinsetDef_4 L J 𝒞 aux_sym_9255 = schemeSheafFinsetDef_4 L J' 𝒞' h_step_39707 := by
  subst aux_sym_5952
  subst h𝒞
  rfl

theorem comap_of_scheme_finset_lem_4 (h_step_702 : AuxNs4130.{u}) (T : AuxNs6492.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : AuxNs526 T)
    (hT' : AuxNs526 (T.aux_sym_4451 Y k' q g))
    (hP : AuxNs4614 T Y k' q g)
    (aux_sym_2099 : sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary = sheafFinsetListDef_4 T.ideal T.mult T.boundary)
    (hmax : auxDef_4097 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary = auxDef_4097 T.ideal T.mult T.boundary)
    (hch : sheafFinsetListDef_2 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary =
      Finset.image (schemeDef_133 T Y k' q g) (sheafFinsetListDef_2 T.ideal T.mult T.boundary)) :
    sheafListDef_13 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary =
      (sheafListDef_13 T.ideal T.mult T.boundary).comap g := by
  by_cases h0 : sheafFinsetListDef_4 T.ideal T.mult T.boundary = 0
  · have h_step_51736 : sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary = 0 := by rw [aux_sym_2099]; exact h0
    rw [eq_of_scheme_sheaf_lem_23 _ _ _ h_step_51736]
    rw [eq_of_scheme_sheaf_lem_23 _ _ _ h0]
    exact (Scheme.IdealSheafData.comap_top g).symm
  · have h_step_51736 : sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary ≠ 0 := by rw [aux_sym_2099]; exact h0
    obtain ⟨h_step_39707, heq⟩ := hP.finset_fld_5 (sheafFinsetListDef_2 T.ideal T.mult T.boundary)
      (schemeSheafListDef_46 T.ideal T.mult T.boundary)
      (subset_of_scheme_sheaf_lem_2 T.ideal T.mult T.boundary)
      (i_union_lem_6 h_step_702 hT)
    have h_step_55044 : schemeSheafListDef_46 (T.aux_sym_4451 Y k' q g).ideal
          (T.aux_sym_4451 Y k' q g).mult (T.aux_sym_4451 Y k' q g).boundary =
        {C' | C' ∈ aux_decl_433 (T.aux_sym_4451 Y k' q g).boundary
            (Finset.image (schemeDef_133 T Y k' q g) (sheafFinsetListDef_2 T.ideal T.mult T.boundary)) ∧
          ∃ C ∈ schemeSheafListDef_46 T.ideal T.mult T.boundary, Set.MapsTo (⇑g) C' C} := by
      ext C'
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hmem
        obtain ⟨h_step_30, h_step_53412⟩ := (iff_of_scheme_sheaf_lem_9 _ _ _ C').1 hmem
        obtain ⟨h_step_31267, h_step_17881, h_step_3099⟩ := h_step_30
        rw [hch] at h_step_17881
        refine ⟨h_step_17881, ?_⟩
        obtain ⟨C, hC, hmaps, hgen⟩ :=
          hP.finset_fld_4 (sheafFinsetListDef_2 T.ideal T.mult T.boundary) C' h_step_17881
        have h_step_26621 : sheafDef_15 (T.aux_sym_4451 Y k' q g).ideal C' = sheafDef_15 T.ideal C :=
          eq_of_scheme_finset_lem_2 T Y k' q g hP
            (sheafFinsetListDef_2 T.ideal T.mult T.boundary) C' C h_step_17881 hC hgen
        refine ⟨C, (iff_of_scheme_sheaf_lem_9 _ _ _ C).2
          ⟨⟨card_eq_lem_95 h_step_702 hT h0, hC, ?_⟩, ?_⟩, hmaps⟩
        · rw [← h_step_26621]
          exact h_step_3099
        · rw [← h_step_26621, h_step_53412]
          exact hmax
      · rintro ⟨h_step_17881, C, h_step_27394, hmaps⟩
        obtain ⟨h_step_53524, h_step_27376⟩ := (iff_of_scheme_sheaf_lem_9 _ _ _ C).1 h_step_27394
        obtain ⟨h_step_18668, h_step_27299, h_step_29252⟩ := h_step_53524
        obtain ⟨C₀, hC₀, h_step_55768, hgen⟩ :=
          hP.finset_fld_4 (sheafFinsetListDef_2 T.ideal T.mult T.boundary) C' h_step_17881
        obtain ⟨x, hx⟩ := (of_scheme_sheaf_lem_231 h_step_17881).nonempty
        have h_step_17098 : C₀ = C := by
          by_contra aux_sym_8036
          exact Set.disjoint_left.1
            (h_step_702.aux_sym_1748 T hT.valid _ C₀ hC₀ C h_step_27299 aux_sym_8036) (h_step_55768 hx) (hmaps hx)
        have h_step_26621 : sheafDef_15 (T.aux_sym_4451 Y k' q g).ideal C' = sheafDef_15 T.ideal C₀ :=
          eq_of_scheme_finset_lem_2 T Y k' q g hP
            (sheafFinsetListDef_2 T.ideal T.mult T.boundary) C' C₀ h_step_17881 hC₀ hgen
        refine (iff_of_scheme_sheaf_lem_9 _ _ _ C').2
          ⟨⟨card_eq_lem_95 h_step_702 hT' h_step_51736, ?_, ?_⟩, ?_⟩
        · rw [hch]
          exact h_step_17881
        · rw [h_step_26621, h_step_17098]
          exact h_step_29252
        · rw [h_step_26621, h_step_17098, h_step_27376]
          exact hmax.symm
    rw [aux_lem_17968 h_step_702 hT' h_step_51736,
      aux_lem_17968 h_step_702 hT h0, heq]
    exact eq_of_scheme_sheaf_lem_316 _ _ _ _ _ hch h_step_55044 _ _

theorem comap_of_scheme_finset_lem_6 (h_step_702 : AuxNs4130.{u}) (T : AuxNs6492.{u})
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
    (hT : AuxNs526 T)
    (hT' : AuxNs526 (T.aux_sym_1880 Y q g))
    (hP : AuxNs4614 T Y T.base q g)
    (aux_sym_2099 : sheafFinsetListDef_4 (T.aux_sym_1880 Y q g).ideal (T.aux_sym_1880 Y q g).mult
        (T.aux_sym_1880 Y q g).boundary = sheafFinsetListDef_4 T.ideal T.mult T.boundary)
    (hmax : auxDef_4097 (T.aux_sym_1880 Y q g).ideal (T.aux_sym_1880 Y q g).mult
        (T.aux_sym_1880 Y q g).boundary = auxDef_4097 T.ideal T.mult T.boundary)
    (hch : sheafFinsetListDef_2 (T.aux_sym_1880 Y q g).ideal (T.aux_sym_1880 Y q g).mult
        (T.aux_sym_1880 Y q g).boundary =
      Finset.image (schemeDef_173 T Y q g) (sheafFinsetListDef_2 T.ideal T.mult T.boundary)) :
    sheafListDef_13 (T.aux_sym_1880 Y q g).ideal (T.aux_sym_1880 Y q g).mult
        (T.aux_sym_1880 Y q g).boundary =
      (sheafListDef_13 T.ideal T.mult T.boundary).comap g := by
  have aux_sym_10464 : AuxNs526 (T.aux_sym_4451 Y T.base q g) := by
    rw [AuxNs6492.eq_of_scheme_lem_452 T Y q g]
    exact hT'
  exact comap_of_scheme_finset_lem_4 h_step_702 T Y T.base q g hT aux_sym_10464 hP aux_sym_2099 hmax hch

theorem comap_eq_of_scheme_lem (h_step_702 : AuxNs4130.{u}) (T : AuxNs6492.{u})
    (Y : Scheme.{u}) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k'))
    (g : Y ⟶ T.scheme) (hT : AuxNs526 T)
    (hT' : AuxNs526 (T.aux_sym_4451 Y k' q g))
    (hP : AuxNs4614 T Y k' q g)
    (h0 : sheafFinsetListDef_4 T.ideal T.mult T.boundary ≠ 0)
    (h_step_2030 : sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
             (T.aux_sym_4451 Y k' q g).boundary = 0 ∨
        (aux_sym_110 T.ideal T.mult T.boundary).AuxStruct24
          (aux_sym_110 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
            (T.aux_sym_4451 Y k' q g).boundary)) :
    (sheafListDef_13 T.ideal T.mult T.boundary).comap g = ⊤ := by
  refine comap_eq_of_scheme_sheaf_lem_177 g (sheafListDef_13 T.ideal T.mult T.boundary) ?_
  intro y hy
  have hmem : g y ∈ sheafListIUnionDef T.ideal T.mult T.boundary := by
    rw [← aux_lem_31092 h_step_702 hT h0]
    exact hy
  rw [i_union_eq_of_scheme_sheaf_lem, Set.mem_sUnion] at hmem
  obtain ⟨C, h_step_27394, h_step_36038⟩ := hmem
  obtain ⟨h_step_53524, h_step_27376⟩ :=
    (iff_of_scheme_sheaf_lem_9 T.ideal T.mult T.boundary C).1 h_step_27394
  obtain ⟨-, h_step_22649, h_step_29252⟩ := h_step_53524
  obtain ⟨C', h_step_9386, -, hgen⟩ :=
    hP.finset_fld (sheafFinsetListDef_2 T.ideal T.mult T.boundary) C h_step_22649 y h_step_36038
  have h_step_7761 : sheafDef_15 (T.aux_sym_4451 Y k' q g).ideal C' = sheafDef_15 T.ideal C :=
    eq_of_scheme_finset_lem_2 T Y k' q g hP
      (sheafFinsetListDef_2 T.ideal T.mult T.boundary) C' C h_step_9386 h_step_22649 hgen
  have hinj : Function.Injective (schemeDef_133 T Y k' q g) :=
    (of_scheme_lem_285 T Y k' q g).injective
  have h_step_24792 : (Finset.image (schemeDef_133 T Y k' q g)
      (sheafFinsetListDef_2 T.ideal T.mult T.boundary)).card
      = sheafFinsetListDef_4 T.ideal T.mult T.boundary := by
    rw [Finset.card_image_of_injective _ hinj]
    exact card_eq_lem_95 h_step_702 hT h0
  have h_step_3099 : ((T.aux_sym_4451 Y k' q g).mult : ℕ∞)
      ≤ sheafDef_15 (T.aux_sym_4451 Y k' q g).ideal C' := by
    rw [h_step_7761]
    exact h_step_29252
  have h_step_13403 : sheafFinsetCardDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
      (T.aux_sym_4451 Y k' q g).boundary (sheafFinsetListDef_4 T.ideal T.mult T.boundary)
      (Finset.image (schemeDef_133 T Y k' q g) (sheafFinsetListDef_2 T.ideal T.mult T.boundary)) C' :=
    ⟨h_step_24792, h_step_9386, h_step_3099⟩
  have aux_sym_3753 : 1 ≤ sheafFinsetListDef_4 T.ideal T.mult T.boundary := Nat.pos_of_ne_zero h0
  have hspec := finset_le_of_scheme_sheaf_lem_2 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
      (T.aux_sym_4451 Y k' q g).boundary
      ⟨sheafFinsetListDef_4 T.ideal T.mult T.boundary, aux_sym_3753,
        Finset.image (schemeDef_133 T Y k' q g) (sheafFinsetListDef_2 T.ideal T.mult T.boundary), C',
        h_step_13403⟩
  have hle : sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
      (T.aux_sym_4451 Y k' q g).boundary ≤ sheafFinsetListDef_4 T.ideal T.mult T.boundary :=
    hspec.2.2 _ aux_sym_3753 _ _ h_step_13403
  have h_step_6586 := hspec.1
  rcases h_step_2030 with aux_sym_6647 | hlt
  · omega
  rw [list_iff_of_scheme_sheaf_lem] at hlt
  have h_step_51736 : sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
      (T.aux_sym_4451 Y k' q g).boundary ≠ 0 := by omega
  rcases hlt with hml | ⟨h_step_47120, h_step_12352⟩
  · omega
  have h_step_6348 : sheafFinsetCardDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
      (T.aux_sym_4451 Y k' q g).boundary
      (sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary)
      (Finset.image (schemeDef_133 T Y k' q g) (sheafFinsetListDef_2 T.ideal T.mult T.boundary)) C' := by
    rw [← h_step_47120]
    exact h_step_13403
  have h_step_53412 : sheafDef_15 (T.aux_sym_4451 Y k' q g).ideal C'
      = auxDef_4097 T.ideal T.mult T.boundary := by
    rw [h_step_7761]
    exact h_step_27376
  rcases h_step_12352 with hmax | ⟨h_step_48077, h_step_20954⟩
  · have hb := (finset_le_lem_14 h_step_702 hT' h_step_51736).2.1 _ _ h_step_6348
    rw [h_step_53412] at hb
    exact absurd hmax (not_lt.mpr hb)
  have h_step_6270 : auxDef_13083 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
      (T.aux_sym_4451 Y k' q g).boundary
      (Finset.image (schemeDef_133 T Y k' q g) (sheafFinsetListDef_2 T.ideal T.mult T.boundary)) :=
    ⟨C', h_step_6348, h_step_53412.trans h_step_48077⟩
  have hnot := (finset_list_lt_lem h_step_702 hT' h_step_51736).2 _ h_step_6270
  rw [finset_eq_of_scheme_lem T Y k' q g (sheafFinsetListDef_2 T.ideal T.mult T.boundary)] at hnot
  exact hnot h_step_20954

theorem eq_zero_of_scheme_comap_lem (h_step_702 : AuxNs4130.{u})
    (T : AuxNs6492.{u}) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) (hT : AuxNs526 T)
    (hT' : AuxNs526 (T.aux_sym_4451 Y k' q g))
    (hP : AuxNs4614 T Y k' q g)
    (htop : (sheafListDef_13 T.ideal T.mult T.boundary).comap g = ⊤) :
    (aux_sym_110 T.ideal T.mult T.boundary).AuxStruct24
        (aux_sym_110 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
          (T.aux_sym_4451 Y k' q g).boundary) ∨
      sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
        (T.aux_sym_4451 Y k' q g).boundary = 0 := by
  by_cases h_step_51736 : sheafFinsetListDef_4 (T.aux_sym_4451 Y k' q g).ideal (T.aux_sym_4451 Y k' q g).mult
      (T.aux_sym_4451 Y k' q g).boundary = 0
  · exact Or.inr h_step_51736
  refine Or.inl ?_
  rcases aux_sym_10240 h_step_702 T Y k' q g hT hT' hP with h | hle
  · exact absurd h h_step_51736
  rcases (aux_sym_1922 T.ideal T.mult T.boundary (T.aux_sym_4451 Y k' q g).ideal
      (T.aux_sym_4451 Y k' q g).mult (T.aux_sym_4451 Y k' q g).boundary).mp hle with
    hlt | ⟨aux_sym_2099, hmax, aux_sym_2720⟩
  · exact hlt
  exfalso
  have hch := finset_of_scheme_lem T Y k' q g aux_sym_2720
  have hc := comap_of_scheme_finset_lem_4 h_step_702 T Y k' q g hT hT' hP aux_sym_2099.symm hmax.symm hch
  rw [htop] at hc
  exact aux_ne_lem_211 h_step_702 hT' h_step_51736 hc

theorem of_scheme_lem_347 (h_step_702 : AuxNs4130.{u})
    (H : ∀ (T : AuxNs6492.{u}), AuxNs526 T →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
        AuxNs526 (T.aux_sym_1880 Y q h) →
        AuxNs4614 T Y T.base q h) :
    schemeComapDef_2.{u} := by
  intro T hT Y q h aux_sym_4595 hq hT'
  have : AlgebraicGeometry.Smooth h := aux_sym_4595
  have aux_sym_10464 : AuxNs526 (T.aux_sym_4451 Y T.base q h) := by
    rw [AuxNs6492.eq_of_scheme_lem_452 T Y q h]
    exact hT'
  have hP : AuxNs4614 T Y T.base q h := H T hT Y q h hq hT'
  refine ⟨aux_sym_10240 h_step_702 T Y T.base q h hT aux_sym_10464 hP, ?_, ?_⟩
  · rintro ⟨hrank, h_step_709, h_step_32738⟩
    have aux_sym_2099 : sheafFinsetListDef_4 (T.aux_sym_4451 Y T.base q h).ideal (T.aux_sym_4451 Y T.base q h).mult
        (T.aux_sym_4451 Y T.base q h).boundary = sheafFinsetListDef_4 T.ideal T.mult T.boundary := hrank.symm
    have hmax : auxDef_4097 (T.aux_sym_4451 Y T.base q h).ideal (T.aux_sym_4451 Y T.base q h).mult
        (T.aux_sym_4451 Y T.base q h).boundary = auxDef_4097 T.ideal T.mult T.boundary := h_step_709.symm
    have hch : sheafFinsetListDef_2 (T.aux_sym_4451 Y T.base q h).ideal
        (T.aux_sym_4451 Y T.base q h).mult (T.aux_sym_4451 Y T.base q h).boundary =
        Finset.image (schemeDef_133 T Y T.base q h) (sheafFinsetListDef_2 T.ideal T.mult T.boundary) :=
      finset_of_scheme_lem T Y T.base q h h_step_32738
    exact comap_of_scheme_finset_lem_4 h_step_702 T Y T.base q h hT aux_sym_10464 hP aux_sym_2099 hmax hch
  · intro htop
    exact eq_zero_of_scheme_comap_lem h_step_702 T Y T.base q h hT aux_sym_10464 hP htop

end AuxNs982

end AuxNs6572

end
