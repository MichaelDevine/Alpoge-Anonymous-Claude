import Mathlib
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList35
import Reductions.Scheme.SchemeSheafListEq3
import Reductions.Scheme.SchemeSheafListDefs
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem eq_of_scheme_sheaf_lem_34 {X' X : Scheme.{u}} (f : X' ⟶ X) (Z : X.IdealSheafData) :
    schemeSheafDef_9 f Z ⊤ = ⊤ := by
  have h := comap_le_of_scheme_sheaf_lem_15 f Z (⊤ : X.IdealSheafData)
  have h2 : (⊤ : X'.IdealSheafData) ≤ schemeSheafDef_9 f Z ⊤ := by
    refine le_trans ?_ h
    simp
  exact top_le_iff.mp h2

theorem AuxStruct155.eq_of_scheme_lem_92 {X : Scheme.{u}} (d : AuxStruct155 X) (i : ℕ) :
    d.aux_sym_166 i ⊤ = ⊤ := by
  induction i with
  | zero =>
      rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_41]
      simp
  | succ i ih =>
      rw [AuxStruct155.eq_of_scheme_sheaf_lem_182, ih, eq_of_scheme_sheaf_lem_34]

structure AuxStruct155.AuxNs1630 {X : Scheme.{u}} (s₁ s₂ : AuxStruct155 X) where
  iso : ∀ i : ℕ, i ≤ s₁.length → (s₁.obj i ≅ s₂.obj i)
  length_eq : s₁.length = s₂.length
  fld_2707 : (iso 0 (Nat.zero_le _)).hom ≫ s₂.isoZero.hom = s₁.isoZero.hom
  fld_1358 : ∀ (i : ℕ) (hi : i < s₁.length),
    (iso (i + 1) hi).hom ≫ s₂.map i = s₁.map i ≫ (iso i hi.le).hom
  fld_114 : ∀ (i : ℕ) (hi : i < s₁.length),
    (s₂.center i).comap (iso i hi.le).hom = s₁.center i

def AuxStruct155.AuxNs1630.schemeDef_4 {X : Scheme.{u}} {s₁ s₂ : AuxStruct155 X} (e : s₁.AuxNs1630 s₂) :
    s₁.obj s₁.length ≅ s₂.obj s₂.length :=
  e.iso s₁.length le_rfl ≪≫ eqToIso (congrArg s₂.obj e.length_eq)

private theorem comap_eq_of_scheme_lem_10 {X : Scheme.{u}} (s : AuxStruct155 X) (i : ℕ) :
    (s.center i).comap (Iso.refl (s.obj i)).hom = s.center i := by
  rw [Iso.refl_hom]
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _

def AuxStruct155.schemeDef_198 {X : Scheme.{u}} (s : AuxStruct155 X) : s.AuxNs1630 s where
  iso := fun i _ => Iso.refl (s.obj i)
  length_eq := rfl
  fld_2707 := by rw [Iso.refl_hom, Category.id_comp]
  fld_1358 := fun i _ => by
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  fld_114 := fun i _ => comap_eq_of_scheme_lem_10 s i

structure AuxStruct155.SchemeComapStruct {Y₁ Y₂ : Scheme.{u}} (φ : Y₁ ≅ Y₂)
    (t₁ : AuxStruct155 Y₁) (t₂ : AuxStruct155 Y₂) where
  iso : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i)
  length_eq : t₁.length = t₂.length
  fld_2707 : (iso 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom ≫ φ.hom
  fld_1358 : ∀ (i : ℕ) (hi : i < t₁.length),
    (iso (i + 1) hi).hom ≫ t₂.map i = t₁.map i ≫ (iso i hi.le).hom
  fld_114 : ∀ (i : ℕ) (hi : i < t₁.length),
    (t₂.center i).comap (iso i hi.le).hom = t₁.center i

def AuxStruct155.AuxNs1630.schemeDef_179 {X : Scheme.{u}} {s₁ s₂ : AuxStruct155 X}
    (e : s₁.AuxNs1630 s₂) : AuxStruct155.SchemeComapStruct (Iso.refl X) s₁ s₂ where
  iso := e.iso
  length_eq := e.length_eq
  fld_2707 := by
    rw [Iso.refl_hom, Category.comp_id]
    exact e.fld_2707
  fld_1358 := e.fld_1358
  fld_114 := e.fld_114

private theorem sheaf_list_eq_of_scheme_lem_14 {X : Scheme.{u}} :
    AuxNs6492.schemeSheafListDef_7 ([] : List X.IdealSheafData) = [] := rfl

private theorem sheaf_eq_of_scheme_list_lem {X : Scheme.{u}} (L : List X.IdealSheafData) :
    AuxNs6492.schemeSheafListDef_7 ((⊤ : X.IdealSheafData) :: L)
      = AuxNs6492.schemeSheafListDef_7 L := by
  simp [AuxNs6492.schemeSheafListDef_7]

private theorem eq_of_scheme_sheaf_lem_97 {X : Scheme.{u}} {D : X.IdealSheafData} (h : D ≠ ⊤)
    (L : List X.IdealSheafData) :
    AuxNs6492.schemeSheafListDef_7 (D :: L) = D :: AuxNs6492.schemeSheafListDef_7 L := by
  simp [AuxNs6492.schemeSheafListDef_7, h]

private theorem eq_of_scheme_sheaf_lem_326 {X : Scheme.{u}} {D : X.IdealSheafData} (h : D ≠ ⊤) :
    AuxNs6492.schemeSheafListDef_7 [D] = [D] := by
  rw [eq_of_scheme_sheaf_lem_97 h, sheaf_list_eq_of_scheme_lem_14]

theorem AuxNs6492.eq_of_scheme_sheaf_lem_297 {X : Scheme.{u}}
    (E₁ E₂ : List X.IdealSheafData) (j₁ j₂ : ℕ)
    (hj₁ : j₁ < E₁.length) (hj₂ : j₂ < E₂.length)
    (h₁ : E₁[j₁]'hj₁ ≠ ⊤) (h₂ : E₂[j₂]'hj₂ ≠ ⊤)
    (h : AuxNs6492.AuxNs1775 (E₁.take (j₁ + 1)) (E₂.take (j₂ + 1))) :
    AuxNs6492.AuxNs1775 (E₁.take j₁) (E₂.take j₂) ∧ E₁[j₁]'hj₁ = E₂[j₂]'hj₂ := by
  rw [AuxNs6492.iff_of_scheme_sheaf_lem_17] at h
  have ht₁ : E₁.take (j₁ + 1) = E₁.take j₁ ++ [E₁[j₁]'hj₁] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj₁]
    simp
  have ht₂ : E₂.take (j₂ + 1) = E₂.take j₂ ++ [E₂[j₂]'hj₂] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj₂]
    simp
  rw [ht₁, ht₂, AuxNs6492.eq_of_scheme_sheaf_lem_313, AuxNs6492.eq_of_scheme_sheaf_lem_313,
    eq_of_scheme_sheaf_lem_326 h₁, eq_of_scheme_sheaf_lem_326 h₂] at h
  obtain ⟨hA, hB⟩ := List.append_inj' h rfl
  refine ⟨?_, ?_⟩
  · rw [AuxNs6492.iff_of_scheme_sheaf_lem_17]
    exact hA
  · simpa using hB

theorem AuxNs6492.sheaf_list_of_scheme_lem_4 {X : Scheme.{u}}
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length) (h : E[j]'hj ≠ ⊤) :
    ¬ AuxNs6492.AuxNs1775 ([] : List X.IdealSheafData) (E.take (j + 1)) := by
  intro h_step_12015
  rw [AuxNs6492.iff_of_scheme_sheaf_lem_17] at h_step_12015
  have ht : E.take (j + 1) = E.take j ++ [E[j]'hj] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    simp
  rw [ht, AuxNs6492.eq_of_scheme_sheaf_lem_313, eq_of_scheme_sheaf_lem_326 h,
    sheaf_list_eq_of_scheme_lem_14] at h_step_12015
  have hlen := congrArg List.length h_step_12015
  simp [List.length_append] at hlen

end AuxNs6572

end
