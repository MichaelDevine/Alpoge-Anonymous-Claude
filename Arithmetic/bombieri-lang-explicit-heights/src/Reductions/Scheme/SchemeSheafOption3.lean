import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafOptionLe
import Reductions.Scheme.SchemeSheafFinsetEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem of_scheme_lem_116 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    IsIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) := by
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  infer_instance

def schemeDef_289 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    Scheme.Opens.toScheme ((Opens.map e.hom.base).obj U) ≅ Scheme.Opens.toScheme U :=
  letI := of_scheme_lem_116 e U
  asIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl)

@[simp]
theorem eq_of_scheme_lem_342 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (schemeDef_289 e U).hom = e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl :=
  rfl

def schemeSheafOptionDef : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
      (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (h_step_3418 : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
      (_hH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        schemeSheafDef_14 ((U z hz).ι ≫ p) (H z hz))
      (h_step_11349 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (h_step_13521 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (H z hz).subscheme.IdealSheafData)
      (h_step_1877 : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = Option.none →
        IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
          ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)))
      (h_step_43375 : ∀ (z : ↥W) (hz : z ∈ Z.support) (aux_sym_1383 : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some aux_sym_1383 → AuxNs2963 aux_sym_1383)
      (h_step_38148 : ∀ (z : ↥W) (hz : z ∈ Z.support) (aux_sym_1383 : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some aux_sym_1383 →
          ∀ x : ↥(H z hz).subscheme,
            ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
              ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
                aux_sym_1383.comap V.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V.ι)
      (h_step_14756 : ∀ (z : ↥W) (hz : z ∈ Z.support) (aux_sym_1383 : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some aux_sym_1383 →
          AuxNs3813 (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) aux_sym_1383 μ
            (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
            ((Z.comap (U z hz).ι).comap (H z hz).subschemeι))
      (h_step_34889 : ∀ (z : ↥W) (hz : z ∈ Z.support) (aux_sym_1383 : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some aux_sym_1383 →
          ∀ (X : Scheme.{u}) (f : X ≅ (H z hz).subscheme),
            AuxNs3813 X (f.hom ≫ (H z hz).subschemeι ≫ (U z hz).ι ≫ p) (aux_sym_1383.comap f.hom) μ
              (⇑f.hom.base ⁻¹' (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem))
              (((Z.comap (U z hz).ι).comap (H z hz).subschemeι).comap f.hom))
      (W' : Scheme.{u}) (e : W' ≅ W),
    AuxNs1066 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom)

private theorem comap_eq_of_scheme_sheaf_lem_32 {X Y : Scheme.{u}} (e : X ≅ Y) (Z : Y.IdealSheafData) :
    ((Z.comap e.hom).support : Set ↥X) = ⇑e.hom.base ⁻¹' (Z.support : Set ↥Y) := by
  ext x
  simp

private theorem eq_of_scheme_lem_261 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (S : Set ↥C) :
    ⇑f.base ⁻¹' (⇑g.base ⁻¹' S) = ⇑(f ≫ g).base ⁻¹' S := by
  ext x
  simp

private theorem scheme_eq_lem_39 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (schemeDef_289 e U).hom ≫ U.ι = Scheme.Opens.ι ((Opens.map e.hom.base).obj U) ≫ e.hom := by
  rw [eq_of_scheme_lem_342, Scheme.Hom.resLE_comp_ι]

private theorem scheme_lem_4 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (U : Y.Opens) :
    (schemeDef_289 e U).hom ≫ (U.ι ≫ q) =
      Scheme.Opens.ι ((Opens.map e.hom.base).obj U) ≫ (e.hom ≫ q) := by
  rw [← Category.assoc, scheme_eq_lem_39, Category.assoc]

private theorem scheme_comap_of_sheaf_lem_11 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) (I : Y.IdealSheafData) :
    (I.comap U.ι).comap (schemeDef_289 e U).hom =
      (I.comap e.hom).comap (Scheme.Opens.ι ((Opens.map e.hom.base).obj U)) := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, scheme_eq_lem_39]

private theorem scheme_lem_79 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) (Mem : Set ↥Y) :
    ⇑(schemeDef_289 e U).hom.base ⁻¹' (⇑U.ι.base ⁻¹' Mem) =
      ⇑(Scheme.Opens.ι ((Opens.map e.hom.base).obj U)).base ⁻¹' (⇑e.hom.base ⁻¹' Mem) := by
  rw [eq_of_scheme_lem_261, eq_of_scheme_lem_261, scheme_eq_lem_39]

private theorem of_scheme_sheaf_lem_13 {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {I I' : W.IdealSheafData} {m : ℕ}
    {Mem h_step_8331 : Set ↥W} {Z Z' : W.IdealSheafData} (hp : p = p') (hI : I = I')
    (h_step_18265 : Mem = h_step_8331) (aux_sym_5944 : Z = Z') (h : AuxNs3813 W p I m Mem Z) :
    AuxNs3813 W p' I' m h_step_8331 Z' := by
  subst hp
  subst hI
  subst h_step_18265
  subst aux_sym_5944
  exact h

private theorem of_scheme_sheaf_lem_138 {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N N' : W.IdealSheafData} {μ : ℕ}
    {Mem h_step_8331 : Set ↥W} {Z Z' : W.IdealSheafData} (hp : p = p') (hN : N = N')
    (h_step_18265 : Mem = h_step_8331) (aux_sym_5944 : Z = Z') (h : AuxNs1066 W p N μ Mem Z) :
    AuxNs1066 W p' N' μ h_step_8331 Z' := by
  subst hp
  subst hN
  subst h_step_18265
  subst aux_sym_5944
  exact h

private theorem comap_of_scheme_sheaf_lem_20 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) (W' : Scheme.{u}) (e : W' ≅ W) :
    AuxNs3813 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine AuxNs3813.ctorSchemeSheaf_3 ?_
  rw [comap_eq_of_scheme_sheaf_lem_32 e Z]
  exact Set.preimage_mono h

private theorem comap_of_scheme_sheaf_lem_111 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) (W' : Scheme.{u}) (e : W' ≅ W) :
    AuxNs3813 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  AuxNs3813.aux_sym_9646 hm

private theorem comap_of_scheme_sheaf_lem_34 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (M N : W.IdealSheafData) (μ : ℕ) (hI : I = M * N)
    (hM : (M.support : Set ↥W) ⊆ Mem) (h_step_53620 : m ≤ μ)
    (aux_sym_5944 : (Z.support : Set ↥W) ⊆ aux_sym_2398 N μ) (h_step_24463 : AuxNs1066 W p N μ Mem Z)
    (ih : ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      AuxNs1066 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    AuxNs3813 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine AuxNs3813.ctorSchemeSheaf_2 (M.comap e.hom) (N.comap e.hom) μ ?_ ?_ h_step_53620 ?_ (ih W' e)
  · rw [hI, Scheme.IdealSheafData.aux_sym_10190]
  · rw [comap_eq_of_scheme_sheaf_lem_32 e M]
    exact Set.preimage_mono hM
  · rw [comap_eq_of_scheme_sheaf_lem_32 e Z, comap_eq_of_scheme_sheaf_lem_22 e N μ]
    exact Set.preimage_mono aux_sym_5944

private theorem comap_of_scheme_sheaf_lem_95 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (h_step_24463 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      AuxNs3813 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (X : Scheme.{u}) (f : X ≅ (U z hz).toScheme),
      AuxNs3813 X (f.hom ≫ ((U z hz).ι ≫ p)) ((I.comap (U z hz).ι).comap f.hom) m
        (⇑f.hom.base ⁻¹' (⇑(U z hz).ι.base ⁻¹' Mem)) ((Z.comap (U z hz).ι).comap f.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    AuxNs3813 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine AuxNs3813.localize
    (fun z' hz' =>
      (Opens.map e.hom.base).obj
        (U (e.hom.base z') (by rwa [Scheme.IdealSheafData.comap_of_sheaf_lem_21] at hz')))
    (fun z' hz' => ?_) ?_
  · exact hU (e.hom.base z') (by rwa [Scheme.IdealSheafData.comap_of_sheaf_lem_21] at hz')
  · intro z' hz'
    have hz : e.hom.base z' ∈ Z.support := by
      rwa [Scheme.IdealSheafData.comap_of_sheaf_lem_21] at hz'
    exact of_scheme_sheaf_lem_13 (scheme_lem_4 p e (U (e.hom.base z') hz))
      (scheme_comap_of_sheaf_lem_11 e (U (e.hom.base z') hz) I)
      (scheme_lem_79 e (U (e.hom.base z') hz) Mem)
      (scheme_comap_of_sheaf_lem_11 e (U (e.hom.base z') hz) Z)
      (ih (e.hom.base z') hz _ (schemeDef_289 e (U (e.hom.base z') hz)))

private theorem comap_of_scheme_sheaf_lem_113 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) (W' : Scheme.{u}) (e : W' ≅ W) :
    AuxNs1066 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine AuxNs1066.ctorSchemeSheaf_3 ?_
  rw [comap_eq_of_scheme_sheaf_lem_32 e Z]
  exact Set.preimage_mono h

private theorem comap_of_scheme_sheaf_lem_102 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h_step_53620 : 2 ≤ μ) (W' : Scheme.{u}) (e : W' ≅ W) :
    AuxNs1066 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  AuxNs1066.aux_sym_9646 h_step_53620

private theorem comap_of_scheme_sheaf_lem_109 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (h_step_24463 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      AuxNs1066 (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (X : Scheme.{u}) (f : X ≅ (U z hz).toScheme),
      AuxNs1066 X (f.hom ≫ ((U z hz).ι ≫ p)) ((N.comap (U z hz).ι).comap f.hom) μ
        (⇑f.hom.base ⁻¹' (⇑(U z hz).ι.base ⁻¹' Mem)) ((Z.comap (U z hz).ι).comap f.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    AuxNs1066 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine AuxNs1066.ctorSchemeSheaf
    (fun z' hz' =>
      (Opens.map e.hom.base).obj
        (U (e.hom.base z') (by rwa [Scheme.IdealSheafData.comap_of_sheaf_lem_21] at hz')))
    (fun z' hz' => ?_) ?_
  · exact hU (e.hom.base z') (by rwa [Scheme.IdealSheafData.comap_of_sheaf_lem_21] at hz')
  · intro z' hz'
    have hz : e.hom.base z' ∈ Z.support := by
      rwa [Scheme.IdealSheafData.comap_of_sheaf_lem_21] at hz'
    exact of_scheme_sheaf_lem_138 (scheme_lem_4 p e (U (e.hom.base z') hz))
      (scheme_comap_of_sheaf_lem_11 e (U (e.hom.base z') hz) N)
      (scheme_lem_79 e (U (e.hom.base z') hz) Mem)
      (scheme_comap_of_sheaf_lem_11 e (U (e.hom.base z') hz) Z)
      (ih (e.hom.base z') hz _ (schemeDef_289 e (U (e.hom.base z') hz)))

private theorem comap_of_scheme_sheaf_lem_42 (hT : schemeSheafOptionDef.{u}) {k : Type u} [Field k]
    (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData)
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
    (hH : ∀ (z : ↥W) (hz : z ∈ Z.support), schemeSheafDef_14 ((U z hz).ι ≫ p) (H z hz))
    (h_step_3066 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
        ((H z hz).support : Set ↥(U z hz).toScheme))
    (h_step_11640 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
        ((H z hz).support : Set ↥(U z hz).toScheme))
    (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (H z hz).subscheme.IdealSheafData)
    (h_step_55074 : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = Option.none →
      IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
        ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)))
    (h_step_53375 : ∀ (z : ↥W) (hz : z ∈ Z.support) (aux_sym_1383 : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some aux_sym_1383 → AuxNs2963 aux_sym_1383)
    (h_step_12252 : ∀ (z : ↥W) (hz : z ∈ Z.support) (aux_sym_1383 : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some aux_sym_1383 →
        ∀ x : ↥(H z hz).subscheme,
          ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
            ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
              aux_sym_1383.comap V.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V.ι)
    (h_step_22327 : ∀ (z : ↥W) (hz : z ∈ Z.support) (aux_sym_1383 : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some aux_sym_1383 →
        AuxNs3813 (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) aux_sym_1383 μ
          (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
          ((Z.comap (U z hz).ι).comap (H z hz).subschemeι))
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (aux_sym_1383 : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some aux_sym_1383 →
        ∀ (X : Scheme.{u}) (f : X ≅ (H z hz).subscheme),
          AuxNs3813 X (f.hom ≫ (H z hz).subschemeι ≫ (U z hz).ι ≫ p) (aux_sym_1383.comap f.hom) μ
            (⇑f.hom.base ⁻¹' (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem))
            (((Z.comap (U z hz).ι).comap (H z hz).subschemeι).comap f.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    AuxNs1066 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  hT k W p N μ Mem Z U hU H hH h_step_3066 h_step_11640 J h_step_55074 h_step_53375 h_step_12252 h_step_22327 ih W' e

private theorem scheme_comap_of_sheaf_lem_22 (hT : schemeSheafOptionDef.{u}) {k : Type u} [Field k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) (h : AuxNs3813 W p I m Mem Z) :
    ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      AuxNs3813 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  @AuxNs3813.rec k _
    (fun W p I m Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      AuxNs3813 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun W p N μ Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      AuxNs1066 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun {W p I m Mem Z} h => comap_of_scheme_sheaf_lem_20 W p I m Mem Z h)
    (fun {W p I m Mem Z} hm => comap_of_scheme_sheaf_lem_111 W p I m Mem Z hm)
    (fun {W p I m Mem Z} M N μ hI hM h_step_53620 aux_sym_5944 h_step_35614 h_step_33523 =>
      comap_of_scheme_sheaf_lem_34 W p I m Mem Z M N μ hI hM h_step_53620 aux_sym_5944 h_step_35614 h_step_33523)
    (fun {W p I m Mem Z} U hU h_step_35614 h_step_33523 =>
      comap_of_scheme_sheaf_lem_95 W p I m Mem Z U hU h_step_35614 h_step_33523)
    (fun {W p N μ Mem Z} h => comap_of_scheme_sheaf_lem_113 W p N μ Mem Z h)
    (fun {W p N μ Mem Z} h_step_53620 => comap_of_scheme_sheaf_lem_102 W p N μ Mem Z h_step_53620)
    (fun {W p N μ Mem Z} U hU h_step_35614 h_step_33523 =>
      comap_of_scheme_sheaf_lem_109 W p N μ Mem Z U hU h_step_35614 h_step_33523)
    (fun {W p N μ Mem Z} U hU H hH h_step_3066 h_step_11640 J h_step_55074 h_step_53375 h_step_12252 h_step_22327 h_step_33523 =>
      comap_of_scheme_sheaf_lem_42 hT W p N μ Mem Z U hU H hH h_step_3066 h_step_11640 J h_step_55074 h_step_53375 h_step_12252
        h_step_22327 h_step_33523)
    W p I m Mem Z h

private theorem scheme_comap_of_sheaf_lem_10 (hT : schemeSheafOptionDef.{u}) {k : Type u} [Field k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) (h : AuxNs1066 W p N μ Mem Z) :
    ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      AuxNs1066 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  @AuxNs1066.rec k _
    (fun W p I m Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      AuxNs3813 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun W p N μ Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      AuxNs1066 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun {W p I m Mem Z} h => comap_of_scheme_sheaf_lem_20 W p I m Mem Z h)
    (fun {W p I m Mem Z} hm => comap_of_scheme_sheaf_lem_111 W p I m Mem Z hm)
    (fun {W p I m Mem Z} M N μ hI hM h_step_53620 aux_sym_5944 h_step_35614 h_step_33523 =>
      comap_of_scheme_sheaf_lem_34 W p I m Mem Z M N μ hI hM h_step_53620 aux_sym_5944 h_step_35614 h_step_33523)
    (fun {W p I m Mem Z} U hU h_step_35614 h_step_33523 =>
      comap_of_scheme_sheaf_lem_95 W p I m Mem Z U hU h_step_35614 h_step_33523)
    (fun {W p N μ Mem Z} h => comap_of_scheme_sheaf_lem_113 W p N μ Mem Z h)
    (fun {W p N μ Mem Z} h_step_53620 => comap_of_scheme_sheaf_lem_102 W p N μ Mem Z h_step_53620)
    (fun {W p N μ Mem Z} U hU h_step_35614 h_step_33523 =>
      comap_of_scheme_sheaf_lem_109 W p N μ Mem Z U hU h_step_35614 h_step_33523)
    (fun {W p N μ Mem Z} U hU H hH h_step_3066 h_step_11640 J h_step_55074 h_step_53375 h_step_12252 h_step_22327 h_step_33523 =>
      comap_of_scheme_sheaf_lem_42 hT W p N μ Mem Z U hU H hH h_step_3066 h_step_11640 J h_step_55074 h_step_53375 h_step_12252
        h_step_22327 h_step_33523)
    W p N μ Mem Z h

theorem AuxNs3813.comap_of_scheme_sheaf_lem_73 (hT : schemeSheafOptionDef.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : AuxNs3813 W p I m Mem Z) :
    AuxNs3813 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  scheme_comap_of_sheaf_lem_22 hT W p I m Mem Z h W' e

theorem AuxNs1066.comap_of_scheme_sheaf_lem_73 (hT : schemeSheafOptionDef.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : AuxNs1066 W p N μ Mem Z) :
    AuxNs1066 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  scheme_comap_of_sheaf_lem_10 hT W p N μ Mem Z h W' e

theorem AuxNs3813.comap_of_scheme_sheaf_lem_70 (hT : schemeSheafOptionDef.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {p' : W' ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (hp : p' = e.hom ≫ p)
    (h : AuxNs3813 W p I m Mem Z) :
    AuxNs3813 W' p' (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  subst hp
  exact AuxNs3813.comap_of_scheme_sheaf_lem_73 hT e h

theorem AuxNs1066.comap_of_scheme_sheaf_lem_70 (hT : schemeSheafOptionDef.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {p' : W' ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (hp : p' = e.hom ≫ p)
    (h : AuxNs1066 W p N μ Mem Z) :
    AuxNs1066 W' p' (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  subst hp
  exact AuxNs1066.comap_of_scheme_sheaf_lem_73 hT e h

end AuxNs6572

end
