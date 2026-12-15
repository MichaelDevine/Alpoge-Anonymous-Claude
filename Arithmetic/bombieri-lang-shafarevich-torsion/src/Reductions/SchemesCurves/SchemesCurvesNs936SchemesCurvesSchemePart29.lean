import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs542
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart50
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_prop_of_scheme_lem_186 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    IsIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) := by
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  infer_instance

def schemeSchemeDef_62 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    Scheme.Opens.toScheme ((Opens.map e.hom.base).obj U) ≅ Scheme.Opens.toScheme U :=
  letI := schemes_curves_prop_of_scheme_lem_186 e U
  asIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl)

@[simp]
theorem schemes_curves_eq_of_scheme_lem_752 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (schemeSchemeDef_62 e U).hom = e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl :=
  rfl

def IdealSuppSchemeStruct6 : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
      (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (h_closed_hyp_8 : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
      (_hH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        IsIdealSchemePropPred2 ((U z hz).ι ≫ p) (H z hz))
      (h_step_hyp_12844 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (h_step_hyp_15304 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (H z hz).subscheme.IdealSheafData)
      (h_step_hyp_2178 : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = Option.none →
        IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
          ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)))
      (h_step_hyp_49024 : ∀ (z : ↥W) (hz : z ∈ Z.support) (CoreArithmeticNs598 : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some CoreArithmeticNs598 → SchemesCurvesNs420 CoreArithmeticNs598)
      (h_step_hyp_43202 : ∀ (z : ↥W) (hz : z ∈ Z.support) (CoreArithmeticNs598 : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some CoreArithmeticNs598 →
          ∀ x : ↥(H z hz).subscheme,
            ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
              ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
                CoreArithmeticNs598.comap V.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V.ι)
      (h_step_hyp_16750 : ∀ (z : ↥W) (hz : z ∈ Z.support) (CoreArithmeticNs598 : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some CoreArithmeticNs598 →
          SchemesCurvesNs542 (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) CoreArithmeticNs598 μ
            (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
            ((Z.comap (U z hz).ι).comap (H z hz).subschemeι))
      (h_step_hyp_39490 : ∀ (z : ↥W) (hz : z ∈ Z.support) (CoreArithmeticNs598 : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some CoreArithmeticNs598 →
          ∀ (X : Scheme.{u}) (f : X ≅ (H z hz).subscheme),
            SchemesCurvesNs542 X (f.hom ≫ (H z hz).subschemeι ≫ (U z hz).ι ≫ p) (CoreArithmeticNs598.comap f.hom) μ
              (⇑f.hom.base ⁻¹' (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem))
              (((Z.comap (U z hz).ι).comap (H z hz).subschemeι).comap f.hom))
      (W' : Scheme.{u}) (e : W' ≅ W),
    SchemesCurvesNs130 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom)

private theorem supp_eq_of_ideal_scheme_lem_12 {X Y : Scheme.{u}} (e : X ≅ Y) (Z : Y.IdealSheafData) :
    ((Z.comap e.hom).support : Set ↥X) = ⇑e.hom.base ⁻¹' (Z.support : Set ↥Y) := by
  ext x
  simp

private theorem schemes_curves_eq_of_scheme_lem_570 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (S : Set ↥C) :
    ⇑f.base ⁻¹' (⇑g.base ⁻¹' S) = ⇑(f ≫ g).base ⁻¹' S := by
  ext x
  simp

private theorem scheme_eq_lem_158 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (schemeSchemeDef_62 e U).hom ≫ U.ι = Scheme.Opens.ι ((Opens.map e.hom.base).obj U) ≫ e.hom := by
  rw [schemes_curves_eq_of_scheme_lem_752, Scheme.Hom.resLE_comp_ι]

private theorem scheme_eq_lem_16 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (U : Y.Opens) :
    (schemeSchemeDef_62 e U).hom ≫ (U.ι ≫ q) =
      Scheme.Opens.ι ((Opens.map e.hom.base).obj U) ≫ (e.hom ≫ q) := by
  rw [← Category.assoc, scheme_eq_lem_158, Category.assoc]

private theorem scheme_eq_of_ideal_lem_24 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) (I : Y.IdealSheafData) :
    (I.comap U.ι).comap (schemeSchemeDef_62 e U).hom =
      (I.comap e.hom).comap (Scheme.Opens.ι ((Opens.map e.hom.base).obj U)) := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, scheme_eq_lem_158]

private theorem scheme_eq_lem_256 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) (Mem : Set ↥Y) :
    ⇑(schemeSchemeDef_62 e U).hom.base ⁻¹' (⇑U.ι.base ⁻¹' Mem) =
      ⇑(Scheme.Opens.ι ((Opens.map e.hom.base).obj U)).base ⁻¹' (⇑e.hom.base ⁻¹' Mem) := by
  rw [schemes_curves_eq_of_scheme_lem_570, schemes_curves_eq_of_scheme_lem_570, scheme_eq_lem_158]

private theorem schemes_curves_prop_of_ideal_scheme_lem_22 {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {I I' : W.IdealSheafData} {m : ℕ}
    {Mem h_subset_hyp_44 : Set ↥W} {Z Z' : W.IdealSheafData} (hp : p = p') (hI : I = I')
    (h_mem_hyp_1476 : Mem = h_subset_hyp_44) (IsConvexMeasureExistsPred82 : Z = Z') (h : SchemesCurvesNs542 W p I m Mem Z) :
    SchemesCurvesNs542 W p' I' m h_subset_hyp_44 Z' := by
  subst hp
  subst hI
  subst h_mem_hyp_1476
  subst IsConvexMeasureExistsPred82
  exact h

private theorem schemes_curves_prop_of_ideal_scheme_lem_262 {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N N' : W.IdealSheafData} {μ : ℕ}
    {Mem h_subset_hyp_44 : Set ↥W} {Z Z' : W.IdealSheafData} (hp : p = p') (hN : N = N')
    (h_mem_hyp_1476 : Mem = h_subset_hyp_44) (IsConvexMeasureExistsPred82 : Z = Z') (h : SchemesCurvesNs130 W p N μ Mem Z) :
    SchemesCurvesNs130 W p' N' μ h_subset_hyp_44 Z' := by
  subst hp
  subst hN
  subst h_mem_hyp_1476
  subst IsConvexMeasureExistsPred82
  exact h

private theorem schemes_curves_prop_of_ideal_supp_lem_14 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) (W' : Scheme.{u}) (e : W' ≅ W) :
    SchemesCurvesNs542 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine SchemesCurvesNs542.val_fld_2724 ?_
  rw [supp_eq_of_ideal_scheme_lem_12 e Z]
  exact Set.preimage_mono h

private theorem schemes_curves_prop_of_ideal_scheme_lem_572 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) (W' : Scheme.{u}) (e : W' ≅ W) :
    SchemesCurvesNs542 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  SchemesCurvesNs542.abs_le_lem_2164 hm

private theorem schemes_curves_prop_of_ideal_supp_lem_22 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (M N : W.IdealSheafData) (μ : ℕ) (hI : I = M * N)
    (hM : (M.support : Set ↥W) ⊆ Mem) (h_eq_hyp_9392 : m ≤ μ)
    (IsConvexMeasureExistsPred82 : (Z.support : Set ↥W) ⊆ IsIdealAbsIdealIffPred2 N μ) (h_step_hyp_27668 : SchemesCurvesNs130 W p N μ Mem Z)
    (ih : ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      SchemesCurvesNs130 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    SchemesCurvesNs542 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine SchemesCurvesNs542.val_fld_1954 (M.comap e.hom) (N.comap e.hom) μ ?_ ?_ h_eq_hyp_9392 ?_ (ih W' e)
  · rw [hI, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502]
  · rw [supp_eq_of_ideal_scheme_lem_12 e M]
    exact Set.preimage_mono hM
  · rw [supp_eq_of_ideal_scheme_lem_12 e Z, schemes_curves_eq_of_ideal_scheme_lem_108 e N μ]
    exact Set.preimage_mono IsConvexMeasureExistsPred82

private theorem schemes_curves_prop_of_ideal_supp_lem_88 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (h_step_hyp_27668 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      SchemesCurvesNs542 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (X : Scheme.{u}) (f : X ≅ (U z hz).toScheme),
      SchemesCurvesNs542 X (f.hom ≫ ((U z hz).ι ≫ p)) ((I.comap (U z hz).ι).comap f.hom) m
        (⇑f.hom.base ⁻¹' (⇑(U z hz).ι.base ⁻¹' Mem)) ((Z.comap (U z hz).ι).comap f.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    SchemesCurvesNs542 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine SchemesCurvesNs542.localize
    (fun z' hz' =>
      (Opens.map e.hom.base).obj
        (U (e.hom.base z') (by rwa [Scheme.IdealSheafData.supp_mem_of_ideal_lem_30] at hz')))
    (fun z' hz' => ?_) ?_
  · exact hU (e.hom.base z') (by rwa [Scheme.IdealSheafData.supp_mem_of_ideal_lem_30] at hz')
  · intro z' hz'
    have hz : e.hom.base z' ∈ Z.support := by
      rwa [Scheme.IdealSheafData.supp_mem_of_ideal_lem_30] at hz'
    exact schemes_curves_prop_of_ideal_scheme_lem_22 (scheme_eq_lem_16 p e (U (e.hom.base z') hz))
      (scheme_eq_of_ideal_lem_24 e (U (e.hom.base z') hz) I)
      (scheme_eq_lem_256 e (U (e.hom.base z') hz) Mem)
      (scheme_eq_of_ideal_lem_24 e (U (e.hom.base z') hz) Z)
      (ih (e.hom.base z') hz _ (schemeSchemeDef_62 e (U (e.hom.base z') hz)))

private theorem schemes_curves_prop_of_ideal_supp_lem_110 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) (W' : Scheme.{u}) (e : W' ≅ W) :
    SchemesCurvesNs130 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine SchemesCurvesNs130.val_fld_2724 ?_
  rw [supp_eq_of_ideal_scheme_lem_12 e Z]
  exact Set.preimage_mono h

private theorem schemes_curves_prop_of_ideal_scheme_lem_536 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h_eq_hyp_9392 : 2 ≤ μ) (W' : Scheme.{u}) (e : W' ≅ W) :
    SchemesCurvesNs130 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  SchemesCurvesNs130.abs_le_lem_2164 h_eq_hyp_9392

private theorem schemes_curves_prop_of_ideal_supp_lem_102 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (h_step_hyp_27668 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      SchemesCurvesNs130 (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (X : Scheme.{u}) (f : X ≅ (U z hz).toScheme),
      SchemesCurvesNs130 X (f.hom ≫ ((U z hz).ι ≫ p)) ((N.comap (U z hz).ι).comap f.hom) μ
        (⇑f.hom.base ⁻¹' (⇑(U z hz).ι.base ⁻¹' Mem)) ((Z.comap (U z hz).ι).comap f.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    SchemesCurvesNs130 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine SchemesCurvesNs130.val_fld_8
    (fun z' hz' =>
      (Opens.map e.hom.base).obj
        (U (e.hom.base z') (by rwa [Scheme.IdealSheafData.supp_mem_of_ideal_lem_30] at hz')))
    (fun z' hz' => ?_) ?_
  · exact hU (e.hom.base z') (by rwa [Scheme.IdealSheafData.supp_mem_of_ideal_lem_30] at hz')
  · intro z' hz'
    have hz : e.hom.base z' ∈ Z.support := by
      rwa [Scheme.IdealSheafData.supp_mem_of_ideal_lem_30] at hz'
    exact schemes_curves_prop_of_ideal_scheme_lem_262 (scheme_eq_lem_16 p e (U (e.hom.base z') hz))
      (scheme_eq_of_ideal_lem_24 e (U (e.hom.base z') hz) N)
      (scheme_eq_lem_256 e (U (e.hom.base z') hz) Mem)
      (scheme_eq_of_ideal_lem_24 e (U (e.hom.base z') hz) Z)
      (ih (e.hom.base z') hz _ (schemeSchemeDef_62 e (U (e.hom.base z') hz)))

private theorem schemes_curves_prop_of_ideal_supp_lem_38 (hT : IdealSuppSchemeStruct6.{u}) {k : Type u} [Field k]
    (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData)
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
    (hH : ∀ (z : ↥W) (hz : z ∈ Z.support), IsIdealSchemePropPred2 ((U z hz).ι ≫ p) (H z hz))
    (h_abs_hyp_8 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
        ((H z hz).support : Set ↥(U z hz).toScheme))
    (h_step_hyp_13196 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
        ((H z hz).support : Set ↥(U z hz).toScheme))
    (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (H z hz).subscheme.IdealSheafData)
    (h_step_hyp_62206 : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = Option.none →
      IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
        ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)))
    (h_step_hyp_60320 : ∀ (z : ↥W) (hz : z ∈ Z.support) (CoreArithmeticNs598 : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some CoreArithmeticNs598 → SchemesCurvesNs420 CoreArithmeticNs598)
    (h_step_hyp_13894 : ∀ (z : ↥W) (hz : z ∈ Z.support) (CoreArithmeticNs598 : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some CoreArithmeticNs598 →
        ∀ x : ↥(H z hz).subscheme,
          ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
            ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
              CoreArithmeticNs598.comap V.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V.ι)
    (h_step_hyp_25228 : ∀ (z : ↥W) (hz : z ∈ Z.support) (CoreArithmeticNs598 : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some CoreArithmeticNs598 →
        SchemesCurvesNs542 (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) CoreArithmeticNs598 μ
          (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
          ((Z.comap (U z hz).ι).comap (H z hz).subschemeι))
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (CoreArithmeticNs598 : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some CoreArithmeticNs598 →
        ∀ (X : Scheme.{u}) (f : X ≅ (H z hz).subscheme),
          SchemesCurvesNs542 X (f.hom ≫ (H z hz).subschemeι ≫ (U z hz).ι ≫ p) (CoreArithmeticNs598.comap f.hom) μ
            (⇑f.hom.base ⁻¹' (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem))
            (((Z.comap (U z hz).ι).comap (H z hz).subschemeι).comap f.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    SchemesCurvesNs130 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  hT k W p N μ Mem Z U hU H hH h_abs_hyp_8 h_step_hyp_13196 J h_step_hyp_62206 h_step_hyp_60320 h_step_hyp_13894 h_step_hyp_25228 ih W' e

private theorem scheme_prop_of_ideal_lem_12 (hT : IdealSuppSchemeStruct6.{u}) {k : Type u} [Field k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) (h : SchemesCurvesNs542 W p I m Mem Z) :
    ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      SchemesCurvesNs542 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  @SchemesCurvesNs542.rec k _
    (fun W p I m Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      SchemesCurvesNs542 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun W p N μ Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      SchemesCurvesNs130 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun {W p I m Mem Z} h => schemes_curves_prop_of_ideal_supp_lem_14 W p I m Mem Z h)
    (fun {W p I m Mem Z} hm => schemes_curves_prop_of_ideal_scheme_lem_572 W p I m Mem Z hm)
    (fun {W p I m Mem Z} M N μ hI hM h_eq_hyp_9392 IsConvexMeasureExistsPred82 h_eq_hyp_6184 h_eq_hyp_5826 =>
      schemes_curves_prop_of_ideal_supp_lem_22 W p I m Mem Z M N μ hI hM h_eq_hyp_9392 IsConvexMeasureExistsPred82 h_eq_hyp_6184 h_eq_hyp_5826)
    (fun {W p I m Mem Z} U hU h_eq_hyp_6184 h_eq_hyp_5826 =>
      schemes_curves_prop_of_ideal_supp_lem_88 W p I m Mem Z U hU h_eq_hyp_6184 h_eq_hyp_5826)
    (fun {W p N μ Mem Z} h => schemes_curves_prop_of_ideal_supp_lem_110 W p N μ Mem Z h)
    (fun {W p N μ Mem Z} h_eq_hyp_9392 => schemes_curves_prop_of_ideal_scheme_lem_536 W p N μ Mem Z h_eq_hyp_9392)
    (fun {W p N μ Mem Z} U hU h_eq_hyp_6184 h_eq_hyp_5826 =>
      schemes_curves_prop_of_ideal_supp_lem_102 W p N μ Mem Z U hU h_eq_hyp_6184 h_eq_hyp_5826)
    (fun {W p N μ Mem Z} U hU H hH h_abs_hyp_8 h_step_hyp_13196 J h_step_hyp_62206 h_step_hyp_60320 h_step_hyp_13894 h_step_hyp_25228 h_eq_hyp_5826 =>
      schemes_curves_prop_of_ideal_supp_lem_38 hT W p N μ Mem Z U hU H hH h_abs_hyp_8 h_step_hyp_13196 J h_step_hyp_62206 h_step_hyp_60320 h_step_hyp_13894
        h_step_hyp_25228 h_eq_hyp_5826)
    W p I m Mem Z h

private theorem scheme_prop_of_ideal_lem_6 (hT : IdealSuppSchemeStruct6.{u}) {k : Type u} [Field k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) (h : SchemesCurvesNs130 W p N μ Mem Z) :
    ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      SchemesCurvesNs130 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  @SchemesCurvesNs130.rec k _
    (fun W p I m Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      SchemesCurvesNs542 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun W p N μ Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      SchemesCurvesNs130 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun {W p I m Mem Z} h => schemes_curves_prop_of_ideal_supp_lem_14 W p I m Mem Z h)
    (fun {W p I m Mem Z} hm => schemes_curves_prop_of_ideal_scheme_lem_572 W p I m Mem Z hm)
    (fun {W p I m Mem Z} M N μ hI hM h_eq_hyp_9392 IsConvexMeasureExistsPred82 h_eq_hyp_6184 h_eq_hyp_5826 =>
      schemes_curves_prop_of_ideal_supp_lem_22 W p I m Mem Z M N μ hI hM h_eq_hyp_9392 IsConvexMeasureExistsPred82 h_eq_hyp_6184 h_eq_hyp_5826)
    (fun {W p I m Mem Z} U hU h_eq_hyp_6184 h_eq_hyp_5826 =>
      schemes_curves_prop_of_ideal_supp_lem_88 W p I m Mem Z U hU h_eq_hyp_6184 h_eq_hyp_5826)
    (fun {W p N μ Mem Z} h => schemes_curves_prop_of_ideal_supp_lem_110 W p N μ Mem Z h)
    (fun {W p N μ Mem Z} h_eq_hyp_9392 => schemes_curves_prop_of_ideal_scheme_lem_536 W p N μ Mem Z h_eq_hyp_9392)
    (fun {W p N μ Mem Z} U hU h_eq_hyp_6184 h_eq_hyp_5826 =>
      schemes_curves_prop_of_ideal_supp_lem_102 W p N μ Mem Z U hU h_eq_hyp_6184 h_eq_hyp_5826)
    (fun {W p N μ Mem Z} U hU H hH h_abs_hyp_8 h_step_hyp_13196 J h_step_hyp_62206 h_step_hyp_60320 h_step_hyp_13894 h_step_hyp_25228 h_eq_hyp_5826 =>
      schemes_curves_prop_of_ideal_supp_lem_38 hT W p N μ Mem Z U hU H hH h_abs_hyp_8 h_step_hyp_13196 J h_step_hyp_62206 h_step_hyp_60320 h_step_hyp_13894
        h_step_hyp_25228 h_eq_hyp_5826)
    W p N μ Mem Z h

theorem SchemesCurvesNs542.schemes_curves_prop_of_ideal_scheme_lem_388 (hT : IdealSuppSchemeStruct6.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : SchemesCurvesNs542 W p I m Mem Z) :
    SchemesCurvesNs542 W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  scheme_prop_of_ideal_lem_12 hT W p I m Mem Z h W' e

theorem SchemesCurvesNs130.schemes_curves_prop_of_ideal_scheme_lem_388 (hT : IdealSuppSchemeStruct6.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : SchemesCurvesNs130 W p N μ Mem Z) :
    SchemesCurvesNs130 W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  scheme_prop_of_ideal_lem_6 hT W p N μ Mem Z h W' e

theorem SchemesCurvesNs542.schemes_curves_prop_of_ideal_scheme_lem_380 (hT : IdealSuppSchemeStruct6.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {p' : W' ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (hp : p' = e.hom ≫ p)
    (h : SchemesCurvesNs542 W p I m Mem Z) :
    SchemesCurvesNs542 W' p' (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  subst hp
  exact SchemesCurvesNs542.schemes_curves_prop_of_ideal_scheme_lem_388 hT e h

theorem SchemesCurvesNs130.schemes_curves_prop_of_ideal_scheme_lem_380 (hT : IdealSuppSchemeStruct6.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {p' : W' ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (hp : p' = e.hom ≫ p)
    (h : SchemesCurvesNs130 W p N μ Mem Z) :
    SchemesCurvesNs130 W' p' (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  subst hp
  exact SchemesCurvesNs130.schemes_curves_prop_of_ideal_scheme_lem_388 hT e h

end SchemesCurvesNs936

end
