import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart26
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeScheme48
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs346

namespace SchemesCurvesNs352

variable {T : SchemesCurvesNs932.{u}}

abbrev abs_exists_lem_108 (D : SchemesCurvesNs352 T) (i : D.idx) : Scheme.{u} := (D.val_fld_1310 i).toScheme

abbrev schemeDef_110 (D : SchemesCurvesNs352 T) (i : D.idx) : D.abs_exists_lem_108 i ⟶ D.matrix_linear_eq_lem_60 :=
  Sigma.ι (fun j : D.idx => (D.val_fld_1310 j).toScheme) i

theorem schemes_curves_prop_lem_1584 (D : SchemesCurvesNs352 T) (i : D.idx) :
    IsOpenImmersion (D.schemeDef_110 i) := by
  show IsOpenImmersion (Sigma.ι (fun j : D.idx => (D.val_fld_1310 j).toScheme) i)
  infer_instance

instance h_step_hyp_24878 (D : SchemesCurvesNs352 T) (i : D.idx) :
    IsOpenImmersion (D.schemeDef_110 i) :=
  schemes_curves_prop_lem_1584 D i

theorem closed_prop_lem_6 (D : SchemesCurvesNs352 T) (i : D.idx) :
    IsClosedImmersion (D.schemeDef_110 i) := by
  show IsClosedImmersion (Sigma.ι (fun j : D.idx => (D.val_fld_1310 j).toScheme) i)
  infer_instance

instance h_step_hyp_37050 (D : SchemesCurvesNs352 T) (i : D.idx) :
    IsClosedImmersion (D.schemeDef_110 i) :=
  closed_prop_lem_6 D i

theorem schemes_curves_prop_lem_296 (D : SchemesCurvesNs352 T) (i : D.idx) :
    QuasiCompact (D.schemeDef_110 i) := by
  show QuasiCompact (Sigma.ι (fun j : D.idx => (D.val_fld_1310 j).toScheme) i)
  infer_instance

instance h_step_hyp_9464 (D : SchemesCurvesNs352 T) (i : D.idx) :
    QuasiCompact (D.schemeDef_110 i) :=
  schemes_curves_prop_lem_296 D i

theorem schemes_curves_eq_lem_2356 (D : SchemesCurvesNs352 T) (i : D.idx) :
    D.schemeDef_110 i ≫ D.schemeDef_122 = (D.val_fld_1310 i).ι := by
  exact scheme_eq_lem_96 T.scheme D.val_fld_1310 i

theorem schemes_curves_eq_of_scheme_lem_1076 (D : SchemesCurvesNs352 T) (i : D.idx) {Z : Scheme.{u}}
    (h : T.scheme ⟶ Z) :
    D.schemeDef_110 i ≫ D.schemeDef_122 ≫ h = (D.val_fld_1310 i).ι ≫ h := by
  exact scheme_eq_lem_342 T.scheme D.val_fld_1310 i h

theorem schemes_curves_mem_lem_316 (D : SchemesCurvesNs352 T) (i : D.idx) (y : D.abs_exists_lem_108 i) :
    D.schemeDef_122.base ((D.schemeDef_110 i).base y) ∈ D.val_fld_1310 i := by
  have hmem : D.schemeDef_122.base ((D.schemeDef_110 i).base y) ∈ Set.range (D.val_fld_1310 i).ι.base := by
    rw [← schemes_curves_eq_lem_2356 D i]
    exact ⟨y, rfl⟩
  rw [Scheme.Opens.range_ι] at hmem
  exact hmem

private theorem schemes_curves_eq_lem_372 (D : SchemesCurvesNs352 T) (i : D.idx) :
    (idealSchemeIdealDef_14 (D.schemeDef_110 i) (D.polyIdealDef i)).comap (D.schemeDef_110 i) = D.polyIdealDef i :=
  SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_318 (D.polyIdealDef i) (D.schemeDef_110 i)

private theorem scheme_eq_of_ideal_lem_46 {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    (I : X.IdealSheafData) : idealSchemeIdealDef_14 f I = Scheme.Hom.ker (I.subschemeι ≫ f) := rfl

private theorem schemes_curves_prop_of_scheme_lem_674 (Z : Scheme.{u}) :
    Subsingleton ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens))) := by
  have ht : CategoryTheory.Limits.IsTerminal (Z.presheaf.obj (Opposite.op (⊥ : Z.Opens))) :=
    TopCat.Sheaf.isTerminalOfEmpty Z.sheaf
  refine ⟨fun a b => ?_⟩
  have h := ht.hom_ext
    (CommRingCat.ofHom (RingHom.fst ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))
      ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))))
    (CommRingCat.ofHom (RingHom.snd ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))
      ↥(Z.presheaf.obj (Opposite.op (⊥ : Z.Opens)))))
  exact congrArg (fun m => (CommRingCat.Hom.hom m) (a, b)) h

private theorem scheme_eq_lem_140 {Y Z : Scheme.{u}} (g : Z ⟶ Y) [QuasiCompact g]
    (U : Y.affineOpens) (hdisj : ∀ z : ↥Z, g.base z ∉ (U.1 : Set ↥Y)) :
    (Scheme.Hom.ker g).ideal U = ⊤ := by
  have hempty : g ⁻¹ᵁ U.1 = ⊥ := by
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_bot]
    refine Set.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    exact hdisj z hz
  have hsub : Subsingleton ↥(Z.presheaf.obj (Opposite.op (g ⁻¹ᵁ U.1))) := by
    rw [hempty]
    exact schemes_curves_prop_of_scheme_lem_674 Z
  rw [Scheme.Hom.ker_apply]
  refine (Ideal.eq_top_iff_one _).mpr ?_
  rw [RingHom.mem_ker, map_one]
  exact Subsingleton.elim _ _

private theorem schemes_curves_eq_lem_1648 (D : SchemesCurvesNs352 T) {i j : D.idx} (hij : j ≠ i)
    (W : D.matrix_linear_eq_lem_60.Opens) (hW : IsAffineOpen W)
    (hsub : ∀ y ∈ (W : Set ↥D.matrix_linear_eq_lem_60), y ∈ Set.range (D.schemeDef_110 i).base) :
    (idealSchemeIdealDef_14 (D.schemeDef_110 j) (D.polyIdealDef j)).ideal ⟨W, hW⟩ = ⊤ := by
  rw [scheme_eq_of_ideal_lem_46]
  refine scheme_eq_lem_140 ((D.polyIdealDef j).subschemeι ≫ D.schemeDef_110 j) ⟨W, hW⟩ ?_
  intro z hz
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hsub _ hz
  have hcomp : ((D.polyIdealDef j).subschemeι ≫ D.schemeDef_110 j).base z
      = (D.schemeDef_110 j).base ((D.polyIdealDef j).subschemeι.base z) := rfl
  exact schemes_curves_ne_lem_40 (fun t : D.idx => (D.val_fld_1310 t).toScheme) hij
    ((D.polyIdealDef j).subschemeι.base z) v (hcomp.symm.trans core_arithmetic_eq_lem_15176.symm)

theorem schemes_curves_eq_lem_2000 (D : SchemesCurvesNs352 T) (i : D.idx) :
    D.idealDef_22.comap (D.schemeDef_110 i) = D.polyIdealDef i := by
  have h_step_hyp_4224 : D.idealDef_22
      = ⨅ j : D.idx, idealSchemeIdealDef_14 (D.schemeDef_110 j) (D.polyIdealDef j) := rfl
  refine le_antisymm ?_ ?_
  · rw [h_step_hyp_4224]
    exact le_trans (Scheme.IdealSheafData.comap_mono (D.schemeDef_110 i) (iInf_le _ i))
      (le_of_eq (schemes_curves_eq_lem_372 D i))
  · rw [Scheme.IdealSheafData.le_def]
    intro V
    have hW : IsAffineOpen ((D.schemeDef_110 i) ''ᵁ V.1) :=
      V.2.image_of_isOpenImmersion (D.schemeDef_110 i)
    have hle : V.1 ≤ (D.schemeDef_110 i) ⁻¹ᵁ ((D.schemeDef_110 i) ''ᵁ V.1) := fun x hx => ⟨x, hx, rfl⟩
    have hsub : ∀ y ∈ ((((D.schemeDef_110 i) ''ᵁ V.1) : D.matrix_linear_eq_lem_60.Opens) : Set ↥D.matrix_linear_eq_lem_60),
        y ∈ Set.range (D.schemeDef_110 i).base := by
      rintro y ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
      exact ⟨v, rfl⟩
    have h1 := Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 D.idealDef_22 (D.schemeDef_110 i)
      ⟨_, hW⟩ V hle
    have h2 := Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278
      (idealSchemeIdealDef_14 (D.schemeDef_110 i) (D.polyIdealDef i)) (D.schemeDef_110 i) ⟨_, hW⟩ V hle
    have h3 : D.idealDef_22.ideal ⟨_, hW⟩
        = (idealSchemeIdealDef_14 (D.schemeDef_110 i) (D.polyIdealDef i)).ideal ⟨_, hW⟩ := by
      rw [h_step_hyp_4224]
      simp only [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
      refine le_antisymm (iInf_le _ i) (le_iInf fun j => ?_)
      by_cases hj : j = i
      · rw [hj]
      · rw [schemes_curves_eq_lem_1648 D hj _ hW hsub]
        exact le_top
    have h4 : (D.idealDef_22.comap (D.schemeDef_110 i)).ideal V = (D.polyIdealDef i).ideal V := by
      rw [h1, h3, ← h2, schemes_curves_eq_lem_372 D i]
    exact le_of_eq h4.symm

abbrev schemesCurvesDef_558 (D : SchemesCurvesNs352 T) (i : D.idx) : D.matrix_linear_eq_lem_60.Opens :=
  (D.schemeDef_110 i).opensRange

theorem schemes_curves_eq_lem_1312 (D : SchemesCurvesNs352 T) (i : D.idx) :
    Set.range (D.schemeDef_110 i).base = Set.range (D.schemesCurvesDef_558 i).ι.base :=
  (Scheme.Opens.range_ι (D.schemesCurvesDef_558 i)).symm

abbrev schemeDef_274 (D : SchemesCurvesNs352 T) (i : D.idx) :
    D.abs_exists_lem_108 i ≅ (D.schemesCurvesDef_558 i).toScheme :=
  IsOpenImmersion.isoOfRangeEq (D.schemeDef_110 i) (D.schemesCurvesDef_558 i).ι (schemes_curves_eq_lem_1312 D i)

theorem schemes_curves_eq_lem_3986 (D : SchemesCurvesNs352 T) (i : D.idx) :
    (D.schemeDef_274 i).hom ≫ (D.schemesCurvesDef_558 i).ι = D.schemeDef_110 i := by
  show (IsOpenImmersion.isoOfRangeEq (D.schemeDef_110 i) (D.schemesCurvesDef_558 i).ι
      (schemes_curves_eq_lem_1312 D i)).hom ≫ (D.schemesCurvesDef_558 i).ι = D.schemeDef_110 i
  simp

theorem schemes_curves_eq_lem_2954 (D : SchemesCurvesNs352 T) (i : D.idx) :
    (D.schemesCurvesDef_558 i).ι ≫ D.schemeDef_122 = (D.schemeDef_274 i).inv ≫ (D.val_fld_1310 i).ι := by
  have h : (D.schemeDef_274 i).inv ≫ D.schemeDef_110 i = (D.schemesCurvesDef_558 i).ι := by
    simp [SchemesCurvesNs352.schemeDef_274]
  rw [← h, Category.assoc, schemes_curves_eq_lem_2356]

theorem schemes_curves_exists_lem_184 (D : SchemesCurvesNs352 T) (x : ↥D.matrix_linear_eq_lem_60) :
    ∃ (i : D.idx) (y : D.abs_exists_lem_108 i), (D.schemeDef_110 i).base y = x := by
  obtain ⟨⟨i, y⟩, hx⟩ := (sigmaMk fun j : D.idx => (D.val_fld_1310 j).toScheme).surjective x
  refine ⟨i, y, ?_⟩
  show (Sigma.ι (fun j : D.idx => (D.val_fld_1310 j).toScheme) i).base y = x
  simpa using hx

theorem schemes_curves_mem_lem_410 (D : SchemesCurvesNs352 T) (x : ↥D.matrix_linear_eq_lem_60) :
    ∃ i : D.idx, x ∈ D.schemesCurvesDef_558 i := by
  have hsurj : Function.Surjective ⇑(sigmaMk fun j : D.idx => (D.val_fld_1310 j).toScheme) :=
    (sigmaMk fun j : D.idx => (D.val_fld_1310 j).toScheme).surjective
  obtain ⟨⟨i, y⟩, hx⟩ := hsurj x
  have hx' : (Sigma.ι (fun j : D.idx => (D.val_fld_1310 j).toScheme) i).base y = x := by
    simpa using hx
  refine ⟨i, ?_⟩
  have hmem : x ∈ Set.range (D.schemeDef_110 i).base := ⟨y, hx'⟩
  exact hmem

theorem schemes_curves_prop_lem_284 (D : SchemesCurvesNs352 T) (i : D.idx) (h : IsAffineOpen (D.val_fld_1310 i)) :
    IsAffineOpen (D.schemesCurvesDef_558 i) := by
  have hA : IsAffine ((D.val_fld_1310 i).toScheme) := h
  have hO : IsOpenImmersion (D.schemeDef_110 i) := schemes_curves_prop_lem_1584 D i
  exact isAffineOpen_opensRange (D.schemeDef_110 i)

theorem schemes_curves_eq_of_ideal_lem_90 (D : SchemesCurvesNs352 T) (i : D.idx) (J : D.matrix_linear_eq_lem_60.IdealSheafData) :
    idealSchemeIdealDef_4 J (D.schemesCurvesDef_558 i) = (J.comap (D.schemeDef_110 i)).comap (D.schemeDef_274 i).inv := by
  have h : (D.schemeDef_274 i).inv ≫ D.schemeDef_110 i = (D.schemesCurvesDef_558 i).ι := by
    simp [SchemesCurvesNs352.schemeDef_274]
  rw [schemes_curves_eq_of_ideal_scheme_lem_962, ← Scheme.IdealSheafData.comap_comp, h]

theorem schemes_curves_eq_lem_2212 (D : SchemesCurvesNs352 T) (i : D.idx) :
    idealSchemeIdealDef_4 D.idealDef_22 (D.schemesCurvesDef_558 i) =
      (D.polyIdealDef i).comap (D.schemeDef_274 i).inv := by
  rw [schemes_curves_eq_of_ideal_lem_90 D i D.idealDef_22, schemes_curves_eq_lem_2000 D i]

theorem schemes_curves_prop_lem_1314 (D : SchemesCurvesNs352 T) :
    D.idealDef_22 = ⨅ i : D.idx, idealSchemeIdealDef_14 (D.schemeDef_110 i) (D.polyIdealDef i) :=
  rfl

theorem schemes_curves_le_lem_16 (D : SchemesCurvesNs352 T) (i : D.idx) :
    D.idealDef_22 ≤ idealSchemeIdealDef_14 (D.schemeDef_110 i) (D.polyIdealDef i) := by
  rw [schemes_curves_prop_lem_1314]
  exact iInf_le _ i

theorem schemes_curves_prop_lem_234 (D : SchemesCurvesNs352 T) :
    SchemesCurvesNs308.SchemesCurvesNs964 D.schemeDef_122 := by
  intro x
  obtain ⟨i, hi⟩ := D.schemes_curves_mem_lem_410 x
  refine ⟨D.schemesCurvesDef_558 i, hi, ?_⟩
  rw [schemes_curves_eq_lem_2954 D i]
  infer_instance

theorem schemes_curves_eq_of_ideal_lem_86 (D : SchemesCurvesNs352 T) (i : D.idx)
    (J : T.scheme.IdealSheafData) :
    idealSchemeIdealDef_4 (J.comap D.schemeDef_122) (D.schemesCurvesDef_558 i) =
      (idealSchemeIdealDef_4 J (D.val_fld_1310 i)).comap (D.schemeDef_274 i).inv := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_962, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, schemes_curves_eq_lem_2954]

private theorem schemes_curves_eq_lem_1804 (D : SchemesCurvesNs352 T) (i : D.idx) {n : ℕ}
    (c : SchemesCurvesNs632 T.schemesCurvesDef_52 (D.val_fld_1310 i) n) :
    ((D.schemeDef_274 i).inv ≫ c.map) ≫ schemesCurvesDef_378 T.base n =
      (D.schemesCurvesDef_558 i).ι ≫ (D.schemeDef_122 ≫ T.schemesCurvesDef_52) := by
  rw [Category.assoc, c.val_fld_5964, ← Category.assoc, ← schemes_curves_eq_lem_2954,
    Category.assoc]

private theorem schemes_curves_prop_lem_192 (D : SchemesCurvesNs352 T) (i : D.idx) {n : ℕ}
    (c : SchemesCurvesNs632 T.schemesCurvesDef_52 (D.val_fld_1310 i) n) :
    Etale ((D.schemeDef_274 i).inv ≫ c.map) := by
  have h1 : Etale c.map := c.val_fld_5402
  have h2 : IsIso ((D.schemeDef_274 i).inv) := inferInstance
  have h3 : IsOpenImmersion ((D.schemeDef_274 i).inv) := inferInstance
  have h4 : Etale ((D.schemeDef_274 i).inv) := inferInstance
  infer_instance

def schemesCurvesDef_274 (D : SchemesCurvesNs352 T) (i : D.idx) {n : ℕ}
    (c : SchemesCurvesNs632 T.schemesCurvesDef_52 (D.val_fld_1310 i) n) :
    SchemesCurvesNs632 (D.schemeDef_122 ≫ T.schemesCurvesDef_52) (D.schemesCurvesDef_558 i) n where
  map := (D.schemeDef_274 i).inv ≫ c.map
  val_fld_5964 := schemes_curves_eq_lem_1804 D i c
  val_fld_5402 := schemes_curves_prop_lem_192 D i c

theorem schemes_curves_eq_lem_662 (D : SchemesCurvesNs352 T) (i : D.idx) {n : ℕ}
    (c : SchemesCurvesNs632 T.schemesCurvesDef_52 (D.val_fld_1310 i) n) :
    (D.schemesCurvesDef_274 i c).map = (D.schemeDef_274 i).inv ≫ c.map := rfl

theorem schemes_curves_eq_lem_3846 (D : SchemesCurvesNs352 T) (i : D.idx) {n : ℕ}
    (c : SchemesCurvesNs632 T.schemesCurvesDef_52 (D.val_fld_1310 i) n) (S : Finset (Fin n)) :
    (D.schemesCurvesDef_274 i c).mvpolyPolyIdealDef_54 S = (c.mvpolyPolyIdealDef_54 S).comap (D.schemeDef_274 i).inv := by
  rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, schemes_curves_eq_lem_662,
    ← Scheme.IdealSheafData.comap_comp]

private theorem schemes_curves_eq_of_ideal_inj_lem {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hinj : Function.Injective φ) (hsurj : Function.Surjective φ)
    {I I' : Ideal A} (h : Ideal.map φ I = Ideal.map φ I') : I = I' := by
  ext x
  constructor
  · intro hx
    have hmem : φ x ∈ Ideal.map φ I' := by
      rw [← h]
      exact Ideal.mem_map_of_mem φ hx
    obtain ⟨a, ha, hax⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp hmem
    have h_eq_hyp_808 : a = x := hinj hax
    rw [h_eq_hyp_808] at ha
    exact ha
  · intro hx
    have hmem : φ x ∈ Ideal.map φ I := by
      rw [h]
      exact Ideal.mem_map_of_mem φ hx
    obtain ⟨a, ha, hax⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp hmem
    have h_eq_hyp_808 : a = x := hinj hax
    rw [h_eq_hyp_808] at ha
    exact ha

private theorem scheme_le_lem {X : Scheme.{u}} (V : X.Opens) :
    (⊤ : V.toScheme.Opens) ≤ (TopologicalSpace.Opens.map V.ι.base).obj V := by
  intro y _
  exact y.2

private theorem schemes_curves_eq_of_scheme_lem_644 {X : Scheme.{u}} (V : X.Opens) :
    V.ι.appLE V ⊤ (scheme_le_lem V) = V.topIso.inv := by
  simp
  rfl

private theorem schemes_curves_eq_of_ideal_scheme_lem_1030 {X : Scheme.{u}} {I J : X.IdealSheafData}
    (V : X.Opens) (hV : IsAffineOpen V) (h : I.comap V.ι = J.comap V.ι) :
    I.ideal ⟨V, hV⟩ = J.ideal ⟨V, hV⟩ := by
  have : IsAffine V.toScheme := hV
  have artin_galois_eq_lem_6348 := Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 I V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (scheme_le_lem V)
  have core_arithmetic_eq_of_matrix_lem_356 := Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 J V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (scheme_le_lem V)
  rw [h] at artin_galois_eq_lem_6348
  have hinj : Function.Injective
      (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (scheme_le_lem V))) := by
    rw [schemes_curves_eq_of_scheme_lem_644 V]
    exact V.topIso.symm.commRingCatIsoToRingEquiv.injective
  have hsurj : Function.Surjective
      (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (scheme_le_lem V))) := by
    rw [schemes_curves_eq_of_scheme_lem_644 V]
    exact V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  exact schemes_curves_eq_of_ideal_inj_lem _ hinj hsurj (artin_galois_eq_lem_6348.symm.trans core_arithmetic_eq_of_matrix_lem_356)

private theorem schemes_curves_eq_of_ideal_scheme_lem_886 {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (hU : iSup U = ⊤) {I J : X.IdealSheafData}
    (h : ∀ i : ι, I.comap (U i).ι = J.comap (U i).ι) : I = J := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := {W : X.affineOpens // ∃ i : ι, (W.1 : X.Opens) ≤ U i})
    (fun W => W.1) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    have hx : x ∈ iSup U := by
      rw [hU]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨V, hV, hxV, hVU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hi
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, i, hVU⟩, hxV⟩
  · rintro ⟨⟨W, hW⟩, i, hWU⟩
    refine schemes_curves_eq_of_ideal_scheme_lem_1030 W hW ?_
    have e1 : I.comap W.ι = (I.comap (U i).ι).comap (X.homOfLE hWU) := by
      rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    have e2 : J.comap W.ι = (J.comap (U i).ι).comap (X.homOfLE hWU) := by
      rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    rw [e1, e2, h i]

theorem schemes_curves_eq_of_ideal_lem_260 (D : SchemesCurvesNs352 T) {J J' : D.matrix_linear_eq_lem_60.IdealSheafData}
    (h : ∀ i : D.idx, J.comap (D.schemeDef_110 i) = J'.comap (D.schemeDef_110 i)) : J = J' := by
  refine schemes_curves_eq_of_ideal_scheme_lem_886 (fun i : D.idx => D.schemesCurvesDef_558 i) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨i, hi⟩ := D.schemes_curves_mem_lem_410 x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  · intro i
    have h1 := schemes_curves_eq_of_ideal_lem_90 D i J
    have h2 := schemes_curves_eq_of_ideal_lem_90 D i J'
    rw [h i] at h1
    exact h1.trans h2.symm

private theorem schemes_curves_le_of_ideal_inj_lem {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hinj : Function.Injective φ) (hsurj : Function.Surjective φ)
    {I I' : Ideal A} (h : Ideal.map φ I ≤ Ideal.map φ I') : I ≤ I' := by
  intro a ha
  have h1 : φ a ∈ Ideal.map φ I' := h (Ideal.mem_map_of_mem φ ha)
  obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective (f := φ) hsurj).mp h1
  have h_eq_hyp_4556 : b = a := hinj hba
  rwa [h_eq_hyp_4556] at hb

private theorem schemes_curves_le_of_ideal_scheme_lem_166 {Y : Scheme.{u}} {J J' : Y.IdealSheafData}
    (V : Y.Opens) (hV : IsAffineOpen V) (h : J.comap V.ι ≤ J'.comap V.ι) :
    J.ideal ⟨V, hV⟩ ≤ J'.ideal ⟨V, hV⟩ := by
  have : IsAffine V.toScheme := hV
  have linear_recurrence_eq_lem_486 := Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 J V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (scheme_le_lem V)
  have linear_recurrence_eq_lem_500 := Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 J' V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (scheme_le_lem V)
  have hle := Scheme.IdealSheafData.le_def.mp h ⟨⊤, isAffineOpen_top V.toScheme⟩
  rw [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, schemes_curves_eq_of_scheme_lem_644 V] at hle
  have hinj : Function.Injective (CommRingCat.Hom.hom V.topIso.inv) :=
    V.topIso.symm.commRingCatIsoToRingEquiv.injective
  have hsurj : Function.Surjective (CommRingCat.Hom.hom V.topIso.inv) :=
    V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  exact schemes_curves_le_of_ideal_inj_lem _ hinj hsurj hle

private theorem schemes_curves_le_of_ideal_scheme_lem_84 {Y : Scheme.{u}} {J J' : Y.IdealSheafData}
    (V : ↥Y → Y.Opens) (hmem : ∀ y : ↥Y, y ∈ V y)
    (hloc : ∀ (y : ↥Y) (W : Y.Opens) (hW : IsAffineOpen W), W ≤ V y →
      J.ideal ⟨W, hW⟩ ≤ J'.ideal ⟨W, hW⟩) :
    J ≤ J' := by
  have key : J ⊓ J' = J := by
    refine Scheme.IdealSheafData.ext_of_iSup_eq_top
      (ι := {W : Y.affineOpens // ∃ y : ↥Y, (W.1 : Y.Opens) ≤ V y})
      (fun W => W.1) ?_ ?_
    · rw [eq_top_iff]
      intro x _
      obtain ⟨W, hW, hxW, hWV⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens (hmem x)
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, x, hWV⟩, hxW⟩
    · rintro ⟨⟨W, hW⟩, y, hWV⟩
      show (J ⊓ J').ideal ⟨W, hW⟩ = J.ideal ⟨W, hW⟩
      simp only [Scheme.IdealSheafData.ideal_inf, Pi.inf_apply, inf_eq_left]
      exact hloc y W hW hWV
  exact inf_eq_left.mp key

theorem schemes_curves_le_of_ideal_lem_24 (D : SchemesCurvesNs352 T) {J J' : D.matrix_linear_eq_lem_60.IdealSheafData}
    (h : ∀ i : D.idx, J.comap (D.schemeDef_110 i) ≤ J'.comap (D.schemeDef_110 i)) : J ≤ J' := by
  classical
  choose h_step_hyp_11918 h_step_hyp_59348 using D.schemes_curves_mem_lem_410
  refine schemes_curves_le_of_ideal_scheme_lem_84 (fun y => D.schemesCurvesDef_558 (h_step_hyp_11918 y)) h_step_hyp_59348 ?_
  intro y W hW h_le_hyp_9018
  refine schemes_curves_le_of_ideal_scheme_lem_166 W hW ?_
  have hrange : Set.range W.ι.base ⊆ Set.range (D.schemeDef_110 (h_step_hyp_11918 y)).base := by
    rw [Scheme.Opens.range_ι, schemes_curves_eq_lem_1312 D (h_step_hyp_11918 y), Scheme.Opens.range_ι]
    exact h_le_hyp_9018
  have hg : IsOpenImmersion.lift (D.schemeDef_110 (h_step_hyp_11918 y)) W.ι hrange ≫ D.schemeDef_110 (h_step_hyp_11918 y)
      = W.ι :=
    IsOpenImmersion.lift_fac (D.schemeDef_110 (h_step_hyp_11918 y)) W.ι hrange
  have e1 : J.comap W.ι
      = (J.comap (D.schemeDef_110 (h_step_hyp_11918 y))).comap
        (IsOpenImmersion.lift (D.schemeDef_110 (h_step_hyp_11918 y)) W.ι hrange) := by
    rw [← Scheme.IdealSheafData.comap_comp, hg]
  have e2 : J'.comap W.ι
      = (J'.comap (D.schemeDef_110 (h_step_hyp_11918 y))).comap
        (IsOpenImmersion.lift (D.schemeDef_110 (h_step_hyp_11918 y)) W.ι hrange) := by
    rw [← Scheme.IdealSheafData.comap_comp, hg]
  rw [e1, e2]
  exact Scheme.IdealSheafData.comap_mono _ (h (h_step_hyp_11918 y))

theorem schemes_curves_eq_lem_258 (D : SchemesCurvesNs352 T) : Etale D.schemeDef_122 := by
  exact schemes_curves_prop_of_scheme_lem_66 T.scheme D.val_fld_1310

instance h_step_hyp_38526 (D : SchemesCurvesNs352 T) : Etale D.schemeDef_122 :=
  schemes_curves_eq_lem_258 D

theorem schemes_curves_eq_lem_3686 (D : SchemesCurvesNs352 T) : Smooth D.schemeDef_122 := by
  have het : Etale D.schemeDef_122 := schemes_curves_eq_lem_258 D
  infer_instance

instance h_step_hyp_18048 (D : SchemesCurvesNs352 T) : Smooth D.schemeDef_122 :=
  schemes_curves_eq_lem_3686 D

theorem schemes_curves_eq_lem_4044 (D : SchemesCurvesNs352 T) : Flat D.schemeDef_122 := by
  have he : Etale D.schemeDef_122 := schemes_curves_eq_lem_258 D
  have hs : Smooth D.schemeDef_122 := inferInstance
  infer_instance

theorem SchemesCurvesStruct240 (D : SchemesCurvesNs352 T) : LocallyOfFiniteType D.schemeDef_122 := by
  exact SchemeStruct24 T.scheme D.val_fld_1310

instance h_step_hyp_23900 (D : SchemesCurvesNs352 T) : LocallyOfFiniteType D.schemeDef_122 :=
  SchemesCurvesStruct240 D

theorem surj_prop_lem_70 (D : SchemesCurvesNs352 T) (h : iSup D.val_fld_1310 = ⊤) :
    Surjective D.schemeDef_122 := by
  exact surj_prop_of_scheme_lem_18 T.scheme D.val_fld_1310 h

theorem schemes_curves_eq_lem_2210 (D : SchemesCurvesNs352 T) (h : ∀ i : D.idx, IsAffineOpen (D.val_fld_1310 i)) :
    IsAffine D.matrix_linear_eq_lem_60 := by
  exact schemes_curves_prop_of_scheme_lem_262 T.scheme D.val_fld_1310 h

private theorem schemes_curves_prop_lem_1554 (k : Type u) [Field k] :
    Subsingleton ↥(Spec (CommRingCat.of k)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum k))

theorem schemes_curves_prop_lem_84 (D : SchemesCurvesNs352 T)
    (h : ∀ i : D.idx, IsAffineOpen (D.val_fld_1310 i)) :
    QuasiCompact (D.schemeDef_122 ≫ T.schemesCurvesDef_52) := by
  have h_step_hyp_45892 : IsAffine D.matrix_linear_eq_lem_60 := schemes_curves_eq_lem_2210 D h
  have hcs : CompactSpace ↥D.matrix_linear_eq_lem_60 := inferInstance
  have hsub : Subsingleton ↥(Spec (CommRingCat.of T.base)) := schemes_curves_prop_lem_1554 T.base
  exact AlgebraicGeometry.schemes_curves_prop_of_scheme_lem_338
    (D.schemeDef_122 ≫ T.schemesCurvesDef_52)

theorem schemes_curves_prop_lem_388 (D : SchemesCurvesNs352 T)
    (h : ∀ i : D.idx, ∃ (n : ℕ) (c : SchemesCurvesNs632 T.schemesCurvesDef_52 (D.val_fld_1310 i) n),
      D.polyIdealDef i = ⊤ ∨ ∃ j : Fin n, D.polyIdealDef i = c.mvpolyPolyIdealDef_54 {j}) :
    IsIdealSchemePropPred2 (D.schemeDef_122 ≫ T.schemesCurvesDef_52) D.idealDef_22 := by
  refine SchemesCurvesNs936.schemes_curves_prop_of_ideal_lem_132 D.idealDef_22 ?_
  intro x
  obtain ⟨i, hi⟩ := D.schemes_curves_mem_lem_410 x
  obtain ⟨n, c, hc⟩ := h i
  refine ⟨D.schemesCurvesDef_558 i, hi, n, D.schemesCurvesDef_274 i c, ?_⟩
  rcases hc with htop | ⟨j, hj⟩
  · left
    rw [schemes_curves_eq_lem_2212 D i, htop]
    simp
  · right
    refine ⟨j, ?_⟩
    rw [schemes_curves_eq_lem_2212 D i, hj]
    exact (schemes_curves_eq_lem_3846 D i c {j}).symm

theorem schemes_curves_prop_lem_1682 (D : SchemesCurvesNs352 T)
    (halt : ∀ i : D.idx, D.polyIdealDef i = ⊤ ∨
      ∃ (n : ℕ) (c : SchemesCurvesNs632 T.schemesCurvesDef_52 (D.val_fld_1310 i) n) (j : Fin n),
        D.polyIdealDef i = c.mvpolyPolyIdealDef_54 {j})
    (h_step_hyp_260 : ∀ i : D.idx, ∃ n : ℕ, Nonempty (SchemesCurvesNs632 T.schemesCurvesDef_52 (D.val_fld_1310 i) n)) :
    IsIdealSchemePropPred2 (D.schemeDef_122 ≫ T.schemesCurvesDef_52) D.idealDef_22 := by
  refine schemes_curves_prop_lem_388 D ?_
  intro i
  rcases halt i with htop | ⟨n, c, j, hj⟩
  · obtain ⟨m, ⟨c⟩⟩ := h_step_hyp_260 i
    exact ⟨m, c, Or.inl htop⟩
  · exact ⟨n, c, Or.inr ⟨j, hj⟩⟩

private theorem inj_prop_of_scheme_lem_2 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : Function.Injective ⇑f.base := H.base_open.injective

private theorem schemes_curves_prop_of_scheme_lem_704 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : IsOpenMap ⇑f.base := H.base_open.isOpenMap

private theorem schemes_curves_prop_of_scheme_lem_564 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [H : IsOpenImmersion f] : IsOpen (Set.range ⇑f.base) := H.base_open.isOpen_range

private theorem schemes_curves_subset_of_closed_inj_lem_2 {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hinj : Function.Injective f) (hopen : IsOpenMap f)
    {A : Set α} (hA : IsClosed A) : closure (f '' A) ∩ Set.range f ⊆ f '' A := by
  rintro x ⟨hxc, y, rfl⟩
  by_contra hx
  have hyA : y ∈ Aᶜ := fun hy => hx ⟨y, hy, rfl⟩
  obtain ⟨w, ⟨a, ha, matrix_eq_lem_2288⟩, ⟨b, hb, hfb⟩⟩ :=
    mem_closure_iff.mp hxc (f '' Aᶜ) (hopen _ hA.isOpen_compl) ⟨y, hyA, rfl⟩
  have hab : a = b := hinj (matrix_eq_lem_2288.trans hfb.symm)
  rw [hab] at ha
  exact ha hb

private theorem schemes_curves_subset_of_closed_inj_lem {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hinj : Function.Injective f) (hopen : IsOpenMap f)
    {A B : Set α} (hB : IsClosed B) (h : closure (f '' A) ⊆ closure (f '' B)) :
    f '' A ⊆ f '' B := by
  rintro p ⟨a, ha, rfl⟩
  exact schemes_curves_subset_of_closed_inj_lem_2 hinj hopen hB ⟨h (subset_closure ⟨a, ha, rfl⟩), a, rfl⟩

private theorem schemes_curves_prop_of_cont_closed_lem {Y X P : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [TopologicalSpace P] {g : Y → X} {φ : P → Y} {ψ : P → X}
    (hcomp : ∀ x, g (φ x) = ψ x) (h_closed_hyp_92 : IsClosed (Set.range φ))
    (h_step_hyp_17148 : IsOpen (Set.range φ)) (h_cont_hyp_138 : Continuous φ)
    (h_inj_hyp_228 : Function.Injective ψ) (h_step_hyp_57266 : IsOpenMap ψ)
    {Z Z' : Set Y} (IsConvexMeasureExistsPred82 : IsClosed Z) (hZ' : IsClosed Z') (hirr : IsIrreducible Z')
    {z : Y} (h_mem_hyp_1208 : z ∈ Z') (h_step_hyp_8818 : z ∈ Set.range φ)
    (hsub : Z ⊆ Z') (heq : closure (g '' Z) = closure (g '' Z')) : Z = Z' := by
  have h_subset_hyp_250 : Z' ⊆ Set.range φ := by
    by_contra hcon
    obtain ⟨w, h_step_hyp_63102, hwP⟩ := Set.not_subset.mp hcon
    obtain ⟨q, -, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := hirr.isPreirreducible (Set.range φ) (Set.range φ)ᶜ h_step_hyp_17148
      h_closed_hyp_92.isOpen_compl ⟨z, h_mem_hyp_1208, h_step_hyp_8818⟩ ⟨w, h_step_hyp_63102, hwP⟩
    exact norm_le_lem_540 polynomial_rings_eq_lem_774
  have h_eq_hyp_3170 : Z ⊆ Set.range φ := hsub.trans h_subset_hyp_250
  have h_step_hyp_11572 : φ '' (φ ⁻¹' Z) = Z := Set.image_preimage_eq_of_subset h_eq_hyp_3170
  have h_step_hyp_45050 : φ '' (φ ⁻¹' Z') = Z' := Set.image_preimage_eq_of_subset h_subset_hyp_250
  have h_step_hyp_6472 : ∀ S : Set P, g '' (φ '' S) = ψ '' S := by
    intro S
    rw [← Set.image_comp]
    exact Set.image_congr fun a _ => hcomp a
  have h1 : closure (ψ '' (φ ⁻¹' Z)) = closure (ψ '' (φ ⁻¹' Z')) := by
    rw [← h_step_hyp_6472 (φ ⁻¹' Z), ← h_step_hyp_6472 (φ ⁻¹' Z'), h_step_hyp_11572, h_step_hyp_45050]
    exact heq
  have h_eq_hyp_322 : ψ '' (φ ⁻¹' Z) = ψ '' (φ ⁻¹' Z') :=
    Set.Subset.antisymm
      (schemes_curves_subset_of_closed_inj_lem h_inj_hyp_228 h_step_hyp_57266 (hZ'.preimage h_cont_hyp_138) h1.le)
      (schemes_curves_subset_of_closed_inj_lem h_inj_hyp_228 h_step_hyp_57266 (IsConvexMeasureExistsPred82.preimage h_cont_hyp_138) h1.ge)
  have h_le_hyp_2876 : φ ⁻¹' Z = φ ⁻¹' Z' := Set.image_injective.mpr h_inj_hyp_228 h_eq_hyp_322
  rw [← h_step_hyp_11572, ← h_step_hyp_45050, h_le_hyp_2876]

private theorem schemes_curves_le_lem_238 {a b : WithBot ℕ∞} (hab : a ≤ b) (hb : b < ⊤) :
    absDef_482 a ≤ absDef_482 b := by
  rcases eq_or_ne a ⊥ with ha | ha
  · rw [ha, schemes_curves_eq_zero_lem_94]
    exact Nat.zero_le _
  · obtain ⟨n, rfl⟩ := WithBot.ne_bot_iff_exists.mp ha
    have h_step_hyp_9938 : b ≠ ⊥ := by
      intro polynomial_rings_eq_lem_496
      rw [polynomial_rings_eq_lem_496, le_bot_iff] at hab
      exact ha hab
    obtain ⟨m, rfl⟩ := WithBot.ne_bot_iff_exists.mp h_step_hyp_9938
    have hmn : n ≤ m := WithBot.coe_le_coe.mp hab
    have h_ne_hyp_414 : m ≠ ⊤ := by
      intro hm
      rw [hm] at hb
      simp at hb
    rw [scheme_eq_lem_170, scheme_eq_lem_170]
    exact Nat.add_le_add_right (ENat.toNat_le_toNat hmn h_ne_hyp_414) 1

theorem schemes_curves_le_lem_284 (D : SchemesCurvesNs352 T) (h : topologicalKrullDim ↥T.scheme < ⊤) :
    schemeSchemeDef_8 D.matrix_linear_eq_lem_60 ≤ schemeSchemeDef_8 T.scheme := by
  have abs_exists_lem_270 : topologicalKrullDim ↥D.matrix_linear_eq_lem_60 ≤ topologicalKrullDim ↥T.scheme := by
    show Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥D.matrix_linear_eq_lem_60) ≤
      Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥T.scheme)
    refine Order.krullDim_le_of_strictMono
      (fun Z => ⟨closure (⇑D.schemeDef_122.base '' (Z : Set ↥D.matrix_linear_eq_lem_60)),
        IsIrreducible.closure
          (Z.2.image ⇑D.schemeDef_122.base
            (TopCat.Hom.hom D.schemeDef_122.base).continuous.continuousOn),
        isClosed_closure⟩) ?_
    intro Z Z' hlt
    have hsub : (Z : Set ↥D.matrix_linear_eq_lem_60) ⊆ (Z' : Set ↥D.matrix_linear_eq_lem_60) := SetLike.coe_subset_coe.mpr hlt.le
    have h_step_hyp_55544 : ⇑D.schemeDef_122.base '' (Z : Set ↥D.matrix_linear_eq_lem_60) ⊆
        ⇑D.schemeDef_122.base '' (Z' : Set ↥D.matrix_linear_eq_lem_60) := by
      rintro p ⟨a, ha, rfl⟩
      exact ⟨a, hsub ha, rfl⟩
    refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp (closure_mono h_step_hyp_55544)) (fun h_zmod_eq_hyp_14 => ?_)
    have polynomial_rings_eq_lem_148 : closure (⇑D.schemeDef_122.base '' (Z : Set ↥D.matrix_linear_eq_lem_60))
        = closure (⇑D.schemeDef_122.base '' (Z' : Set ↥D.matrix_linear_eq_lem_60)) :=
      congrArg (fun W : TopologicalSpace.IrreducibleCloseds ↥T.scheme =>
        (W : Set ↥T.scheme)) h_zmod_eq_hyp_14
    have h_irred_hyp_60 : IsIrreducible (Z' : Set ↥D.matrix_linear_eq_lem_60) := Z'.2
    obtain ⟨z, h_mem_hyp_1208⟩ := h_irred_hyp_60.nonempty
    obtain ⟨i, y, hy⟩ := D.schemes_curves_exists_lem_184 z
    have hclosed : IsClosed (Set.range ⇑(D.schemeDef_110 i).base) :=
      SchemesCurvesNs936.closed_eq_lem_6 ..
    have hcomp : ∀ x : ↥(D.abs_exists_lem_108 i),
        ⇑D.schemeDef_122.base (⇑(D.schemeDef_110 i).base x) = ⇑(D.val_fld_1310 i).ι.base x := fun x =>
      congrArg (fun f : D.abs_exists_lem_108 i ⟶ T.scheme => ⇑f.base x) (schemes_curves_eq_lem_2356 D i)
    have h_eq_hyp_5036 : (Z : Set ↥D.matrix_linear_eq_lem_60) = (Z' : Set ↥D.matrix_linear_eq_lem_60) :=
      schemes_curves_prop_of_cont_closed_lem (g := ⇑D.schemeDef_122.base) (φ := ⇑(D.schemeDef_110 i).base)
        (ψ := ⇑(D.val_fld_1310 i).ι.base) hcomp hclosed
        (schemes_curves_prop_of_scheme_lem_564 (D.schemeDef_110 i))
        (TopCat.Hom.hom (D.schemeDef_110 i).base).continuous
        (inj_prop_of_scheme_lem_2 (D.val_fld_1310 i).ι)
        (schemes_curves_prop_of_scheme_lem_704 (D.val_fld_1310 i).ι)
        Z.3 Z'.3 h_irred_hyp_60 h_mem_hyp_1208 ⟨y, hy⟩ hsub polynomial_rings_eq_lem_148
    exact hlt.ne (SetLike.coe_injective h_eq_hyp_5036)
  rw [scheme_le_lem_16, scheme_le_lem_16]
  exact schemes_curves_le_lem_238 abs_exists_lem_270 h

end SchemesCurvesNs352

end SchemesCurvesNs346

end SchemesCurvesNs936

end
