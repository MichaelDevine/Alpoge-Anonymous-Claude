import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_ideal_closed_lem_6 {A X : Scheme.{u}} (g : A ⟶ X)
    [IsClosedImmersion g] (I : X.IdealSheafData) (hI : I = g.ker) :
    ∃ φ : I.subscheme ⟶ A, IsIso φ ∧ I.subschemeι = φ ≫ g := by
  subst hI
  have : Mono g := inferInstance
  have : Mono (Scheme.Hom.ker g).subschemeι := inferInstance
  have h1 : Scheme.Hom.ker g ≤ Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι :=
    le_of_eq (Scheme.IdealSheafData.ker_subschemeι _).symm
  have h2 : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι ≤ Scheme.Hom.ker g :=
    le_of_eq (Scheme.IdealSheafData.ker_subschemeι _)
  have hφ : IsClosedImmersion.lift g (Scheme.Hom.ker g).subschemeι h1 ≫ g
      = (Scheme.Hom.ker g).subschemeι := by simp
  have hψ : IsClosedImmersion.lift (Scheme.Hom.ker g).subschemeι g h2
      ≫ (Scheme.Hom.ker g).subschemeι = g := by simp
  refine ⟨IsClosedImmersion.lift g (Scheme.Hom.ker g).subschemeι h1,
    ⟨⟨IsClosedImmersion.lift (Scheme.Hom.ker g).subschemeι g h2, ?_, ?_⟩⟩, hφ.symm⟩
  · rw [← cancel_mono (Scheme.Hom.ker g).subschemeι, Category.assoc, hψ, hφ, Category.id_comp]
  · rw [← cancel_mono g, Category.assoc, hφ, hψ, Category.id_comp]

private theorem schemes_curves_eq_of_scheme_lem_1114 {X Y : Scheme.{u}} (e : X ≅ Y) (x : X) :
    e.inv.base (e.hom.base x) = x := by
  simp

private theorem schemes_curves_eq_of_scheme_lem_902 {X Y : Scheme.{u}} (e : X ≅ Y) (y : Y) :
    e.hom.base (e.inv.base y) = y := by
  simp

private theorem schemes_curves_prop_of_scheme_lem_690 {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    IsIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) := by
  have h1 : U ≤ (Opens.map e.inv.base).obj ((Opens.map e.hom.base).obj U) := by
    intro y hy
    show e.hom.base (e.inv.base y) ∈ U
    rw [schemes_curves_eq_of_scheme_lem_902 e y]
    exact hy
  refine ⟨e.inv.resLE ((Opens.map e.hom.base).obj U) U h1, ?_, ?_⟩
  · rw [← cancel_mono (Scheme.Opens.ι ((Opens.map e.hom.base).obj U)), Category.assoc,
      Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      e.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (Scheme.Opens.ι U), Category.assoc,
      Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      e.inv_hom_id, Category.comp_id, Category.id_comp]

theorem schemes_curves_eq_of_ideal_scheme_lem_108 {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) (n : ℕ) :
    IsIdealAbsIdealIffPred2 (J.comap e.hom) n = ⇑e.hom.base ⁻¹' IsIdealAbsIdealIffPred2 J n := by
  have matrix_eq_zero_lem_168 : (J.comap e.hom).comap e.inv = J := by
    rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]
  ext x
  have h1 := schemes_curves_le_of_ideal_scheme_lem_180 e.hom J x
  have h2 := schemes_curves_le_of_ideal_scheme_lem_180 e.inv (J.comap e.hom) (e.hom.base x)
  rw [schemes_curves_eq_of_scheme_lem_1114 e x, matrix_eq_zero_lem_168] at h2
  simp only [Set.mem_preimage, schemes_curves_iff_of_ideal_lem_38]
  exact ⟨fun hm => le_trans hm h2, fun hm => le_trans hm h1⟩

theorem schemes_curves_eq_of_ideal_scheme_lem_586 {X X₁ Y : Scheme.{u}} (π : X₁ ⟶ X) (e : X ≅ Y)
    (Z D : Y.IdealSheafData) :
    idealIdealSchemeDef_4 (π ≫ e.hom) Z D = idealIdealSchemeDef_4 π (Z.comap e.hom) (D.comap e.hom) := by
  have IsConvexMeasureExistsPred82 : Z.comap (π ≫ e.hom) = (Z.comap e.hom).comap π := by
    rw [Scheme.IdealSheafData.comap_comp]
  have hD : D.comap (π ≫ e.hom) = (D.comap e.hom).comap π := by
    rw [Scheme.IdealSheafData.comap_comp]
  rw [schemes_curves_eq_of_ideal_scheme_lem_282, schemes_curves_eq_of_ideal_scheme_lem_282, schemes_curves_eq_of_ideal_scheme_lem_1100,
    schemes_curves_eq_of_ideal_scheme_lem_1100, supp_eq_of_ideal_scheme_lem_14, supp_eq_of_ideal_scheme_lem_14, IsConvexMeasureExistsPred82, hD]

theorem schemes_curves_prop_of_ideal_scheme_lem_106 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData)
    (h : AlgebraicGeometry.Smooth (Z.subschemeι ≫ q)) :
    AlgebraicGeometry.Smooth ((Z.comap e.hom).subschemeι ≫ e.hom ≫ q) := by
  have hsq : Limits.pullback.fst e.hom Z.subschemeι =
      Limits.pullback.snd e.hom Z.subschemeι ≫ Z.subschemeι ≫ e.inv := by
    rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc, e.hom_inv_id,
      Category.comp_id]
  have hsnd : IsIso (Limits.pullback.snd e.hom Z.subschemeι) := inferInstance
  have hci : IsClosedImmersion (Limits.pullback.fst e.hom Z.subschemeι) := by
    rw [hsq]; infer_instance
  obtain ⟨φ, hφ, hcomm⟩ :=
    schemes_curves_eq_of_ideal_closed_lem_6 (Limits.pullback.fst e.hom Z.subschemeι)
      (Z.comap e.hom) rfl
  have := hφ
  have norm_le_lem_26 : (Z.comap e.hom).subschemeι ≫ e.hom =
      (φ ≫ Limits.pullback.snd e.hom Z.subschemeι) ≫ Z.subschemeι := by
    rw [hcomm, Category.assoc, Category.assoc, Limits.pullback.condition]
  rw [← Category.assoc, norm_le_lem_26, Category.assoc]
  have : IsIso (φ ≫ Limits.pullback.snd e.hom Z.subschemeι) := inferInstance
  have : AlgebraicGeometry.Smooth (Z.subschemeι ≫ q) := h
  infer_instance

theorem schemes_curves_eq_of_ideal_lem_316 {X Y : Scheme.{u}} (f : X ⟶ Y) (J : Y.IdealSheafData) (U : Y.Opens) :
    idealSchemeIdealDef_4 (J.comap f) ((Opens.map f.base).obj U) =
      (idealSchemeIdealDef_4 J U).comap (f.resLE U ((Opens.map f.base).obj U) le_rfl) := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_962, schemes_curves_eq_of_ideal_scheme_lem_962, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, Scheme.Hom.resLE_comp_ι]

private theorem scheme_eq_lem_344 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) {U : Y.Opens} {m : ℕ}
    (c : SchemesCurvesNs632 q U m) :
    (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl ≫ c.map) ≫ schemesCurvesDef_378 k m =
      Scheme.Opens.ι ((Opens.map e.hom.base).obj U) ≫ (e.hom ≫ q) := by
  rw [Category.assoc, c.val_fld_5964, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]

private theorem schemes_curves_prop_of_scheme_lem_406 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) {U : Y.Opens} {m : ℕ}
    (c : SchemesCurvesNs632 q U m) :
    AlgebraicGeometry.Etale
      (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl ≫ c.map) := by
  have : IsIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) := schemes_curves_prop_of_scheme_lem_690 e U
  have : AlgebraicGeometry.Etale (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) :=
    inferInstance
  have : AlgebraicGeometry.Etale c.map := c.val_fld_5402
  infer_instance

def SchemesCurvesNs632.convex_measure_le_lem_14 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) {U : Y.Opens} {m : ℕ}
    (c : SchemesCurvesNs632 q U m) : SchemesCurvesNs632 (e.hom ≫ q) ((Opens.map e.hom.base).obj U) m where
  map := e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl ≫ c.map
  val_fld_5964 := scheme_eq_lem_344 q e c
  val_fld_5402 := schemes_curves_prop_of_scheme_lem_406 q e c

theorem SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_620 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) {U : Y.Opens} {m : ℕ}
    (c : SchemesCurvesNs632 q U m) (S : Finset (Fin m)) :
    (SchemesCurvesNs632.convex_measure_le_lem_14 q e c).mvpolyPolyIdealDef_54 S =
      (c.mvpolyPolyIdealDef_54 S).comap (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) := by
  rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210]
  show (idealDef_246 k m S).comap
      (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl ≫ c.map) = _
  rw [Scheme.IdealSheafData.comap_comp]

theorem schemes_curves_eq_of_ideal_scheme_lem_300 {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData)
    (F : List Y.IdealSheafData) (h : SchemesCurvesBaseNs2 q Z F) :
    SchemesCurvesBaseNs2 (e.hom ≫ q) (Z.comap e.hom) (F.map (fun D => D.comap e.hom)) := by
  unfold SchemesCurvesBaseNs2 at h ⊢
  intro x hx
  have hx1 : x ∈ IsIdealAbsIdealIffPred2 (Z.comap e.hom) 1 := (supp_iff_of_ideal_lem_2 _ _).2 hx
  rw [schemes_curves_eq_of_ideal_scheme_lem_108 e Z 1] at hx1
  have hx' : e.hom.base x ∈ Z.support := (supp_iff_of_ideal_lem_2 _ _).1 hx1
  obtain ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩ := h (e.hom.base x) hx'
  refine ⟨(Opens.map e.hom.base).obj U, hU, m, SchemesCurvesNs632.convex_measure_le_lem_14 q e c, a, S, ?_, ?_, ?_, ?_⟩
  · simpa using h1
  · intro i hi hai
    have hi' : i < F.length := by simpa using hi
    have mvpoly_poly_coeff_eq_lem_106 : (List.map (fun D => D.comap e.hom) F)[i] = (F[i]'hi').comap e.hom := by
      simp
    rw [mvpoly_poly_coeff_eq_lem_106, schemes_curves_eq_of_ideal_lem_316, h2 i hi' hai]
    exact Scheme.IdealSheafData.comap_top _
  · intro i hi t hai
    have hi' : i < F.length := by simpa using hi
    have mvpoly_poly_coeff_eq_lem_106 : (List.map (fun D => D.comap e.hom) F)[i] = (F[i]'hi').comap e.hom := by
      simp
    rw [mvpoly_poly_coeff_eq_lem_106, schemes_curves_eq_of_ideal_lem_316, h3 i hi' t hai, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_620]
  · rw [schemes_curves_eq_of_ideal_lem_316, h4, SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_620]

theorem schemes_curves_prop_lem_244 : IdealSchemeStruct56.{u} where
  schemes_curves_eq_of_ideal_scheme_lem_246 := fun e J n => schemes_curves_eq_of_ideal_scheme_lem_108 e J n
  schemes_curves_eq_of_ideal_lem_254 := fun q e Z F h => schemes_curves_eq_of_ideal_scheme_lem_300 q e Z F h
  scheme_fld_2 := fun q e Z h => schemes_curves_prop_of_ideal_scheme_lem_106 q e Z h
  scheme_fld_16 := fun π e Z D => schemes_curves_eq_of_ideal_scheme_lem_586 π e Z D

end SchemesCurvesNs936

end
