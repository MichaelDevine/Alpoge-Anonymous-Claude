import Proofs.SchemesCurves.SemiabelianSpec

noncomputable section

namespace Arithmetic2.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron

namespace SchemesCurvesNs366

section

open CartesianMonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AbelianVariety k}

abbrev gen (R k : Type) [Field k] [CommRing R] [Algebra R k] : Spec (.of k) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R k))

abbrev IsAbsEqPred4 (𝒩 : SchemesCurvesNs618 A R) : Over (Spec (.of R)) := Over.mk 𝒩.hom

abbrev convex_measure_eq_lem_120 (k : Type) [Field k] [Algebra R k] (X : Over (Spec (.of R))) : Over (Spec (.of k)) :=
  Over.mk (pullback.snd X.hom (gen R k))

def IsTensorLiouvilleEqPred10 (X : Over (Spec (.of R))) : Over.mk ((convex_measure_eq_lem_120 k X).hom ≫ gen R k) ⟶ X :=
  Over.homMk (pullback.fst _ _) pullback.condition

variable (𝒩 : SchemesCurvesNs618 A R)

def IsConvexMeasureExistsPred2 {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} (P : Over.mk y ⟶ A.toOver) :
    Over.mk (y ≫ gen R k) ⟶ IsAbsEqPred4 𝒩 :=
  Over.homMk (P.left ≫ 𝒩.generic) (by
    have h := Over.w P
    simp only [Over.mk_hom] at h ⊢
    rw [Category.assoc, 𝒩.isPullback.w, ← Category.assoc, h])

lemma inj_eq_of_mvpoly_poly_lem {T : Over (Spec (.of k))} {u v : T ⟶ A.toOver}
    (h : u.left ≫ 𝒩.generic = v.left ≫ 𝒩.generic) : u = v :=
  Over.OverMorphism.ext (𝒩.isPullback.hom_ext h (by rw [Over.w u, Over.w v]))

lemma schemes_curves_eq_of_scheme_lem_364 {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {P Q : Over.mk y ⟶ A.toOver}
    (h : IsConvexMeasureExistsPred2 𝒩 P = IsConvexMeasureExistsPred2 𝒩 Q) : P = Q :=
  inj_eq_of_mvpoly_poly_lem 𝒩 (congrArg CommaMorphism.left h)

def convexMeasureDef_320 {X : Over (Spec (.of R))} (h : X ⟶ IsAbsEqPred4 𝒩) : convex_measure_eq_lem_120 k X ⟶ A.toOver :=
  Over.homMk (𝒩.isPullback.lift (pullback.fst _ _ ≫ h.left) (pullback.snd _ _) (by
    have e := Over.w h
    simp only [Over.mk_hom] at e
    rw [Category.assoc, e]; exact pullback.condition)) (𝒩.isPullback.lift_snd _ _ _)

@[simp] lemma schemes_curves_eq_lem_272 {X : Over (Spec (.of R))} (h : X ⟶ IsAbsEqPred4 𝒩) :
    (convexMeasureDef_320 𝒩 h).left ≫ 𝒩.generic = pullback.fst _ _ ≫ h.left := by
  simp [convexMeasureDef_320]

lemma schemes_curves_eq_lem_504 {X : Over (Spec (.of R))} (h : X ⟶ IsAbsEqPred4 𝒩) : IsConvexMeasureExistsPred2 𝒩 (convexMeasureDef_320 𝒩 h) = IsTensorLiouvilleEqPred10 X ≫ h := by
  ext; simp [IsConvexMeasureExistsPred2, IsTensorLiouvilleEqPred10]

variable {𝒩}

lemma matrix_linear_eq_of_mvpoly_poly_lem_8 (hN : 𝒩.IsSchemeExistsPred2) {X : Over (Spec (.of R))} [Smooth X.hom] {f g : X ⟶ IsAbsEqPred4 𝒩}
    (h : IsTensorLiouvilleEqPred10 (k := k) X ≫ f = IsTensorLiouvilleEqPred10 X ≫ g) : f = g := by
  have h' : pullback.fst X.hom (gen R k) ≫ f.left = pullback.fst _ _ ≫ g.left :=
    congrArg CommaMorphism.left h
  obtain ⟨F, -, hF⟩ := hN X.left _ X.hom (pullback.snd X.hom (gen R k)) (pullback.fst _ _)
    inferInstance (IsPullback.of_hasPullback _ _) (convexMeasureDef_320 𝒩 f).left (Over.w (convexMeasureDef_320 𝒩 f))
  apply Over.OverMorphism.ext
  rw [hF f.left ⟨Over.w f, (schemes_curves_eq_lem_272 𝒩 f).symm⟩,
    hF g.left ⟨Over.w g, h'.symm.trans (schemes_curves_eq_lem_272 𝒩 f).symm⟩]

lemma schemes_curves_eq_lem_2002 (hN : 𝒩.IsSchemeExistsPred2) {X : Over (Spec (.of R))} [Smooth X.hom] {f g : X ⟶ IsAbsEqPred4 𝒩}
    (h : convexMeasureDef_320 𝒩 f = convexMeasureDef_320 𝒩 g) : f = g :=
  matrix_linear_eq_of_mvpoly_poly_lem_8 hN (by rw [← schemes_curves_eq_lem_504, ← schemes_curves_eq_lem_504, h])

lemma schemes_curves_eq_lem_2966 (hN : 𝒩.IsSchemeExistsPred2) {X : Over (Spec (.of R))} [Smooth X.hom]
    (u : convex_measure_eq_lem_120 k X ⟶ A.toOver) : ∃ f : X ⟶ IsAbsEqPred4 𝒩, convexMeasureDef_320 𝒩 f = u := by
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := hN X.left _ X.hom (pullback.snd X.hom (gen R k)) (pullback.fst _ _)
    inferInstance (IsPullback.of_hasPullback _ _) u.left (Over.w u)
  exact ⟨Over.homMk F h1, inj_eq_of_mvpoly_poly_lem 𝒩 (by rw [schemes_curves_eq_lem_272]; exact h2)⟩

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AbelianVariety k}

instance h_step_hyp_50762 {S : Scheme.{0}} (X Y : Over S) [Smooth X.hom] [Smooth Y.hom] :
    Smooth (X ⊗ Y).hom := by
  rw [Over.tensorObj_hom]; infer_instance

instance h_step_hyp_2758 {S : Scheme.{0}} : Smooth (𝟙_ (Over S)).hom := by
  rw [Over.tensorUnit_hom]
  have : IsOpenImmersion (𝟙 S) := inferInstance
  infer_instance

instance h_step_hyp_2654 (𝒩 : SchemesCurvesNs618 A R) : Smooth (IsAbsEqPred4 𝒩).hom := 𝒩.smooth

variable {𝒩 : SchemesCurvesNs618 A R}

lemma schemes_curves_eq_of_scheme_lem_760 (hB : CombinatoricsGraphNs176) [law : GrpObj (IsAbsEqPred4 𝒩)] (hL : MatrixLinearNs1238 𝒩 law)
    {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} (P Q : Over.mk y ⟶ A.toOver) :
    IsConvexMeasureExistsPred2 𝒩 (P * Q) = IsConvexMeasureExistsPred2 𝒩 P * IsConvexMeasureExistsPred2 𝒩 Q ∧ IsConvexMeasureExistsPred2 𝒩 (1 : Over.mk y ⟶ A.toOver) = 1 := by
  obtain ⟨φ, hφ⟩ := hL
  obtain ⟨B, hB⟩ := hB R k (algebraMap R k) (Grp.mk (Over.mk 𝒩.hom)) Y y (y ≫ gen R k) rfl
  have key : ∀ P : Over.mk y ⟶ A.toOver, B (P ≫ φ.hom.hom) = IsConvexMeasureExistsPred2 𝒩 P := fun P => by
    apply Over.OverMorphism.ext
    rw [hB]
    exact (Category.assoc _ _ _).trans (congrArg (Over.Hom.left P ≫ ·) hφ)
  refine ⟨?_, ?_⟩
  · rw [← key, ← key, ← key, MonObj.mul_comp, map_mul]
  · rw [← key, MonObj.one_comp, map_one]

lemma schemes_curves_prop_lem_40 (hB : CombinatoricsGraphNs176) [law : GrpObj (IsAbsEqPred4 𝒩)] (hL : MatrixLinearNs1238 𝒩 law) :
    IsTensorLiouvilleEqPred10 (k := k) (IsAbsEqPred4 𝒩 ⊗ IsAbsEqPred4 𝒩) ≫ μ = IsConvexMeasureExistsPred2 𝒩 (convexMeasureDef_320 𝒩 (fst _ _) * convexMeasureDef_320 𝒩 (snd _ _)) := by
  rw [(schemes_curves_eq_of_scheme_lem_760 hB hL _ _).1, schemes_curves_eq_lem_504, schemes_curves_eq_lem_504, CategoryTheory.Hom.mul_def, ← comp_lift,
    lift_fst_snd, Category.comp_id]

lemma convex_measure_eq_lem_4284 (hN : 𝒩.IsSchemeExistsPred2) (hB : CombinatoricsGraphNs176) (l₁ l₂ : GrpObj (IsAbsEqPred4 𝒩))
    (h₁ : MatrixLinearNs1238 𝒩 l₁) (h₂ : MatrixLinearNs1238 𝒩 l₂) : l₁ = l₂ := by
  apply GrpObj.ext
  apply MonObj.ext
  apply matrix_linear_eq_of_mvpoly_poly_lem_8 (k := k) hN
  rw [schemes_curves_prop_lem_40 (law := l₁) hB h₁, schemes_curves_prop_lem_40 (law := l₂) hB h₂]

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AbelianVariety k}
  {𝒩 : SchemesCurvesNs618 A R}

def sum_iff_lem {X Z : Over (Spec (.of R))} (h : X ⟶ Z) : convex_measure_eq_lem_120 k X ⟶ convex_measure_eq_lem_120 k Z :=
  Over.homMk (pullback.lift (pullback.fst X.hom (gen R k) ≫ h.left) (pullback.snd _ _)
    (by rw [Category.assoc, Over.w h]; exact pullback.condition)) (pullback.lift_snd _ _ _)

lemma schemes_curves_eq_lem_3278 {X Z : Over (Spec (.of R))} (h : X ⟶ Z) (f : Z ⟶ IsAbsEqPred4 𝒩) :
    convexMeasureDef_320 𝒩 (h ≫ f) = sum_iff_lem h ≫ convexMeasureDef_320 𝒩 f :=
  inj_eq_of_mvpoly_poly_lem 𝒩 (by
    simp only [sum_iff_lem, Over.comp_left, Over.homMk_left, Category.assoc, schemes_curves_eq_lem_272]
    rw [pullback.lift_fst_assoc, Category.assoc])

def ext' (hN : 𝒩.IsSchemeExistsPred2) (X : Over (Spec (.of R))) [Smooth X.hom] (u : convex_measure_eq_lem_120 k X ⟶ A.toOver) :
    X ⟶ IsAbsEqPred4 𝒩 :=
  (schemes_curves_eq_lem_2966 hN u).choose

lemma schemes_curves_eq_lem_938 (hN : 𝒩.IsSchemeExistsPred2) (X : Over (Spec (.of R))) [Smooth X.hom]
    (u : convex_measure_eq_lem_120 k X ⟶ A.toOver) : convexMeasureDef_320 𝒩 (ext' hN X u) = u :=
  (schemes_curves_eq_lem_2966 hN u).choose_spec

def schemesCurvesDef_392 (hN : 𝒩.IsSchemeExistsPred2) : 𝟙_ _ ⟶ IsAbsEqPred4 𝒩 := ext' hN _ 1

def schemesCurvesDef_816 (hN : 𝒩.IsSchemeExistsPred2) : IsAbsEqPred4 𝒩 ⊗ IsAbsEqPred4 𝒩 ⟶ IsAbsEqPred4 𝒩 :=
  ext' hN _ (convexMeasureDef_320 𝒩 (fst _ _) * convexMeasureDef_320 𝒩 (snd _ _))

def schemesCurvesDef_242 (hN : 𝒩.IsSchemeExistsPred2) : IsAbsEqPred4 𝒩 ⟶ IsAbsEqPred4 𝒩 := ext' hN _ (convexMeasureDef_320 𝒩 (𝟙 _))⁻¹

lemma schemes_curves_eq_lem_3788 (hN : 𝒩.IsSchemeExistsPred2) {X : Over (Spec (.of R))} (h : X ⟶ 𝟙_ _) :
    convexMeasureDef_320 𝒩 (h ≫ schemesCurvesDef_392 hN) = 1 := by
  rw [schemes_curves_eq_lem_3278, schemesCurvesDef_392, schemes_curves_eq_lem_938, MonObj.comp_one]

lemma schemes_curves_eq_lem_276 (hN : 𝒩.IsSchemeExistsPred2) {X : Over (Spec (.of R))} (h : X ⟶ IsAbsEqPred4 𝒩 ⊗ IsAbsEqPred4 𝒩) :
    convexMeasureDef_320 𝒩 (h ≫ schemesCurvesDef_816 hN) = convexMeasureDef_320 𝒩 (h ≫ fst _ _) * convexMeasureDef_320 𝒩 (h ≫ snd _ _) := by
  rw [schemes_curves_eq_lem_3278, schemesCurvesDef_816, schemes_curves_eq_lem_938, MonObj.comp_mul, ← schemes_curves_eq_lem_3278, ← schemes_curves_eq_lem_3278]

lemma schemes_curves_eq_lem_3888 (hN : 𝒩.IsSchemeExistsPred2) {X : Over (Spec (.of R))} (h : X ⟶ IsAbsEqPred4 𝒩) :
    convexMeasureDef_320 𝒩 (h ≫ schemesCurvesDef_242 hN) = (convexMeasureDef_320 𝒩 h)⁻¹ := by
  rw [schemes_curves_eq_lem_3278, schemesCurvesDef_242, schemes_curves_eq_lem_938, GrpObj.comp_inv, ← schemes_curves_eq_lem_3278, Category.comp_id]

abbrev schemes_curves_eq_lem_2 (hN : 𝒩.IsSchemeExistsPred2) : GrpObj (IsAbsEqPred4 𝒩) where
  one := schemesCurvesDef_392 hN
  mul := schemesCurvesDef_816 hN
  inv := schemesCurvesDef_242 hN
  one_mul := schemes_curves_eq_lem_2002 hN (by
    rw [schemes_curves_eq_lem_276, whiskerRight_fst, whiskerRight_snd, schemes_curves_eq_lem_3788, _root_.one_mul, leftUnitor_hom])
  mul_one := schemes_curves_eq_lem_2002 hN (by
    rw [schemes_curves_eq_lem_276, whiskerLeft_fst, whiskerLeft_snd, schemes_curves_eq_lem_3788, _root_.mul_one, rightUnitor_hom])
  mul_assoc := schemes_curves_eq_lem_2002 hN (by
    rw [schemes_curves_eq_lem_276, whiskerRight_fst, whiskerRight_snd, schemes_curves_eq_lem_276, ← Category.assoc, schemes_curves_eq_lem_276,
      Category.assoc, whiskerLeft_fst, Category.assoc, whiskerLeft_snd, ← Category.assoc,
      schemes_curves_eq_lem_276, associator_hom_fst, Category.assoc, associator_hom_snd_fst, Category.assoc,
      associator_hom_snd_snd, _root_.mul_assoc])
  left_inv := schemes_curves_eq_lem_2002 hN (by
    rw [schemes_curves_eq_lem_276, lift_fst, lift_snd, schemes_curves_eq_lem_3788, ← Category.id_comp (schemesCurvesDef_242 hN), schemes_curves_eq_lem_3888,
      inv_mul_cancel])
  right_inv := schemes_curves_eq_lem_2002 hN (by
    rw [schemes_curves_eq_lem_276, lift_fst, lift_snd, schemes_curves_eq_lem_3788, ← Category.id_comp (schemesCurvesDef_242 hN), schemes_curves_eq_lem_3888,
      mul_inv_cancel])

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AbelianVariety k}
  {𝒩 : SchemesCurvesNs618 A R}

def computable_eq_lem_48 {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {Z : Over (Spec (.of R))}
    (L : Over.mk (y ≫ gen R k) ⟶ Z) : Over.mk y ⟶ convex_measure_eq_lem_120 k Z :=
  Over.homMk (pullback.lift L.left y (Over.w L)) (pullback.lift_snd _ _ _)

lemma schemes_curves_eq_of_scheme_lem_1054 {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {Z : Over (Spec (.of R))}
    (L : Over.mk (y ≫ gen R k) ⟶ Z) (f : Z ⟶ IsAbsEqPred4 𝒩) : IsConvexMeasureExistsPred2 𝒩 (computable_eq_lem_48 L ≫ convexMeasureDef_320 𝒩 f) = L ≫ f := by
  ext
  simp only [IsConvexMeasureExistsPred2, computable_eq_lem_48, Over.comp_left, Over.homMk_left, Category.assoc, schemes_curves_eq_lem_272]
  rw [pullback.lift_fst_assoc]

lemma schemes_curves_prop_of_scheme_lem_726 (hN : 𝒩.IsSchemeExistsPred2) {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)}
    (P Q : Over.mk y ⟶ A.toOver) : letI := schemes_curves_eq_lem_2 hN; IsConvexMeasureExistsPred2 𝒩 (P * Q) = IsConvexMeasureExistsPred2 𝒩 P * IsConvexMeasureExistsPred2 𝒩 Q := by
  let := schemes_curves_eq_lem_2 hN
  have hP : computable_eq_lem_48 (lift (IsConvexMeasureExistsPred2 𝒩 P) (IsConvexMeasureExistsPred2 𝒩 Q)) ≫ convexMeasureDef_320 𝒩 (fst _ _) = P :=
    schemes_curves_eq_of_scheme_lem_364 𝒩 (by rw [schemes_curves_eq_of_scheme_lem_1054, lift_fst])
  have hQ : computable_eq_lem_48 (lift (IsConvexMeasureExistsPred2 𝒩 P) (IsConvexMeasureExistsPred2 𝒩 Q)) ≫ convexMeasureDef_320 𝒩 (snd _ _) = Q :=
    schemes_curves_eq_of_scheme_lem_364 𝒩 (by rw [schemes_curves_eq_of_scheme_lem_1054, lift_snd])
  have e : IsConvexMeasureExistsPred2 𝒩 P * IsConvexMeasureExistsPred2 𝒩 Q = IsConvexMeasureExistsPred2 𝒩 (computable_eq_lem_48 (lift (IsConvexMeasureExistsPred2 𝒩 P) (IsConvexMeasureExistsPred2 𝒩 Q)) ≫ convexMeasureDef_320 𝒩 (schemesCurvesDef_816 hN)) :=
    (schemes_curves_eq_of_scheme_lem_1054 _ (schemesCurvesDef_816 hN)).symm
  rw [e, schemesCurvesDef_816, schemes_curves_eq_lem_938, MonObj.comp_mul, hP, hQ]

lemma schemes_curves_prop_of_scheme_lem_438 (hN : 𝒩.IsSchemeExistsPred2) {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} :
    letI := schemes_curves_eq_lem_2 hN; IsConvexMeasureExistsPred2 𝒩 (1 : Over.mk y ⟶ A.toOver) = 1 := by
  let := schemes_curves_eq_lem_2 hN
  have e : (1 : Over.mk (y ≫ gen R k) ⟶ IsAbsEqPred4 𝒩) = IsConvexMeasureExistsPred2 𝒩 (computable_eq_lem_48 (toUnit _) ≫ convexMeasureDef_320 𝒩 (schemesCurvesDef_392 hN)) :=
    (schemes_curves_eq_of_scheme_lem_1054 _ (schemesCurvesDef_392 hN)).symm
  rw [e, schemesCurvesDef_392, schemes_curves_eq_lem_938, MonObj.comp_one]

variable (𝒩) in
def schemesCurvesDef_408 [GrpObj (IsAbsEqPred4 𝒩)] : A.toOver ⟶ (injDef (algebraMap R k) (Grp.mk (IsAbsEqPred4 𝒩))).X :=
  Over.homMk 𝒩.isPullback.isoPullback.hom 𝒩.isPullback.isoPullback_hom_snd

lemma schemes_curves_eq_lem_4000 (hB : CombinatoricsGraphNs176) (hN : 𝒩.IsSchemeExistsPred2) : MatrixLinearNs1238 𝒩 (schemes_curves_eq_lem_2 hN) := by
  let := schemes_curves_eq_lem_2 hN
  have key : ∀ T : Over (Spec (.of k)),
      ∃ B : (T ⟶ (injDef (algebraMap R k) (Grp.mk (IsAbsEqPred4 𝒩))).X) ≃*
        (Over.mk (T.hom ≫ gen R k) ⟶ IsAbsEqPred4 𝒩),
        ∀ u : T ⟶ A.toOver, B (u ≫ schemesCurvesDef_408 𝒩) = IsConvexMeasureExistsPred2 𝒩 (y := T.hom) u := by
    intro T
    obtain ⟨B, hB⟩ := hB R k (algebraMap R k) (Grp.mk (IsAbsEqPred4 𝒩)) T.left T.hom (T.hom ≫ gen R k) rfl
    refine ⟨B, fun u => Over.OverMorphism.ext ?_⟩
    rw [hB]
    simp only [schemesCurvesDef_408, IsConvexMeasureExistsPred2, Over.homMk_left]
    exact congrArg (u.left ≫ ·) 𝒩.isPullback.isoPullback_hom_fst
  have core_arithmetic_eq_lem_24212 : η ≫ schemesCurvesDef_408 𝒩 = η[(injDef (algebraMap R k) (Grp.mk (IsAbsEqPred4 𝒩))).X] := by
    obtain ⟨B, hB'⟩ := key (𝟙_ (Over (Spec (.of k))))
    apply B.injective
    rw [hB', MonObj.one_eq_one (M := A.toOver)]
    refine (schemes_curves_prop_of_scheme_lem_438 hN).trans ?_
    rw [MonObj.one_eq_one, map_one]
  have core_arithmetic_le_lem_1004 : μ ≫ schemesCurvesDef_408 𝒩 =
      (schemesCurvesDef_408 𝒩 ⊗ₘ schemesCurvesDef_408 𝒩) ≫ μ[(injDef (algebraMap R k) (Grp.mk (IsAbsEqPred4 𝒩))).X] := by
    obtain ⟨B, hB'⟩ := key (A.toOver ⊗ A.toOver)
    apply B.injective
    have e1 : (μ : A.toOver ⊗ A.toOver ⟶ A.toOver) = fst _ _ * snd _ _ := by
      rw [CategoryTheory.Hom.mul_def, lift_fst_snd, Category.id_comp]
    rw [← lift_fst_comp_snd_comp, ← CategoryTheory.Hom.mul_def, map_mul, hB', hB', hB', e1]
    exact schemes_curves_prop_of_scheme_lem_726 hN _ _
  exact ⟨Grp.homMk'' (A := Grp.mk A.toOver) (B := injDef (algebraMap R k) (Grp.mk (IsAbsEqPred4 𝒩)))
    (schemesCurvesDef_408 𝒩) core_arithmetic_eq_lem_24212 core_arithmetic_le_lem_1004, 𝒩.isPullback.isoPullback_hom_fst⟩

end

end SchemesCurvesNs366

theorem schemes_curves_eq_lem_68 : IsSchemesCurvesEqPred182 := by
  intro hB k R _ _ _ A 𝒩 hN
  exact ⟨SchemesCurvesNs366.schemes_curves_eq_lem_2 hN, SchemesCurvesNs366.schemes_curves_eq_lem_4000 hB hN,
    fun l hl => SchemesCurvesNs366.convex_measure_eq_lem_4284 hN hB l _ hl (SchemesCurvesNs366.schemes_curves_eq_lem_4000 hB hN)⟩

end Arithmetic2.AbelianHeights.Semiabelian
