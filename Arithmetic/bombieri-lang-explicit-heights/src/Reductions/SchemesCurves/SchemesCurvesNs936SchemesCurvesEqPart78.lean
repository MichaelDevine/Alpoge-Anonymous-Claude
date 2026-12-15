import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdeal74
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart56
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves180
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal20
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly18
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs70

private theorem schemes_curves_eq_of_ideal_scheme_lem_826 {W : Scheme.{u}} (l : List W.IdealSheafData) :
    List.map (fun D : W.IdealSheafData => D.comap (𝟙 W)) l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [Scheme.IdealSheafData.comap_id]

private theorem schemes_curves_eq_lem_3312 {α : Type*} (A : List α) (e : α) (j n : ℕ)
    (hj : j < A.length) (hn : n = A.length - 1) :
    List.take n ((A ++ [e]).eraseIdx j) = A.eraseIdx j := by
  subst hn
  have hlen : (A.eraseIdx j).length = A.length - 1 := by
    rw [List.length_eraseIdx, if_pos hj]
  rw [List.eraseIdx_append_of_lt_length hj, ← hlen, List.take_left]

private theorem schemes_curves_eq_lem_2474 {α : Type*} (A : List α) (j n : ℕ) (hj : j < A.length)
    (hn : n = A.length - 1) : List.take n (A.eraseIdx j) = A.eraseIdx j := by
  subst hn
  refine List.take_of_length_le ?_
  rw [List.length_eraseIdx, if_pos hj]

private theorem ideal_eq_of_scheme_lem_46 {Y : Scheme.{u}} (m : ℕ) :
    (⊤ : Y.IdealSheafData) ^ m = ⊤ := by
  rw [← Scheme.IdealSheafData.one_eq_top, one_pow]

private theorem schemes_curves_eq_of_ideal_scheme_lem_898 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (A F : X.IdealSheafData) (F' : Y.IdealSheafData) (m : ℕ) (hF' : F' = F.comap g)
    (h_step_hyp_53988 : SchemesCurvesNs714 F') (hex : ∃ B : X.IdealSheafData, F ^ m * B = A) :
    mvpolyPolyDef_18 (A.comap g) F' m = (mvpolyPolyDef_18 A F m).comap g := by
  have h_step_hyp_8128 : F ^ m * mvpolyPolyDef_18 A F m = A := schemes_curves_eq_of_ideal_scheme_lem_1084 A F m hex
  have mvpoly_poly_ideal_exists_lem_42 : F' ^ m * (mvpolyPolyDef_18 A F m).comap g = A.comap g := by
    rw [hF', ← Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36, ← Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, h_step_hyp_8128]
  have h_step_hyp_43134 : F' ^ m * mvpolyPolyDef_18 (A.comap g) F' m = A.comap g :=
    schemes_curves_eq_of_ideal_scheme_lem_1084 (A.comap g) F' m ⟨_, mvpoly_poly_ideal_exists_lem_42⟩
  exact (h_step_hyp_53988.pow m).schemes_curves_eq_of_ideal_lem_188 (h_step_hyp_43134.trans mvpoly_poly_ideal_exists_lem_42.symm)

private theorem schemes_curves_prop_of_ideal_scheme_lem_472 {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hX : AlgebraicGeometry.IsNoetherian X) (hY : AlgebraicGeometry.IsNoetherian Y)
    (matrix_linear_exists_of_mvpoly_poly_lem_80 : AlgebraicGeometry.Flat g)
    (Z : X.IdealSheafData) (IsConvexMeasureExistsPred82 : SchemesCurvesNs742 (𝟙 X) Z) (Z' : Y.IdealSheafData) (hZ' : Z' = Z.comap g)
    (B : List X.IdealSheafData) (E : List Y.IdealSheafData)
    (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 (List.map (fun D => D.comap g) B) E)
    (j : ℕ) (hj : j < B.length) (h_le_hyp_9772 : j < E.length)
    (h_step_hyp_61534 : List.take (j + 1) E = List.take (j + 1) (List.map (fun D => D.comap g) B)) :
    SchemesCurvesNs932.SchemesCurvesNs256
      (List.take (E.length - 1)
        ((List.map (idealIdealSchemeDef_4 (𝟙 Y) Z') (List.map (fun D => D.comap (𝟙 Y)) E)
          ++ [idealIdealSchemeDef_24 (𝟙 Y) Z']).eraseIdx j))
      (List.map (fun D => D.comap g)
        (List.take (B.length - 1)
          ((List.map (idealIdealSchemeDef_4 (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) B)
            ++ [idealIdealSchemeDef_24 (𝟙 X) Z]).eraseIdx j))) := by
  have := hX
  have := hY
  have := matrix_linear_exists_of_mvpoly_poly_lem_80
  subst hZ'
  have hst : ∀ D : X.IdealSheafData,
      (idealIdealSchemeDef_4 (𝟙 X) Z D).comap g
        = idealIdealSchemeDef_4 (𝟙 Y) (Z.comap g) (D.comap g) := fun D =>
    schemes_curves_eq_of_ideal_scheme_lem_794 (𝟙 X) g (𝟙 Y) g
      (CategoryTheory.IsPullback.id_vert g) Z D IsConvexMeasureExistsPred82
  have hcomp : List.map ((fun D : X.IdealSheafData => D.comap g)
        ∘ idealIdealSchemeDef_4 (𝟙 X) Z) B
      = List.map (idealIdealSchemeDef_4 (𝟙 Y) (Z.comap g))
          (List.map (fun D : X.IdealSheafData => D.comap g) B) := by
    rw [List.map_map]
    exact List.map_congr_left (fun D _ => hst D)
  rw [schemes_curves_eq_of_ideal_scheme_lem_826, schemes_curves_eq_of_ideal_scheme_lem_826,
    schemes_curves_eq_lem_3312 (List.map (idealIdealSchemeDef_4 (𝟙 Y) (Z.comap g)) E)
      (idealIdealSchemeDef_24 (𝟙 Y) (Z.comap g)) j (E.length - 1) (by simpa using h_le_hyp_9772) (by simp),
    schemes_curves_eq_lem_3312 (List.map (idealIdealSchemeDef_4 (𝟙 X) Z) B)
      (idealIdealSchemeDef_24 (𝟙 X) Z) j (B.length - 1) (by simpa using hj) (by simp),
    ← List.eraseIdx_map, List.map_map, hcomp]
  refine ((SchemesCurvesNs932.SchemesCurvesNs256.map (idealIdealSchemeDef_4 (𝟙 Y) (Z.comap g))
    (ideal_eq_of_scheme_lem_102 (𝟙 Y) (Z.comap g)) h_step_hyp_35208).schemes_curves_prop_of_ideal_scheme_lem_2 j ?_).symm
  rw [← List.map_take, ← List.map_take, ← List.map_take, h_step_hyp_61534, List.map_take]

theorem schemes_curves_prop_of_ideal_lem_396
    (h_step_hyp_26878 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      (∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * idealDef_124 T j hj ^ T.mult = T.ideal)
    (val_fld_2040 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (j : ℕ) (hj : j < T.boundary.length), SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj)) :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
        ∀ (E' : List Y.IdealSheafData),
          SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (h_le_hyp_9772 : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.schemeDef_36 Y q h).boundary →
            ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs →
            T.IsSchemesCurvesIffPred20 →
            idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 = (idealDef_124 T j hj).comap h →
              idealDef_6 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 =
                (idealDef_6 T j hj).comap h := by
  intro T hV Y q h polynomial_rings_eq_of_mvpoly_poly_lem_560 hq E' h_step_hyp_35208 j hj h_le_hyp_9772 h_step_hyp_61534 hV' hO hpre
  have h_mvpoly_poly_eq_hyp_16 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞) :=
    (SchemesCurvesNs932.schemes_curves_le_lem_36 T).1 hO
  have hex : ∃ B : T.scheme.IdealSheafData, idealDef_124 T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := h_step_hyp_26878 T hV h_mvpoly_poly_eq_hyp_16 j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have h_step_hyp_53988 : SchemesCurvesNs714 (idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772) := by
    have hb := val_fld_2040 ((T.schemeDef_36 Y q h).idealDef_138 E') hV' j h_le_hyp_9772
    have hc := schemes_curves_prop_of_ideal_scheme_lem_522 hb
    rwa [schemes_curves_eq_of_ideal_scheme_lem_404, Scheme.IdealSheafData.comap_id] at hc
  have key := schemes_curves_eq_of_ideal_scheme_lem_898 h T.ideal (idealDef_124 T j hj)
      (idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772) T.mult hpre h_step_hyp_53988 hex
  simp only [idealDef_6, schemes_curves_eq_of_ideal_scheme_lem_404, Scheme.IdealSheafData.comap_id]
  exact key

theorem schemes_curves_prop_of_ideal_lem_374
    (h_step_hyp_10456 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      (∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * idealDef_124 T j hj ^ T.mult = T.ideal)
    (val_fld_2040 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (j : ℕ) (hj : j < T.boundary.length), SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj)) :
    ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.schemesCurvesDef_52 = q →
        ∀ (E' : List Y.IdealSheafData),
          SchemesCurvesNs932.SchemesCurvesNs256 (T.schemeDef_36 Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (h_le_hyp_9772 : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.schemeDef_36 Y q h).boundary →
            ((T.schemeDef_36 Y q h).idealDef_138 E').CoreArithmeticModelNs →
            T.IsSchemesCurvesIffPred20 →
            idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772 = (idealDef_124 T j hj).comap h →
              SchemesCurvesNs932.SchemesCurvesNs256
                (List.take (E'.length - 1)
                  ((idealDef_294 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772).eraseIdx j))
                (List.map (fun D => D.comap h)
                  (List.take (T.boundary.length - 1) ((idealDef_294 T j hj).eraseIdx j))) := by
  intro T hV Y q h polynomial_rings_eq_of_mvpoly_poly_lem_560 hq E' h_step_hyp_35208 j hj h_le_hyp_9772 h_step_hyp_61534 hV' hO hpre
  have hsmooth : AlgebraicGeometry.Smooth h := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_step_hyp_21574 : (T.schemeDef_36 Y q h).boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary :=
    SchemesCurvesNs932.schemes_curves_eq_of_scheme_lem_1166 T Y q h
  rw [h_step_hyp_21574] at h_step_hyp_35208 h_step_hyp_61534
  exact schemes_curves_prop_of_ideal_scheme_lem_472 h hV.schemes_curves_eq_lem_40 hV'.schemes_curves_eq_lem_40 inferInstance
    (idealDef_124 T j hj) (val_fld_2040 T hV j hj)
    (idealDef_124 ((T.schemeDef_36 Y q h).idealDef_138 E') j h_le_hyp_9772) hpre
    T.boundary E' h_step_hyp_35208 j hj h_le_hyp_9772 h_step_hyp_61534

theorem schemes_curves_prop_of_ideal_lem_130
    (h_step_hyp_26878 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      (∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * idealDef_124 T j hj ^ T.mult = T.ideal)
    (h_step_hyp_58578 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (j : ℕ) (hj : j < T.boundary.length), SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs)
    (hO : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (htop : (idealDef_124 T j hj).comap h = ⊤) :
    (idealDef_6 T j hj).comap h = (idealDef_126 T).comap h := by
  have hex : ∃ B : T.scheme.IdealSheafData, idealDef_124 T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := h_step_hyp_26878 T hV hO j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have h_step_hyp_8128 : idealDef_124 T j hj ^ T.mult * mvpolyPolyDef_18 T.ideal (idealDef_124 T j hj) T.mult = T.ideal :=
    schemes_curves_eq_of_ideal_scheme_lem_1084 T.ideal (idealDef_124 T j hj) T.mult hex
  have mvpoly_poly_ideal_exists_lem_42 := congrArg (fun I : T.scheme.IdealSheafData => I.comap h) h_step_hyp_8128
  simp only [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36, htop,
    ideal_eq_of_scheme_lem_46, Scheme.IdealSheafData.top_mul] at mvpoly_poly_ideal_exists_lem_42
  simp only [idealDef_6, idealDef_126, schemes_curves_eq_of_ideal_scheme_lem_404,
    Scheme.IdealSheafData.comap_id]
  exact mvpoly_poly_ideal_exists_lem_42

theorem schemes_curves_prop_of_ideal_lem_32
    (h_step_hyp_10456 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      (∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * idealDef_124 T j hj ^ T.mult = T.ideal)
    (h_step_hyp_58578 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (j : ℕ) (hj : j < T.boundary.length), SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs)
    (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (htop : (idealDef_124 T j hj).comap h = ⊤) :
    SchemesCurvesNs932.SchemesCurvesNs256
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((idealDef_294 T j hj).eraseIdx j)))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((idealDef_74 T).eraseIdx j))) := by
  have h_step_hyp_2428 : AlgebraicGeometry.IsNoetherian T.scheme := hV.schemes_curves_eq_lem_40
  have h_step_hyp_2438 : ∀ D : T.scheme.IdealSheafData,
      (idealIdealSchemeDef_4 (𝟙 T.scheme) (idealDef_124 T j hj) D).comap h = D.comap h := by
    intro D
    have hg : ((idealDef_124 T j hj).comap (𝟙 T.scheme)).comap h = ⊤ := by
      rw [Scheme.IdealSheafData.comap_id]; exact htop
    have h2 := schemes_curves_eq_of_ideal_scheme_lem_792 (𝟙 T.scheme) (idealDef_124 T j hj) D h hg
    rw [h2, Scheme.IdealSheafData.comap_id]
  have h_step_hyp_14068 : idealDef_294 T j hj
      = List.map (idealIdealSchemeDef_4 (𝟙 T.scheme) (idealDef_124 T j hj))
          (List.map (fun D : T.scheme.IdealSheafData => D.comap (𝟙 T.scheme)) T.boundary)
        ++ [idealIdealSchemeDef_24 (𝟙 T.scheme) (idealDef_124 T j hj)] := rfl
  have hR : idealDef_294 T j hj
      = List.map (idealIdealSchemeDef_4 (𝟙 T.scheme) (idealDef_124 T j hj)) T.boundary
        ++ [idealIdealSchemeDef_24 (𝟙 T.scheme) (idealDef_124 T j hj)] := by
    rw [h_step_hyp_14068, schemes_curves_eq_of_ideal_scheme_lem_826]
  have key : List.map (fun D : T.scheme.IdealSheafData => D.comap h)
        ((List.map (idealIdealSchemeDef_4 (𝟙 T.scheme) (idealDef_124 T j hj)) T.boundary).eraseIdx j)
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) (T.boundary.eraseIdx j) := by
    rw [← List.eraseIdx_map, ← List.eraseIdx_map, List.map_map]
    congr 1
    exact List.map_congr_left (fun D _ => h_step_hyp_2438 D)
  rw [hR, ideal_lt_lem_2 T,
    schemes_curves_eq_lem_3312
      (List.map (idealIdealSchemeDef_4 (𝟙 T.scheme) (idealDef_124 T j hj)) T.boundary)
      (idealIdealSchemeDef_24 (𝟙 T.scheme) (idealDef_124 T j hj)) j (T.boundary.length - 1)
      (by simpa using hj) (by simp),
    schemes_curves_eq_lem_2474 T.boundary j (T.boundary.length - 1) hj rfl, key]
  exact SchemesCurvesNs122.ideal_eq_lem_482 _

theorem schemes_curves_prop_of_ideal_lem_56
    (h_step_hyp_26878 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      (∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * idealDef_124 T j hj ^ T.mult = T.ideal)
    (val_fld_2040 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (j : ℕ) (hj : j < T.boundary.length), SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs)
    (hO : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.injDef K f).scheme.IdealSheafData)
    (h_step_hyp_36138 : SchemesCurvesNs932.SchemesCurvesNs256 E' (T.injDef K f).boundary)
    (h_le_hyp_9772 : j < E'.length)
    (h_step_hyp_51404 : List.take (j + 1) E' = List.take (j + 1) (T.injDef K f).boundary)
    (hV' : ((T.injDef K f).idealDef_138 E').CoreArithmeticModelNs)
    (hpre : idealDef_124 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772 =
      (idealDef_124 T j hj).comap (schemesCurvesDef_180 T K f)) :
    idealDef_6 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772 =
      (idealDef_6 T j hj).comap (schemesCurvesDef_180 T K f) := by
  have hex : ∃ B : T.scheme.IdealSheafData, idealDef_124 T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := h_step_hyp_26878 T hV hO j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have h_step_hyp_53988 : SchemesCurvesNs714 (idealDef_124 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772) := by
    have hb := val_fld_2040 ((T.injDef K f).idealDef_138 E') hV' j h_le_hyp_9772
    have hc := schemes_curves_prop_of_ideal_scheme_lem_522 hb
    rwa [schemes_curves_eq_of_ideal_scheme_lem_404, Scheme.IdealSheafData.comap_id] at hc
  have key := schemes_curves_eq_of_ideal_scheme_lem_898 (schemesCurvesDef_180 T K f) T.ideal
      (idealDef_124 T j hj)
      (idealDef_124 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772) T.mult hpre h_step_hyp_53988 hex
  simp only [idealDef_6, schemes_curves_eq_of_ideal_scheme_lem_404, Scheme.IdealSheafData.comap_id]
  exact key

theorem schemes_curves_prop_of_ideal_lem_122
    (h_step_hyp_10456 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      (∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * idealDef_124 T j hj ^ T.mult = T.ideal)
    (val_fld_2040 : ∀ (T : SchemesCurvesNs932.{u}), T.CoreArithmeticModelNs →
      ∀ (j : ℕ) (hj : j < T.boundary.length), SchemesCurvesNs742 (𝟙 T.scheme) (idealDef_124 T j hj))
    (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs)
    (h_step_hyp_7574 : ∀ x : ↥T.scheme, idealIdealDef_62 T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.injDef K f).scheme.IdealSheafData)
    (h_step_hyp_35208 : SchemesCurvesNs932.SchemesCurvesNs256 E' (T.injDef K f).boundary)
    (h_le_hyp_9772 : j < E'.length)
    (h_step_hyp_61534 : List.take (j + 1) E' = List.take (j + 1) (T.injDef K f).boundary)
    (hV' : ((T.injDef K f).idealDef_138 E').CoreArithmeticModelNs)
    (hpre : idealDef_124 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772 =
      (idealDef_124 T j hj).comap (schemesCurvesDef_180 T K f)) :
    SchemesCurvesNs932.SchemesCurvesNs256
      (List.take (E'.length - 1)
        ((idealDef_294 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772).eraseIdx j))
      (List.map (fun D => D.comap (schemesCurvesDef_180 T K f))
        (List.take (T.boundary.length - 1) ((idealDef_294 T j hj).eraseIdx j))) := by
  have h_step_hyp_21574 : (T.injDef K f).boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap (schemesCurvesDef_180 T K f))
          T.boundary := SchemesCurvesNs932.schemes_curves_eq_lem_1090 T K f
  rw [h_step_hyp_21574] at h_step_hyp_35208 h_step_hyp_61534
  exact schemes_curves_prop_of_ideal_scheme_lem_472 (schemesCurvesDef_180 T K f) hV.schemes_curves_eq_lem_40
    hV'.schemes_curves_eq_lem_40 inferInstance
    (idealDef_124 T j hj) (val_fld_2040 T hV j hj)
    (idealDef_124 ((T.injDef K f).idealDef_138 E') j h_le_hyp_9772) hpre
    T.boundary E' h_step_hyp_35208.symm j hj h_le_hyp_9772 h_step_hyp_61534

end SchemesCurvesNs70

end SchemesCurvesNs936

end
