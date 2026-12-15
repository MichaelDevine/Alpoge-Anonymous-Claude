import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart21
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart57
import Reductions.SchemesCurves.SchemesCurvesNs936Surj8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart73
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNe
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEqSchemePart7
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves1666
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbsScheme
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal126
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPoly18
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs968

private theorem schemes_curves_iff_lem_140 {α : Type u} [TopologicalSpace α]
    (S : TopologicalSpace.Closeds α) (x : α) : x ∈ S.compl ↔ x ∉ S := Iff.rfl

private theorem ideal_eq_of_scheme_lem_68 {Y : Scheme.{u}} (F : Y.IdealSheafData) :
    matrixLinearDef_12 F (⊤ : Y.IdealSheafData) = ⊤ := by
  have h := schemes_curves_le_of_ideal_scheme_lem_156 (𝟙 Y) F (⊤ : Y.IdealSheafData)
  rw [schemes_curves_eq_of_ideal_scheme_lem_40, Scheme.IdealSheafData.comap_id,
    Scheme.IdealSheafData.comap_id] at h
  exact top_le_iff.mp h

private theorem schemes_curves_eq_of_ideal_scheme_lem_438 {X : Scheme.{u}} (A B : X.IdealSheafData) (U : X.Opens) :
    idealSchemeIdealDef_4 (A * B) U = idealSchemeIdealDef_4 A U * idealSchemeIdealDef_4 B U :=
  Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502 A B U.ι

private theorem schemes_curves_eq_of_ideal_scheme_lem_1034 {X : Scheme.{u}} [IsLocallyNoetherian X]
    (Z D : X.IdealSheafData) (U : X.Opens) :
    idealSchemeIdealDef_4 (idealIdealSchemeDef_4 (𝟙 X) Z D) U =
      matrixLinearDef_12 (idealSchemeIdealDef_4 Z U) (idealSchemeIdealDef_4 D U) := by
  have h1 := schemes_curves_eq_of_ideal_scheme_lem_514 (𝟙 X) Z D U
  have h2 := schemes_curves_eq_of_ideal_scheme_lem_238 U (𝟙 U.toScheme) Z D
  rw [Category.id_comp] at h2
  rw [h1, Category.comp_id, h2, schemes_curves_eq_of_ideal_scheme_lem_40, Scheme.IdealSheafData.comap_id,
    Scheme.IdealSheafData.comap_id]

private theorem schemes_curves_eq_of_abs_lem_14 {α : Type u} (g : α → α) : ∀ l : List α,
    (∀ (i : ℕ) (h : i < l.length), g (l[i]'h) = l[i]'h) → l.map g = l
  | [], _ => rfl
  | a :: t, h => by
      have h0 : g a = a := h 0 (Nat.succ_pos _)
      have ht : t.map g = t :=
        schemes_curves_eq_of_abs_lem_14 g t (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
      rw [List.map_cons, h0, ht]

private theorem schemes_curves_eq_of_abs_lem_12 {α : Type u} (g : α → α) : ∀ (l : List α) (j : ℕ),
    (∀ (i : ℕ) (h : i < l.length), i ≠ j → g (l[i]'h) = l[i]'h) →
    (l.map g).eraseIdx j = l.eraseIdx j
  | [], _, _ => rfl
  | _ :: t, 0, h => by
      have ht : t.map g = t :=
        schemes_curves_eq_of_abs_lem_14 g t
          (fun i hi => h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_ne_zero i))
      show t.map g = t
      exact ht
  | a :: t, (m + 1), h => by
      have h0 : g a = a := h 0 (Nat.succ_pos _) (Nat.succ_ne_zero m).symm
      have ht := schemes_curves_eq_of_abs_lem_12 g t m
        (fun i hi hij => h (i + 1) (Nat.succ_lt_succ hi) (fun e => hij (by omega)))
      show g a :: (t.map g).eraseIdx m = a :: t.eraseIdx m
      rw [h0, ht]

theorem schemes_curves_eq_lem_3024 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) (i : ℕ) (hi : i < T.boundary.length) (hij : i ≠ j) :
    idealIdealSchemeDef_4 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)
        ((T.boundary.get ⟨i, hi⟩).comap (𝟙 T.scheme)) = T.boundary.get ⟨i, hi⟩ := by
  have := hV.schemes_curves_eq_lem_40
  rw [Scheme.IdealSheafData.comap_id]
  refine schemes_curves_eq_of_ideal_scheme_lem_168 _ _ fun x => ?_
  by_cases hx : x ∈ (SchemesCurvesNs70.idealDef_124 T j hj).support
  · obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
      schemes_curves_exists_of_supp_lem T hV j hj x hx
    refine ⟨U, hxU, ?_⟩
    rw [schemes_curves_eq_of_ideal_scheme_lem_1034, hZU]
    cases hai : a i with
    | none =>
        rw [hnone i hi hai]
        exact ideal_eq_of_scheme_lem_68 _
    | some t =>
        have val_prod_le_lem_4 : t ≠ b := by
          intro e
          apply hij
          refine hinj i j hi hj b ?_ hab
          rw [hai, e]
        have ht := hsome i hi t hai
        have polynomial_rings_eq_lem_774 : QuasiCompact
            (schemeIdealSchemeDef_6 (SchemesCurvesNs70.idealDef_124 T j hj) (T.boundary.get ⟨i, hi⟩)) :=
          schemes_curves_prop_of_ideal_scheme_lem_10 _ _
        have norm_le_lem_540 := schemes_curves_prop_of_ideal_scheme_lem_60
          (SchemesCurvesNs70.idealDef_124 T j hj) (T.boundary.get ⟨i, hi⟩) U
        rw [hZU, ht] at norm_le_lem_540
        have := norm_le_lem_540
        rw [ht]
        exact c.schemes_curves_eq_of_scheme_lem_1088 t b val_prod_le_lem_4
  · refine ⟨(SchemesCurvesNs70.idealDef_124 T j hj).support.compl,
      (schemes_curves_iff_lem_140 _ _).mpr hx, ?_⟩
    have hst := schemes_curves_eq_of_ideal_supp_lem (𝟙 T.scheme)
      (SchemesCurvesNs70.idealDef_124 T j hj) (T.boundary.get ⟨i, hi⟩)
      (SchemesCurvesNs70.idealDef_124 T j hj).support.compl
      (fun y hy => by
        have h' : y ∉ (SchemesCurvesNs70.idealDef_124 T j hj).support :=
          (schemes_curves_iff_lem_140 _ y).mp hy
        simpa using h')
    rw [hst, Scheme.IdealSheafData.comap_id]

theorem schemes_curves_prop_lem_834 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsIdealSchemePropPred2 T.schemesCurvesDef_52 (SchemesCurvesNs70.idealDef_124 T j hj) :=
  ⟨schemes_curves_prop_lem_70 T hV j hj, schemes_curves_prop_lem_152 T hV j hj⟩

theorem schemes_curves_eq_lem_2698 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) :
    idealIdealSchemeDef_4 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)
          ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme)) *
        SchemesCurvesNs70.idealDef_124 T j hj =
      T.boundary.get ⟨j, hj⟩ := by
  have := hV.schemes_curves_eq_lem_40
  rw [Scheme.IdealSheafData.comap_id]
  refine schemes_curves_eq_of_ideal_scheme_lem_168 _ _ fun x => ?_
  by_cases hx : x ∈ (SchemesCurvesNs70.idealDef_124 T j hj).support
  · obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
      schemes_curves_exists_of_supp_lem T hV j hj x hx
    refine ⟨U, hxU, ?_⟩
    have h_norm_hyp_46 := hsome j hj b hab
    have polynomial_rings_eq_lem_774 : QuasiCompact
        (schemeIdealSchemeDef_6 (SchemesCurvesNs70.idealDef_124 T j hj) (T.boundary.get ⟨j, hj⟩)) :=
      schemes_curves_prop_of_ideal_scheme_lem_10 _ _
    have norm_le_lem_540 := schemes_curves_prop_of_ideal_scheme_lem_60
      (SchemesCurvesNs70.idealDef_124 T j hj) (T.boundary.get ⟨j, hj⟩) U
    rw [hZU, h_norm_hyp_46] at norm_le_lem_540
    have := norm_le_lem_540
    rw [schemes_curves_eq_of_ideal_scheme_lem_438, schemes_curves_eq_of_ideal_scheme_lem_1034, hZU, h_norm_hyp_46,
      c.schemes_curves_eq_of_scheme_lem_1032 b, Scheme.IdealSheafData.top_mul]
  · refine ⟨(SchemesCurvesNs70.idealDef_124 T j hj).support.compl,
      (schemes_curves_iff_lem_140 _ _).mpr hx, ?_⟩
    have h_step_hyp_29724 : idealSchemeIdealDef_4 (SchemesCurvesNs70.idealDef_124 T j hj)
        (SchemesCurvesNs70.idealDef_124 T j hj).support.compl = ⊤ := by
      have h := schemes_curves_eq_of_ideal_supp_lem_18 (𝟙 T.scheme)
        (SchemesCurvesNs70.idealDef_124 T j hj) (SchemesCurvesNs70.idealDef_124 T j hj).support.compl
        (fun y hy => by
          have h' : y ∉ (SchemesCurvesNs70.idealDef_124 T j hj).support :=
            (schemes_curves_iff_lem_140 _ y).mp hy
          simpa using h')
      rwa [schemes_curves_eq_of_ideal_scheme_lem_132] at h
    have hst := schemes_curves_eq_of_ideal_supp_lem (𝟙 T.scheme)
      (SchemesCurvesNs70.idealDef_124 T j hj) (T.boundary.get ⟨j, hj⟩)
      (SchemesCurvesNs70.idealDef_124 T j hj).support.compl
      (fun y hy => by
        have h' : y ∉ (SchemesCurvesNs70.idealDef_124 T j hj).support :=
          (schemes_curves_iff_lem_140 _ y).mp hy
        simpa using h')
    rw [schemes_curves_eq_of_ideal_scheme_lem_438, hst, Scheme.IdealSheafData.comap_id, h_step_hyp_29724,
      Scheme.IdealSheafData.mul_top]

theorem disjoint_supp_prop_lem (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) :
    Disjoint
      ((idealIdealSchemeDef_4 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)
          ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))).support : Set ↥T.scheme)
      (((SchemesCurvesNs70.idealDef_124 T j hj).support : Set ↥T.scheme)) := by
  have := hV.schemes_curves_eq_lem_40
  rw [Scheme.IdealSheafData.comap_id, Set.disjoint_right]
  intro x hx
  obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
    schemes_curves_exists_of_supp_lem T hV j hj x hx
  have h_norm_hyp_46 := hsome j hj b hab
  have polynomial_rings_eq_lem_774 : QuasiCompact
      (schemeIdealSchemeDef_6 (SchemesCurvesNs70.idealDef_124 T j hj) (T.boundary.get ⟨j, hj⟩)) :=
    schemes_curves_prop_of_ideal_scheme_lem_10 _ _
  have norm_le_lem_540 := schemes_curves_prop_of_ideal_scheme_lem_60
    (SchemesCurvesNs70.idealDef_124 T j hj) (T.boundary.get ⟨j, hj⟩) U
  rw [hZU, h_norm_hyp_46] at norm_le_lem_540
  have := norm_le_lem_540
  have hres : idealSchemeIdealDef_4 (idealIdealSchemeDef_4 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)
      (T.boundary.get ⟨j, hj⟩)) U = ⊤ := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_1034, hZU, h_norm_hyp_46]
    exact c.schemes_curves_eq_of_scheme_lem_1032 b
  exact supp_prop_of_ideal_scheme_lem_2 _ U hres x hxU

theorem schemes_curves_eq_lem_168 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs) (j : ℕ)
    (hj : j < T.boundary.length) :
    ((SchemesCurvesNs70.idealDef_294 T j hj).eraseIdx j).take (T.boundary.length - 1) =
      T.boundary.eraseIdx j := by
  have hlist : (T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
        (idealIdealSchemeDef_4 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)) =
      T.boundary.map (fun D =>
        idealIdealSchemeDef_4 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj) (D.comap (𝟙 T.scheme))) := by
    simp only [List.map_map, Function.comp_def]
  have key := schemes_curves_eq_of_abs_lem_12
    (fun D : T.scheme.IdealSheafData =>
      idealIdealSchemeDef_4 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj) (D.comap (𝟙 T.scheme)))
    T.boundary j
    (fun i h hij => schemes_curves_eq_lem_3024 T hV j hj i h hij)
  have hlen : j < (T.boundary.map (fun D =>
      idealIdealSchemeDef_4 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)
        (D.comap (𝟙 T.scheme)))).length := by
    simpa using hj
  show ((((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
        (idealIdealSchemeDef_4 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj))) ++
      [idealIdealSchemeDef_24 (𝟙 T.scheme) (SchemesCurvesNs70.idealDef_124 T j hj)]).eraseIdx j).take
      (T.boundary.length - 1) = T.boundary.eraseIdx j
  rw [hlist, List.eraseIdx_append_of_lt_length hlen, key]
  exact List.take_left' (List.length_eraseIdx_of_lt hj)

theorem schemes_curves_eq_lem_2046 (T : SchemesCurvesNs932.{u}) (hV : T.CoreArithmeticModelNs)
    (j : ℕ) (hj : j < T.boundary.length) :
    SchemesCurvesNs108 ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.schemesCurvesDef_52)
      ((((SchemesCurvesNs70.idealDef_294 T j hj).eraseIdx j).take (T.boundary.length - 1)).map
        fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) := by
  rw [schemes_curves_eq_lem_168 T hV j hj]
  exact schemes_curves_eq_of_ideal_scheme_lem_600 T.schemesCurvesDef_52 T.boundary hV.val_fld_1686 j hj
    (T.boundary.get ⟨j, hj⟩) rfl

end SchemesCurvesNs968

end SchemesCurvesNs936

end
