import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves874
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

namespace SchemesCurvesNs174

variable {X Y : Scheme.{u}}

private theorem schemes_curves_le_lem_370 (s : SchemesCurvesNs174 X) (t : SchemesCurvesNs174 Y)
    (hlen : s.length = t.length)
    (matrixLinearDef_1304 : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) (a : ℕ) :
    s.IsSchemesCurvesNePred a ≤ t.IsSchemesCurvesNePred a := by
  refine s.schemes_curves_le_lem_310 (t.schemes_curves_ne_lem_46 a) ?_
  rcases Nat.lt_or_ge (t.IsSchemesCurvesNePred a) s.length with h | h
  · refine Or.inl ?_
    have hlt : t.IsSchemesCurvesNePred a < t.length := by rw [← hlen]; exact h
    rcases t.schemes_curves_ne_lem_26 a with hd | hd
    · intro hc
      exact hd ((matrixLinearDef_1304 _ h).1 hc)
    · exact absurd hd (not_le.mpr hlt)
  · exact Or.inr h

theorem schemes_curves_eq_lem_2396 (s : SchemesCurvesNs174 X) (t : SchemesCurvesNs174 Y)
    (hlen : s.length = t.length)
    (matrixLinearDef_1304 : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) (a : ℕ) :
    s.IsSchemesCurvesNePred a = t.IsSchemesCurvesNePred a := by
  refine le_antisymm (schemes_curves_le_lem_370 s t hlen matrixLinearDef_1304 a) ?_
  refine schemes_curves_le_lem_370 t s hlen.symm ?_ a
  intro i hi
  have hi' : i < s.length := by rw [hlen]; exact hi
  exact (matrixLinearDef_1304 i hi').symm

theorem schemes_curves_eq_lem_2914 (s : SchemesCurvesNs174 X) (t : SchemesCurvesNs174 Y)
    (hlen : s.length = t.length)
    (matrixLinearDef_1304 : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) :
    s.schemesCurvesDef_652 = t.schemesCurvesDef_652 := by
  funext j
  induction j with
  | zero =>
      rw [schemes_curves_eq_lem_1084, schemes_curves_eq_lem_1084]
      exact schemes_curves_eq_lem_2396 s t hlen matrixLinearDef_1304 0
  | succ j ih =>
      rw [schemes_curves_eq_lem_1786, schemes_curves_eq_lem_1786, ih]
      exact schemes_curves_eq_lem_2396 s t hlen matrixLinearDef_1304 _

private theorem schemes_curves_le_lem_200 (s : SchemesCurvesNs174 X) (t : SchemesCurvesNs174 Y)
    (hlen : s.length = t.length) (h_step_hyp_38038 : s.schemesCurvesDef_652 = t.schemesCurvesDef_652) :
    s.IsSchemesCurvesLePred46 ≤ t.IsSchemesCurvesLePred46 := by
  by_contra hc
  push Not at hc
  have h1 : s.schemesCurvesDef_652 t.IsSchemesCurvesLePred46 < s.length := s.schemes_curves_lt_lem_88 hc
  have h2 : t.length ≤ t.schemesCurvesDef_652 t.IsSchemesCurvesLePred46 := t.schemes_curves_le_lem_198
  rw [← h_step_hyp_38038, ← hlen] at h2
  exact absurd h2 (not_le.mpr h1)

theorem schemes_curves_eq_lem_3258 (s : SchemesCurvesNs174 X) (t : SchemesCurvesNs174 Y)
    (hlen : s.length = t.length)
    (matrixLinearDef_1304 : ∀ i, i < s.length → (s.center i = ⊤ ↔ t.center i = ⊤)) :
    s.IsSchemesCurvesLePred46 = t.IsSchemesCurvesLePred46 := by
  have h_step_hyp_38038 : s.schemesCurvesDef_652 = t.schemesCurvesDef_652 := schemes_curves_eq_lem_2914 s t hlen matrixLinearDef_1304
  exact le_antisymm (schemes_curves_le_lem_200 s t hlen h_step_hyp_38038)
    (schemes_curves_le_lem_200 t s hlen.symm h_step_hyp_38038.symm)

end SchemesCurvesNs174

private theorem schemes_curves_eq_of_scheme_lem_486 {P Q : Scheme.{u}} (m : P ⟶ Q) [IsIso m] {V : Q.Opens}
    {U : P.Opens} (h : m ⁻¹ᵁ V = U) : (inv m) ⁻¹ᵁ U = V := by
  rw [← h, ← Scheme.Hom.comp_preimage, IsIso.inv_hom_id, Scheme.Hom.id_preimage]

private theorem schemes_curves_eq_of_ideal_scheme_lem_116 {A B C : Scheme.{u}} (e : C ⟶ B) [IsIso e] (π : B ⟶ A)
    (D : A.IdealSheafData) :
    ∃ m : (D.comap (e ≫ π)).subscheme ⟶ (D.comap π).subscheme,
      IsIso m ∧ m ≫ (D.comap π).subschemeι = (D.comap (e ≫ π)).subschemeι ≫ e := by
  rw [Scheme.IdealSheafData.comap_comp]
  exact Scheme.IdealSheafData.schemes_curves_eq_of_ideal_scheme_lem_348 e (D.comap π)

private theorem scheme_eq_of_ideal_lem_10 {A B C : Scheme.{u}} (e : C ⟶ B) [IsIso e] (π : B ⟶ A)
    (Z D : A.IdealSheafData) :
    ∃ φ : (idealSchemeDef_84 (e ≫ π) Z D).toScheme ⟶
        (idealSchemeDef_84 π Z D).toScheme,
      IsIso φ ∧ φ ≫ schemeIdealSchemeDef_16 π Z D
        = schemeIdealSchemeDef_16 (e ≫ π) Z D ≫ e := by
  obtain ⟨μ, h_step_hyp_25664, h_step_hyp_13322⟩ := schemes_curves_eq_of_ideal_scheme_lem_116 e π D
  have := h_step_hyp_25664
  have hbase : ∀ T : Set B, ⇑μ.base ⁻¹' (⇑(D.comap π).subschemeι.base ⁻¹' T)
      = ⇑(D.comap (e ≫ π)).subschemeι.base ⁻¹' (⇑e.base ⁻¹' T) := by
    intro T
    have h := congrArg (fun m : (D.comap (e ≫ π)).subscheme ⟶ B => ⇑m.base ⁻¹' T) h_step_hyp_13322
    simpa [Set.preimage_comp] using h
  have hsupp : (((Z.comap (e ≫ π)).support.compl : C.Opens) : Set C)
      = ⇑e.base ⁻¹' (((Z.comap π).support.compl : B.Opens) : Set B) := by
    have h1 : (((Z.comap π).support : TopologicalSpace.Closeds B) : Set B)
        = ⇑π.base ⁻¹' (Z.support : Set A) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    have h2 : (((Z.comap (e ≫ π)).support : TopologicalSpace.Closeds C) : Set C)
        = ⇑(e ≫ π).base ⁻¹' (Z.support : Set A) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    show (((Z.comap (e ≫ π)).support : TopologicalSpace.Closeds C) : Set C)ᶜ
        = ⇑e.base ⁻¹' ((((Z.comap π).support : TopologicalSpace.Closeds B) : Set B)ᶜ)
    rw [h1, h2, Set.preimage_compl]
    simp [Set.preimage_comp]
  have h_closed_hyp_32 : ⇑μ.base ⁻¹' ((idealSchemeDef_84 π Z D :
        ((D.comap π).subscheme).Opens) : Set ((D.comap π).subscheme))
      = ((idealSchemeDef_84 (e ≫ π) Z D :
        ((D.comap (e ≫ π)).subscheme).Opens) : Set ((D.comap (e ≫ π)).subscheme)) := by
    rw [supp_eq_of_ideal_scheme_lem_42, supp_eq_of_ideal_scheme_lem_42, hbase, hsupp]
  have h_step_hyp_1868 : μ ⁻¹ᵁ (idealSchemeDef_84 π Z D)
      = idealSchemeDef_84 (e ≫ π) Z D := TopologicalSpace.Opens.ext h_closed_hyp_32
  have h_step_hyp_62024 : (inv μ) ⁻¹ᵁ (idealSchemeDef_84 (e ≫ π) Z D)
      = idealSchemeDef_84 π Z D := schemes_curves_eq_of_scheme_lem_486 μ h_step_hyp_1868
  refine ⟨μ.resLE (idealSchemeDef_84 π Z D) (idealSchemeDef_84 (e ≫ π) Z D)
      h_step_hyp_1868.ge, ?_, ?_⟩
  · refine ⟨(inv μ).resLE (idealSchemeDef_84 (e ≫ π) Z D)
      (idealSchemeDef_84 π Z D) h_step_hyp_62024.ge, ?_, ?_⟩
    · rw [← cancel_mono (Scheme.Opens.ι (idealSchemeDef_84 (e ≫ π) Z D)),
        Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
        Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [← cancel_mono (Scheme.Opens.ι (idealSchemeDef_84 π Z D)),
        Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
        Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  · rw [scheme_eq_of_ideal_lem_6, scheme_eq_of_ideal_lem_6, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, h_step_hyp_13322, ← Category.assoc]

theorem schemes_curves_eq_of_ideal_scheme_lem_174 {A B : Scheme.{u}} (π : B ⟶ A) (D : A.IdealSheafData)
    [QuasiCompact (schemeIdealSchemeDef_16 π ⊤ D)] :
    idealIdealSchemeDef_4 π ⊤ D = D.comap π := by
  have hs : (((⊤ : A.IdealSheafData).support : TopologicalSpace.Closeds A) : Set A) = ∅ := by
    simp
  have hsupp : ((((⊤ : A.IdealSheafData).comap π).support :
        TopologicalSpace.Closeds B) : Set B)
      = ⇑π.base ⁻¹' (((⊤ : A.IdealSheafData).support : TopologicalSpace.Closeds A) : Set A) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have hc : ((((⊤ : A.IdealSheafData).comap π).support.compl : B.Opens) : Set B) = Set.univ := by
    show (((((⊤ : A.IdealSheafData).comap π).support : TopologicalSpace.Closeds B) : Set B))ᶜ
        = Set.univ
    rw [hsupp, hs]
    simp
  have hU : ((idealSchemeDef_84 π ⊤ D : ((D.comap π).subscheme).Opens) :
      Set ((D.comap π).subscheme)) = Set.univ := by
    rw [supp_eq_of_ideal_scheme_lem_42, hc, Set.preimage_univ]
  have hrange : ∀ g : (D.comap π).subscheme ⟶ (D.comap π).subscheme,
      Set.range ⇑g.base
        ⊆ Set.range ⇑(Scheme.Opens.ι (idealSchemeDef_84 π ⊤ D)).base := by
    intro g
    rw [Scheme.Opens.range_ι, hU]
    exact Set.subset_univ _
  have : IsIso (Scheme.Opens.ι (idealSchemeDef_84 π ⊤ D)) := by
    refine ⟨IsOpenImmersion.lift (Scheme.Opens.ι (idealSchemeDef_84 π ⊤ D)) (𝟙 _)
      (hrange (𝟙 _)), ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rw [← cancel_mono (Scheme.Opens.ι (idealSchemeDef_84 π ⊤ D)), Category.assoc,
      IsOpenImmersion.lift_fac, Category.comp_id, Category.id_comp]
  rw [schemes_curves_eq_of_ideal_scheme_lem_648, scheme_eq_of_ideal_lem_6,
    Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]

theorem schemes_curves_eq_of_ideal_scheme_lem_708 {A B C : Scheme.{u}} [IsLocallyNoetherian B]
    [IsLocallyNoetherian C] (e : C ⟶ B) [IsIso e] (π : B ⟶ A) (Z D : A.IdealSheafData)
    (h_step_hyp_32240 : SchemesCurvesNs742 π Z) :
    idealIdealSchemeDef_4 (e ≫ π) Z D = (idealIdealSchemeDef_4 π Z D).comap e := by
  have : QuasiCompact (schemeIdealSchemeDef_16 (e ≫ π) Z D) := inferInstance
  have : QuasiCompact (schemeIdealSchemeDef_16 (e ≫ π) Z D ≫ e) := inferInstance
  obtain ⟨φ, h_step_hyp_54364, h_step_hyp_39902⟩ := scheme_eq_of_ideal_lem_10 e π Z D
  have := h_step_hyp_54364
  have det_exists_lem_30 : (schemeIdealSchemeDef_16 (e ≫ π) Z D ≫ e).ker
      = (schemeIdealSchemeDef_16 π Z D).ker :=
    schemes_curves_eq_of_scheme_lem_814 _ _ φ h_step_hyp_39902
  have h2 := schemes_curves_eq_of_scheme_lem_478 (schemeIdealSchemeDef_16 (e ≫ π) Z D) e
  rw [schemes_curves_eq_of_ideal_scheme_lem_648, schemes_curves_eq_of_ideal_scheme_lem_648, ← h2, det_exists_lem_30]

end SchemesCurvesNs936
