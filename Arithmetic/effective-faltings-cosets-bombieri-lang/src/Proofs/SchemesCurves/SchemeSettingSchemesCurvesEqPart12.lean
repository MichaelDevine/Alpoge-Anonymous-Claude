module
public import Proofs.ArtinGalois.SchemeSettingAttributeArtinGaloisEq
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesNe
public import Proofs.SchemesCurves.SchemeSettingMvpolyPolyStruct422

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry SchemesCurvesNs610

attribute [-instance] SchemesCurvesNs610.witt_eq_lem_2

private lemma schemes_curves_eq_lem_3256 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (hn : n = 1) (c : R) (u : M) :
    c • exteriorPower.ιMulti R n (fun _ : Fin n => u) =
      exteriorPower.ιMulti R n (fun _ : Fin n => c • u) := by
  subst hn
  apply (exteriorPower.oneEquiv R M).injective
  simp [exteriorPower.oneEquiv_ιMulti]

private lemma schemes_curves_ne_zero_lem_16 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (hn : n = 1) {u : M} (hu : u ≠ 0) :
    exteriorPower.ιMulti R n (fun _ : Fin n => u) ≠ 0 := by
  subst hn
  intro h
  apply hu
  simpa [exteriorPower.oneEquiv_ιMulti] using congrArg (exteriorPower.oneEquiv R M) h

theorem schemes_curves_ne_zero_lem_124 : ArtinGaloisStruct456 := by
  intro F _ _ P s x hs hx
  have matrix_linear_exists_lem_1318 : (mvpolyPolyDef_254 : schemesCurvesDef_468.K) ≠ 0 := schemes_curves_eq_lem_1572
  have hD : KaehlerDifferential.D ℚ schemesCurvesDef_468.K mvpolyPolyDef_254 ≠ 0 :=
    schemes_curves_eq_lem_3130
  have core_arithmetic_eq_lem_1284 : (mvpolyPolyDef_254 : schemesCurvesDef_468.K) - 1 ≠ 0 := by
    intro h
    apply hD
    rw [sub_eq_zero.mp h]
    exact Derivation.map_one_eq_zero _
  have zmodDef_48 : ∀ i, (![1, x] : Fin 2 → F) i =
      P.iso ((schemesCurvesDef_468.X.residue P.pt).hom
        ((![1, s] : Fin 2 → schemesCurvesDef_468.X.presheaf.stalk P.pt) i)) := by
    intro i
    fin_cases i
    · simp
    · simp [hx]
  have hunit : ∃ i, IsUnit ((![1, s] : Fin 2 → schemesCurvesDef_468.X.presheaf.stalk P.pt) i) :=
    ⟨0, by simp⟩
  constructor
  · have hc : ∀ i : Fin 2, schemesCurvesDef_714 i =
        algebraMap (schemesCurvesDef_468.X.presheaf.stalk P.pt) schemesCurvesDef_468.K
          ((![1, s] : Fin 2 → schemesCurvesDef_468.X.presheaf.stalk P.pt) i) •
            (1 : schemesCurvesDef_468.K) := by
      intro i
      fin_cases i
      · simp only [schemesCurvesDef_714, Fin.zero_eta, Matrix.cons_val_zero, map_one, one_smul]
        rfl
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
          mul_one]
        rw [hs]
        rfl
    exact ⟨1, ![1, s], one_ne_zero, hc, hunit, zmodDef_48⟩
  · have hw : schemesCurvesDef_450 0 ≠ 0 := by
      simp only [schemesCurvesDef_450, Matrix.cons_val_zero]
      exact schemes_curves_ne_zero_lem_16 rfl (smul_ne_zero (inv_ne_zero (mul_ne_zero matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284)) hD)
    refine ⟨schemesCurvesDef_450 0, ![1, s], hw, ?_, hunit, zmodDef_48⟩
    intro i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hs]
      simp only [schemesCurvesDef_450, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [schemes_curves_eq_lem_3256 (n := schemesCurvesDef_468.dim) rfl, smul_smul]
      congr 3
      field_simp

end Arithmetic2.V.SchemeSetting
