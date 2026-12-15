import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart24
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIffPrime
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

namespace SchemesCurvesNs430

private noncomputable def schemeDef_112 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (t₁ t₂ : SchemesCurvesNs430 (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j i : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length) :
    (s.schemesCurvesDef_40 t₁).obj i ≅ (s.schemesCurvesDef_40 t₂).obj i :=
  eqToIso (schemes_curves_eq_of_scheme_lem_740 s t₁ hj hij) ≪≫ e j hjl ≪≫
    (eqToIso (schemes_curves_eq_of_scheme_lem_740 s t₂ hj hij)).symm

private theorem schemes_curves_eq_of_scheme_lem_742 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (t₁ t₂ : SchemesCurvesNs430 (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j i : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length) :
    (schemeDef_112 s t₁ t₂ e j i hij hj hjl).hom =
      eqToHom (schemes_curves_eq_of_scheme_lem_740 s t₁ hj hij) ≫ (e j hjl).hom ≫
        eqToHom (schemes_curves_eq_of_scheme_lem_740 s t₂ hj hij).symm := rfl

private theorem schemes_curves_eq_of_scheme_lem_46 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (t₁ t₂ : SchemesCurvesNs430 (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (j j' i : ℕ) (h : j = j')
    (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length)
    (hij' : i = s.length + j') (hj' : 0 < j') (h_le_hyp_9484 : j' ≤ t₁.length) :
    schemeDef_112 s t₁ t₂ e j i hij hj hjl = schemeDef_112 s t₁ t₂ e j' i hij' hj' h_le_hyp_9484 := by
  subst h
  rfl

private noncomputable def schemeDef_196 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (t₁ t₂ : SchemesCurvesNs430 (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i : ℕ) (hi : i ≤ s.length + t₁.length) :
    (s.schemesCurvesDef_40 t₁).obj i ≅ (s.schemesCurvesDef_40 t₂).obj i :=
  if h : i ≤ s.length then
    eqToIso ((schemes_curves_lt_lem_2 s t₁ h).trans (schemes_curves_lt_lem_2 s t₂ h).symm)
  else
    schemeDef_112 s t₁ t₂ e (i - s.length) i (by omega) (by omega) (by omega)

private theorem schemes_curves_eq_of_scheme_lem_1050 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (t₁ t₂ : SchemesCurvesNs430 (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i : ℕ) (h : i ≤ s.length) (hi : i ≤ s.length + t₁.length) :
    (schemeDef_196 s t₁ t₂ e i hi).hom =
      eqToHom ((schemes_curves_lt_lem_2 s t₁ h).trans (schemes_curves_lt_lem_2 s t₂ h).symm) := by
  unfold schemeDef_196
  simp only [dif_pos h, eqToIso.hom]

private theorem schemes_curves_eq_of_scheme_lem_110 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (t₁ t₂ : SchemesCurvesNs430 (s.obj s.length))
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (i j : ℕ) (hij : i = s.length + j) (hj : 0 < j) (hjl : j ≤ t₁.length)
    (hi : i ≤ s.length + t₁.length) :
    schemeDef_196 s t₁ t₂ e i hi = schemeDef_112 s t₁ t₂ e j i hij hj hjl := by
  have coeff_ne_zero_of_val_lem : ¬ i ≤ s.length := by omega
  unfold schemeDef_196
  rw [dif_neg coeff_ne_zero_of_val_lem]
  exact schemes_curves_eq_of_scheme_lem_46 s t₁ t₂ e (i - s.length) j i (by omega) (by omega) (by omega)
    (by omega) hij hj hjl

theorem schemes_curves_prop_of_scheme_lem_638 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (t₁ t₂ : SchemesCurvesNs430 (s.obj s.length)) (hlen : t₁.length = t₂.length)
    (e : ∀ i : ℕ, i ≤ t₁.length → (t₁.obj i ≅ t₂.obj i))
    (witt_subspace_eq_zero_lem_174 : (e 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom)
    (mvpoly_poly_coeff_eq_lem_106 : ∀ (i : ℕ) (hi : i < t₁.length),
      (e (i + 1) hi).hom ≫ t₂.map i = t₁.map i ≫ (e i hi.le).hom)
    (h_exists_hyp_110 : ∀ (i : ℕ) (hi : i < t₁.length),
      (t₂.center i).comap (e i hi.le).hom = t₁.center i) :
    (s.schemesCurvesDef_40 t₁).schemesCurvesDef_28.SchemesCurvesNs26 (s.schemesCurvesDef_40 t₂).schemesCurvesDef_28 := by
  have h_eq_hyp_9648 : (s.schemesCurvesDef_40 t₁).length = (s.schemesCurvesDef_40 t₂).length := by
    rw [schemes_curves_le_lem_390, schemes_curves_le_lem_390, hlen]
  refine schemes_curves_prop_of_scheme_lem_842 (s.schemesCurvesDef_40 t₁) (s.schemesCurvesDef_40 t₂) h_eq_hyp_9648
    (fun i hi => schemeDef_196 s t₁ t₂ e i (hi.trans_eq (schemes_curves_le_lem_390 s t₁))) ?_ ?_ ?_
  · simp only [schemes_curves_eq_of_scheme_lem_1050 s t₁ t₂ e 0 (Nat.zero_le s.length), schemes_curves_eq_lem_1212,
      eqToHom_trans_assoc]
  · intro i hi
    have hi' : i < s.length + t₁.length := hi.trans_eq (schemes_curves_le_lem_390 s t₁)
    rcases lt_trichotomy i s.length with hlt | heq | hgt
    · have h1 : i + 1 ≤ s.length := by omega
      simp only [schemes_curves_eq_of_scheme_lem_1050 s t₁ t₂        e (i + 1) h1, schemes_curves_eq_of_scheme_lem_1050 s t₁ t₂ e i hlt.le,
        schemes_curves_eq_lem_240 s t₂ hlt, schemes_curves_eq_lem_240       s t₁ hlt,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    · subst heq
      have h_lt_hyp_2176 : 0 < t₁.length := by omega
      have h_le_hyp_2632 : 1 ≤ t₁.length := by omega
      have hm0 : (e 1 h_le_hyp_2632).hom ≫ t₂.map 0 = t₁.map 0 ≫ (e 0 (Nat.zero_le _)).hom :=
        mvpoly_poly_coeff_eq_lem_106 0 h_lt_hyp_2176
      simp only [schemes_curves_eq_of_scheme_lem_110 s t₁ t₂ e (s.length + 1) 1 rfl Nat.one_pos h_le_hyp_2632, schemes_curves_eq_of_scheme_lem_742,
        schemes_curves_eq_of_scheme_lem_1050 s t₁ t₂ e s.length le_rfl, schemes_curves_eq_lem_378,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% hm0, reassoc_of% witt_subspace_eq_zero_lem_174]
    · have hj1 : 0 < i - s.length := by omega
      have hj2 : i - s.length ≤ t₁.length := by omega
      have h_step_hyp_19028 : i - s.length < t₁.length := by omega
      simp only [schemes_curves_eq_of_scheme_lem_110 s t₁ t₂ e (i    + 1) (i - s.length + 1) (by omega) (by omega) (by omega),
        schemes_curves_eq_of_scheme_lem_110 s t₁ t₂ e i (i - s.length) (by omega) hj1 hj2, schemes_curves_eq_of_scheme_lem_742,
        schemes_curves_eq_lem_3992 s t₂ hgt, schemes_curves_eq_lem_3992        s t₁ hgt,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [reassoc_of% (mvpoly_poly_coeff_eq_lem_106 (i - s.length) h_step_hyp_19028)]
  · intro i hi
    have hi' : i < s.length + t₁.length := hi.trans_eq (schemes_curves_le_lem_390 s t₁)
    rcases lt_trichotomy i s.length with hlt | heq | hgt
    · simp only [schemes_curves_eq_of_scheme_lem_1050 s t₁ t₂ e i hlt.le, schemes_curves_eq_lem_2402 s t₂ hlt,
        schemes_curves_eq_lem_2402 s t₁ hlt, ← Scheme.IdealSheafData.comap_comp, eqToHom_trans]
    · subst heq
      have h_lt_hyp_2176 : 0 < t₁.length := by omega
      have hz2 : t₁.isoZero.inv ≫ (e 0 (Nat.zero_le _)).hom = t₂.isoZero.inv := by
        rw [Iso.inv_comp_eq, ← witt_subspace_eq_zero_lem_174, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      simp only [schemes_curves_eq_of_scheme_lem_1050 s t₁ t₂ e s.length le_rfl, schemes_curves_eq_lem_2336,
        ← Scheme.IdealSheafData.comap_comp, eqToHom_trans_assoc]
      rw [← h_exists_hyp_110 0 h_lt_hyp_2176]
      simp only [← Scheme.IdealSheafData.comap_comp, Category.assoc, hz2]
    · have hj1 : 0 < i - s.length := by omega
      have hj2 : i - s.length ≤ t₁.length := by omega
      have h_step_hyp_19028 : i - s.length < t₁.length := by omega
      simp only [schemes_curves_eq_of_scheme_lem_110 s t₁ t₂ e i (i  - s.length) (by omega) hj1 hj2, schemes_curves_eq_of_scheme_lem_742,
        schemes_curves_eq_lem_2042 s t₂ hgt, schemes_curves_eq_lem_2042        s t₁ hgt,
        ← Scheme.IdealSheafData.comap_comp,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rw [← h_exists_hyp_110 (i - s.length) h_step_hyp_19028]
      simp only [← Scheme.IdealSheafData.comap_comp]

theorem schemes_curves_prop_of_scheme_lem_142 {X : Scheme.{u}} (s : SchemesCurvesNs430 X)
    (t₁ t₂ : SchemesCurvesNs430 (s.obj s.length)) (h : t₁.schemesCurvesDef_28.SchemesCurvesNs26 t₂.schemesCurvesDef_28) :
    (s.schemesCurvesDef_40 t₁).schemesCurvesDef_28.SchemesCurvesNs26 (s.schemesCurvesDef_40 t₂).schemesCurvesDef_28 := by
  obtain ⟨hlen, e, witt_subspace_eq_zero_lem_174, mvpoly_poly_coeff_eq_lem_106, h_exists_hyp_110⟩ := h
  have val_fld_1682 : t₁.schemesCurvesDef_28.length = t₁.length := schemes_curves_eq_lem_1652 t₁
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : t₂.schemesCurvesDef_28.length = t₂.length := schemes_curves_eq_lem_1652 t₂
  refine schemes_curves_prop_of_scheme_lem_638 s t₁ t₂ (by omega) (fun i hi => e i (by omega)) ?_ ?_ ?_
  · rw [← schemes_curves_eq_lem_2642 t₂, ← schemes_curves_eq_lem_2642 t₁]
    exact witt_subspace_eq_zero_lem_174
  · intro i hi
    rw [← schemes_curves_eq_lem_3706 t₂ i, ← schemes_curves_eq_lem_3706 t₁ i]
    exact mvpoly_poly_coeff_eq_lem_106 i (by omega)
  · intro i hi
    rw [← schemes_curves_eq_lem_1950 t₂ i, ← schemes_curves_eq_lem_1950 t₁ i]
    exact h_exists_hyp_110 i (by omega)

end SchemesCurvesNs430

namespace SchemesCurvesDataNs

theorem schemes_curves_prop_of_scheme_lem_142 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : SchemesCurvesDataNs p I m E)
    (T₁ T₂ : SchemesCurvesDataNs (S.proj S.length ≫ p) (S.ideal S.length) m (S.boundary S.length))
    (hinv : IdealSchemeStruct56.{u})
    (h : T₁.schemesCurvesDef_138.toSchemesCurvesNs174.SchemesCurvesNs26 T₂.schemesCurvesDef_138.toSchemesCurvesNs174) :
    ((S.schemesCurvesDef_40 T₁ hinv).schemesCurvesDef_138.toSchemesCurvesNs174).SchemesCurvesNs26
      ((S.schemesCurvesDef_40 T₂ hinv).schemesCurvesDef_138.toSchemesCurvesNs174) := by
  rw [schemes_curves_eq_lem_406, schemes_curves_eq_lem_406] at h
  have key := SchemesCurvesNs430.schemes_curves_prop_of_scheme_lem_142 S.toSchemesCurvesNs430 T₁.toSchemesCurvesNs430
    T₂.toSchemesCurvesNs430 h
  rw [schemes_curves_eq_lem_406, schemes_curves_eq_lem_406, schemes_curves_eq_lem_806,
    schemes_curves_eq_lem_806]
  exact key

end SchemesCurvesDataNs

end SchemesCurvesNs936
