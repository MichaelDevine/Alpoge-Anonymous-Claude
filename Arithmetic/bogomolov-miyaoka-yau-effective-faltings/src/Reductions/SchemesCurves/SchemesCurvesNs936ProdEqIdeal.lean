import Mathlib
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqAbs
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme92
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs462
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs122

variable {X : Scheme.{u}}

private theorem prod_eq_of_ideal_scheme_lem_2 {Z : Scheme.{u}} {n : ℕ} (f : Fin n → Z.IdealSheafData) :
    (List.ofFn f).foldr (· * ·) ⊤ = ∏ i, f i := by
  rw [← Scheme.IdealSheafData.one_eq_top]
  exact List.prod_ofFn

private theorem schemes_curves_mem_of_ideal_scheme_lem_8 {Y Z : Scheme.{u}} (φ : Y ⟶ Z)
    (s : Set Z.IdealSheafData) (t : Set Y.IdealSheafData)
    (hst : ∀ A ∈ s, A.comap φ ∈ t) {w : Z.IdealSheafData}
    (hw : w ∈ Submonoid.closure s) : w.comap φ ∈ Submonoid.closure t := by
  induction hw using Submonoid.closure_induction with
  | mem A hA => exact Submonoid.subset_closure (hst A hA)
  | one =>
      have matrix_linear_le_lem_796 : (1 : Z.IdealSheafData).comap φ = 1 := by
        simp [Scheme.IdealSheafData.one_eq_top]
      rw [matrix_linear_le_lem_796]
      exact one_mem _
  | mul a b _ _ iha ihb =>
      rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_502]
      exact mul_mem iha ihb

private theorem ideal_abs_mem_lem_4 (E : List X.IdealSheafData) (U : X.Opens) :
    (fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E} =
      Set.range (fun i : Fin E.length => (E.get i).comap U.ι) := by
  ext w
  constructor
  · rintro ⟨D, hD, rfl⟩
    obtain ⟨i, hi, h_lt_hyp_2190⟩ := List.mem_iff_getElem.mp hD
    exact ⟨⟨i, hi⟩, by simp [h_lt_hyp_2190]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨E.get i, by simp, rfl⟩

private theorem schemes_curves_eq_of_ideal_lem_332 (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) :
    SchemesCurvesNs462 E M x ↔ ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
      M.comap U.ι =
        (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤ :=
  Iff.rfl

theorem ideal_abs_mem_lem_2 (E : List X.IdealSheafData) (M : X.IdealSheafData)
    (x : ↥X) :
    SchemesCurvesNs462 E M x ↔ ∃ U : X.Opens, x ∈ U ∧
      M.comap U.ι ∈
        Submonoid.closure ((fun D : X.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  rw [schemes_curves_eq_of_ideal_lem_332]
  constructor
  · rintro ⟨U, hxU, a, ha⟩
    refine ⟨U, hxU, ?_⟩
    rw [ideal_abs_mem_lem_4, ha, prod_eq_of_ideal_scheme_lem_2, Submonoid.mem_closure_range_iff_of_fintype]
    exact ⟨a, rfl⟩
  · rintro ⟨U, hxU, hmem⟩
    rw [ideal_abs_mem_lem_4, Submonoid.mem_closure_range_iff_of_fintype] at hmem
    obtain ⟨a, ha⟩ := hmem
    refine ⟨U, hxU, a, ?_⟩
    rw [prod_eq_of_ideal_scheme_lem_2, ha]

theorem SchemesCurvesNs462.mono {E E' : List X.IdealSheafData}
    (h : ∀ D ∈ E, D ≠ ⊤ → D ∈ E') {M : X.IdealSheafData} {x : ↥X}
    (hM : SchemesCurvesNs462 E M x) :
    SchemesCurvesNs462 E' M x := by
  obtain ⟨U, hxU, hmem⟩ := (ideal_abs_mem_lem_2 E M x).mp hM
  refine (ideal_abs_mem_lem_2 E' M x).mpr ⟨U, hxU, ?_⟩
  refine Submonoid.closure_le.mpr ?_ hmem
  rintro w hw
  obtain ⟨D, hD, h_le_hyp_2874⟩ := hw
  have h_step_hyp_50070 : D.comap U.ι = w := h_le_hyp_2874
  subst h_step_hyp_50070
  by_cases h_step_hyp_874 : D = ⊤
  · have matrix_linear_le_lem_796 : D.comap U.ι = 1 := by
      simp [h_step_hyp_874, Scheme.IdealSheafData.one_eq_top]
    rw [matrix_linear_le_lem_796]
    exact SetLike.mem_coe.mpr (one_mem _)
  · exact Submonoid.subset_closure ⟨D, h D hD h_step_hyp_874, rfl⟩

theorem SchemesCurvesNs462.schemes_curves_prop_of_ideal_abs_lem_2 {E E' : List X.IdealSheafData}
    (h : {D : X.IdealSheafData | D ∈ E ∧ D ≠ ⊤} = {D : X.IdealSheafData | D ∈ E' ∧ D ≠ ⊤})
    {M : X.IdealSheafData} {x : ↥X} (hM : SchemesCurvesNs462 E M x) :
    SchemesCurvesNs462 E' M x :=
  hM.mono fun D hD coeff_ne_zero_of_val_lem => (((Set.ext_iff.mp h) D).mp ⟨hD, coeff_ne_zero_of_val_lem⟩).1

theorem SchemesCurvesNs462.schemes_curves_prop_of_ideal_lem_382 {E E' : List X.IdealSheafData}
    (h : SchemesCurvesNs932.SchemesCurvesNs256 E E') {M : X.IdealSheafData} {x : ↥X}
    (hM : SchemesCurvesNs462 E M x) :
    SchemesCurvesNs462 E' M x :=
  hM.schemes_curves_prop_of_ideal_abs_lem_2 h.ideal_abs_ne_lem

theorem schemes_curves_iff_of_ideal_lem_30 {E E' : List X.IdealSheafData}
    (h : SchemesCurvesNs932.SchemesCurvesNs256 E E') (M : X.IdealSheafData) (x : ↥X) :
    SchemesCurvesNs462 E M x ↔ SchemesCurvesNs462 E' M x :=
  ⟨fun hM => hM.schemes_curves_prop_of_ideal_lem_382 h, fun hM => hM.schemes_curves_prop_of_ideal_lem_382 h.symm⟩

theorem schemes_curves_prop_of_ideal_lem_2 (hG : SchemesCurvesNs584.{u})
    (T : SchemesCurvesNs932.{u}) (hT : SchemesCurvesNs50 T)
    (E' : List T.scheme.IdealSheafData)
    (hE : SchemesCurvesNs932.SchemesCurvesNs256 T.boundary E') :
    SchemesCurvesNs50 (T.idealDef_138 E') :=
  { valid := hG.prop_fld_1714 T hT.valid E' hE
    prop_fld_2180 := fun x hx => (hT.prop_fld_2180 x hx).schemes_curves_prop_of_ideal_lem_382 hE }

theorem SchemesCurvesNs462.tensorLiouvilleDef_10 {Y : Scheme.{u}} (g : Y ⟶ X) (E : List X.IdealSheafData)
    (I : X.IdealSheafData) (y : ↥Y)
    (h : SchemesCurvesNs462 E I (g y)) :
    SchemesCurvesNs462 (E.map fun D => D.comap g) (I.comap g) y := by
  obtain ⟨U, hxU, hmem⟩ := (ideal_abs_mem_lem_2 E I (g y)).mp h
  refine (ideal_abs_mem_lem_2 (E.map fun D => D.comap g) (I.comap g) y).mpr
    ⟨g ⁻¹ᵁ U, hxU, ?_⟩
  have hcomp : ∀ (Z W : Scheme.{u}) (a : Z ⟶ W) (b : W ⟶ X) (A : X.IdealSheafData),
      (A.comap b).comap a = A.comap (a ≫ b) := by
    intro Z W a b A
    simp [Scheme.IdealSheafData.comap_comp]
  have key : ∀ A : X.IdealSheafData,
      (A.comap g).comap (g ⁻¹ᵁ U).ι = (A.comap U.ι).comap (morphismRestrict g U) := by
    intro A
    simp only [hcomp]
    simp [morphismRestrict_ι]
  rw [key]
  refine schemes_curves_mem_of_ideal_scheme_lem_8 (morphismRestrict g U) _ _ ?_ hmem
  rintro A ⟨D, hD, rfl⟩
  exact ⟨D.comap g, List.mem_map.mpr ⟨D, hD, rfl⟩, key D⟩

end SchemesCurvesNs122

end SchemesCurvesNs936

end
