import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart32
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

private theorem schemes_curves_le_lem_70 (a : ℕ∞) (r : ℕ) :
    a ≤ (r : ℕ∞) ∨ ((r + 1 : ℕ) : ℕ∞) ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · exact Or.inr le_top
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 ha
    rcases Nat.lt_or_ge r m with hm | hm
    · exact Or.inr (by exact_mod_cast hm)
    · exact Or.inl (by exact_mod_cast hm)

private theorem schemes_curves_eq_of_scheme_lem_596 {X Y : Scheme.{u}} (h : Y ⟶ X) (U : X.Opens) (V : Y.Opens)
    (e : V ≤ h ⁻¹ᵁ U) (y : Y) (hy : y ∈ V) :
    (Y.presheaf.germ V y hy).hom.comp (h.appLE U V e).hom
      = (h.stalkMap y).hom.comp (X.presheaf.germ U (h.base y) (e hy)).hom := by
  have key : h.appLE U V e ≫ Y.presheaf.germ V y hy
      = X.presheaf.germ U (h.base y) (e hy) ≫ h.stalkMap y := by
    simp only [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
    exact (Scheme.Hom.germ_stalkMap ..).symm
  simpa only [CommRingCat.hom_comp] using congrArg CommRingCat.Hom.hom key

theorem schemes_curves_eq_of_ideal_scheme_lem_734 {X Y : Scheme.{u}} (h : Y ⟶ X) (I : X.IdealSheafData) (y : Y) :
    IsIdealPrimeAbsExistsPred4 (I.comap h) y =
      Ideal.map (h.stalkMap y).hom (IsIdealPrimeAbsExistsPred4 I (h.base y)) := by
  obtain ⟨U, hU, hxU, -⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
      (show h.base y ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨V, hV, hyV, e⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (show y ∈ h ⁻¹ᵁ U from hxU)
  have hcomp : (Y.presheaf.germ V y hyV).hom.comp (h.appLE U V e).hom
      = (h.stalkMap y).hom.comp (X.presheaf.germ U (h.base y) hxU).hom :=
    schemes_curves_eq_of_scheme_lem_596 h U V e y hyV
  rw [ideal_eq_lem_140 (I.comap h) y ⟨V, hV⟩ hyV,
    ideal_eq_lem_140 I (h.base y) ⟨U, hU⟩ hxU,
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 I h ⟨U, hU⟩ ⟨V, hV⟩ e,
    Ideal.map_map, Ideal.map_map]
  exact congrArg (fun φ => Ideal.map φ (I.ideal ⟨U, hU⟩)) hcomp

theorem schemes_curves_le_of_ideal_scheme_lem_180 {X Y : Scheme.{u}} (h : Y ⟶ X) (I : X.IdealSheafData) (y : Y) :
    idealIdealDef_62 I (h.base y) ≤ idealIdealDef_62 (I.comap h) y := by
  refine ENat.forall_natCast_le_iff_le.mp fun n hn => ?_
  rw [ideal_iff_lem_20] at hn ⊢
  rw [schemes_curves_eq_of_ideal_scheme_lem_734]
  have hmono : Ideal.map (h.stalkMap y).hom (IsIdealPrimeAbsExistsPred4 I (h.base y))
      ≤ Ideal.map (h.stalkMap y).hom
        (IsLocalRing.maximalIdeal (X.presheaf.stalk (h.base y)) ^ n) := Ideal.map_mono hn
  exact le_trans hmono
    (le_trans (Ideal.map_pow ..).le
      (Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le ..) n))

private theorem schemes_curves_le_of_ideal_scheme_lem_194 {X Y : Scheme.{u}} (h : Y ⟶ X) (J : X.IdealSheafData)
    (y : Y) (hy : (1 : ℕ∞) ≤ idealIdealDef_62 (J.comap h) y) : (1 : ℕ∞) ≤ idealIdealDef_62 J (h.base y) := by
  have h1 : ((1 : ℕ) : ℕ∞) ≤ idealIdealDef_62 (J.comap h) y := by exact_mod_cast hy
  suffices hs : ((1 : ℕ) : ℕ∞) ≤ idealIdealDef_62 J (h.base y) by exact_mod_cast hs
  rw [ideal_iff_lem_20] at h1 ⊢
  rw [schemes_curves_eq_of_ideal_scheme_lem_734, pow_one] at h1
  rw [pow_one]
  simpa only [IsLocalRing.maximalIdeal_comap] using
    Ideal.le_comap_map.trans (Ideal.comap_mono h1)

theorem schemes_curves_eq_of_ideal_scheme_lem_772 (k : Type u) [Field k] [CharZero k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (I : X.IdealSheafData) (y : Y) :
    idealIdealDef_62 (I.comap h) y = idealIdealDef_62 I (h.base y) := by
  have : LocallyOfFiniteType p := inferInstance
  have : LocallyOfFiniteType (h ≫ p) := inferInstance
  refine le_antisymm ?_ (schemes_curves_le_of_ideal_scheme_lem_180 h I y)
  rcases eq_or_ne (idealIdealDef_62 I (h.base y)) ⊤ with hI | hI
  · rw [hI]; exact le_top
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 hI
  rw [← hr]
  rcases schemes_curves_le_lem_70 (idealIdealDef_62 (I.comap h) y) r with hle | hlt
  · exact hle
  exfalso
  have h1 : ((1 : ℕ) : ℕ∞) ≤ idealIdealDef_62 (idealAbsDef_28 k (h ≫ p) r (I.comap h)) y :=
    schemes_curves_le_of_ideal_scheme_lem_174 k (h ≫ p) (I.comap h) y 1 r (by
      rw [Nat.add_comm]; exact hlt)
  rw [schemes_curves_eq_of_ideal_scheme_lem_64 k p h r I] at h1
  have h2 : (1 : ℕ∞) ≤ idealIdealDef_62 ((idealAbsDef_28 k p r I).comap h) y := by exact_mod_cast h1
  have h3 := schemes_curves_le_of_ideal_scheme_lem_194 h (idealAbsDef_28 k p r I) y h2
  have h4 : idealIdealDef_62 (idealAbsDef_28 k p r I) (h.base y) = ((r - r : ℕ) : ℕ∞) :=
    schemes_curves_eq_of_ideal_scheme_lem_842 k p I (h.base y) hr.symm (le_refl r)
  rw [h4, Nat.sub_self] at h3
  simp at h3

theorem schemes_curves_eq_of_ideal_scheme_lem_246 (k : Type u) [Field k] [CharZero k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (I : X.IdealSheafData) (m : ℕ) :
    IsIdealAbsIdealIffPred2 (I.comap h) m = ⇑h.base ⁻¹' IsIdealAbsIdealIffPred2 I m := by
  ext y
  simp only [Set.mem_preimage, schemes_curves_iff_of_ideal_lem_38, schemes_curves_eq_of_ideal_scheme_lem_772 k p h I y]

end SchemesCurvesNs936
