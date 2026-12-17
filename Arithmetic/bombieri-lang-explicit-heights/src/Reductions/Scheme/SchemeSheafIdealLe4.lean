import Mathlib
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafMvpolyEq5
import Reductions.Scheme.SchemeSheafIdealEq4

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

private theorem aux_sym_1846 (a : ℕ∞) (r : ℕ) :
    a ≤ (r : ℕ∞) ∨ ((r + 1 : ℕ) : ℕ∞) ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · exact Or.inr le_top
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 ha
    rcases Nat.lt_or_ge r m with hm | hm
    · exact Or.inr (by exact_mod_cast hm)
    · exact Or.inl (by exact_mod_cast hm)

private theorem eq_of_scheme_lem_276 {X Y : Scheme.{u}} (h : Y ⟶ X) (U : X.Opens) (V : Y.Opens)
    (e : V ≤ h ⁻¹ᵁ U) (y : Y) (hy : y ∈ V) :
    (Y.presheaf.germ V y hy).hom.comp (h.appLE U V e).hom
      = (h.stalkMap y).hom.comp (X.presheaf.germ U (h.base y) (e hy)).hom := by
  have key : h.appLE U V e ≫ Y.presheaf.germ V y hy
      = X.presheaf.germ U (h.base y) (e hy) ≫ h.stalkMap y := by
    simp only [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
    exact (Scheme.Hom.germ_stalkMap ..).symm
  simpa only [CommRingCat.hom_comp] using congrArg CommRingCat.Hom.hom key

theorem comap_of_scheme_sheaf_lem_79 {X Y : Scheme.{u}} (h : Y ⟶ X) (I : X.IdealSheafData) (y : Y) :
    sheafIdealDef (I.comap h) y =
      Ideal.map (h.stalkMap y).hom (sheafIdealDef I (h.base y)) := by
  obtain ⟨U, hU, hxU, -⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
      (show h.base y ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨V, hV, hyV, e⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (show y ∈ h ⁻¹ᵁ U from hxU)
  have hcomp : (Y.presheaf.germ V y hyV).hom.comp (h.appLE U V e).hom
      = (h.stalkMap y).hom.comp (X.presheaf.germ U (h.base y) hxU).hom :=
    eq_of_scheme_lem_276 h U V e y hyV
  rw [ideal_eq_of_sheaf_lem_2 (I.comap h) y ⟨V, hV⟩ hyV,
    ideal_eq_of_sheaf_lem_2 I (h.base y) ⟨U, hU⟩ hxU,
    Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 I h ⟨U, hU⟩ ⟨V, hV⟩ e,
    Ideal.map_map, Ideal.map_map]
  exact congrArg (fun φ => Ideal.map φ (I.ideal ⟨U, hU⟩)) hcomp

theorem comap_le_of_scheme_sheaf_lem_20 {X Y : Scheme.{u}} (h : Y ⟶ X) (I : X.IdealSheafData) (y : Y) :
    aux_sym_9990 I (h.base y) ≤ aux_sym_9990 (I.comap h) y := by
  refine ENat.forall_natCast_le_iff_le.mp fun n hn => ?_
  rw [local_ring_iff_of_sheaf_lem_2] at hn ⊢
  rw [comap_of_scheme_sheaf_lem_79]
  have hmono : Ideal.map (h.stalkMap y).hom (sheafIdealDef I (h.base y))
      ≤ Ideal.map (h.stalkMap y).hom
        (IsLocalRing.maximalIdeal (X.presheaf.stalk (h.base y)) ^ n) := Ideal.map_mono hn
  exact le_trans hmono
    (le_trans (Ideal.map_pow ..).le
      (Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le ..) n))

private theorem le_of_scheme_sheaf_lem_103 {X Y : Scheme.{u}} (h : Y ⟶ X) (J : X.IdealSheafData)
    (y : Y) (hy : (1 : ℕ∞) ≤ aux_sym_9990 (J.comap h) y) : (1 : ℕ∞) ≤ aux_sym_9990 J (h.base y) := by
  have h1 : ((1 : ℕ) : ℕ∞) ≤ aux_sym_9990 (J.comap h) y := by exact_mod_cast hy
  suffices hs : ((1 : ℕ) : ℕ∞) ≤ aux_sym_9990 J (h.base y) by exact_mod_cast hs
  rw [local_ring_iff_of_sheaf_lem_2] at h1 ⊢
  rw [comap_of_scheme_sheaf_lem_79, pow_one] at h1
  rw [pow_one]
  simpa only [IsLocalRing.maximalIdeal_comap] using
    Ideal.le_comap_map.trans (Ideal.comap_mono h1)

theorem aux_sym_7727 (k : Type u) [Field k] [CharZero k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (I : X.IdealSheafData) (y : Y) :
    aux_sym_9990 (I.comap h) y = aux_sym_9990 I (h.base y) := by
  have : LocallyOfFiniteType p := inferInstance
  have : LocallyOfFiniteType (h ≫ p) := inferInstance
  refine le_antisymm ?_ (comap_le_of_scheme_sheaf_lem_20 h I y)
  rcases eq_or_ne (aux_sym_9990 I (h.base y)) ⊤ with hI | hI
  · rw [hI]; exact le_top
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 hI
  rw [← hr]
  rcases aux_sym_1846 (aux_sym_9990 (I.comap h) y) r with hle | hlt
  · exact hle
  exfalso
  have h1 : ((1 : ℕ) : ℕ∞) ≤ aux_sym_9990 (schemeSheafDef_58 k (h ≫ p) r (I.comap h)) y :=
    le_of_scheme_sheaf_lem_92 k (h ≫ p) (I.comap h) y 1 r (by
      rw [Nat.add_comm]; exact hlt)
  rw [comap_eq_of_scheme_sheaf_lem_13 k p h r I] at h1
  have h2 : (1 : ℕ∞) ≤ aux_sym_9990 ((schemeSheafDef_58 k p r I).comap h) y := by exact_mod_cast h1
  have h3 := le_of_scheme_sheaf_lem_103 h (schemeSheafDef_58 k p r I) y h2
  have h4 : aux_sym_9990 (schemeSheafDef_58 k p r I) (h.base y) = ((r - r : ℕ) : ℕ∞) :=
    eq_of_scheme_sheaf_lem_290 k p I (h.base y) hr.symm (le_refl r)
  rw [h4, Nat.sub_self] at h3
  simp at h3

theorem aux_sym_2465 (k : Type u) [Field k] [CharZero k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (I : X.IdealSheafData) (m : ℕ) :
    aux_sym_2398 (I.comap h) m = ⇑h.base ⁻¹' aux_sym_2398 I m := by
  ext y
  simp only [Set.mem_preimage, iff_of_sheaf_lem_16, aux_sym_7727 k p h I y]

end AuxNs6572
