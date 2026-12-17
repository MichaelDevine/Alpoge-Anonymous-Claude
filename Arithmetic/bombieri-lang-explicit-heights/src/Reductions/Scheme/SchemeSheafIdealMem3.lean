import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace AuxNs6572

theorem aux_mem_lem_282 {A B : CommRingCat.{u}} (e : A ≅ B) {x : A}
    (hx : x ∈ nonZeroDivisors A) : e.hom.hom x ∈ nonZeroDivisors B := by
  obtain ⟨hx1, hx2⟩ := mem_nonZeroDivisors_iff.mp hx
  have h2 : ∀ z : A, e.inv.hom (e.hom.hom z) = z := by
    intro z
    simp
  have h3 : ∀ y : B, e.hom.hom (e.inv.hom y) = y := by
    intro y
    simp
  have key : ∀ y : B, e.hom.hom x * y = 0 → y = 0 := by
    intro y hy
    have h1 : e.inv.hom (e.hom.hom x * y) = 0 := by rw [hy, map_zero]
    rw [map_mul, h2 x] at h1
    have h4 := hx1 _ h1
    rw [← h3 y, h4, map_zero]
  rw [mem_nonZeroDivisors_iff]
  refine ⟨key, fun y hy => key y ?_⟩
  rw [mul_comm]
  exact hy

private theorem le_of_scheme_lem_81 (X : Scheme.{u}) (x : X) (W : X.Opens) (hx : x ∈ W) :
    ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧ (U : X.Opens) ≤ W := by
  obtain ⟨V, hV, hxV, hVW⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  exact ⟨⟨V, hV⟩, hxV, hVW⟩

private theorem eq_of_scheme_lem_272 {Z : Scheme.{u}} (g : Z ⟶ Z) (hg : g = 𝟙 Z) (U : Z.Opens)
    (h : U ≤ g ⁻¹ᵁ U) : g.appLE U U h = 𝟙 _ := by
  subst hg
  simp [Scheme.Hom.appLE]
  exact (Category.id_comp _).trans (Z.presheaf.map_id _)

private theorem le_of_scheme_lem_10 {A B : Scheme.{u}} (e : A ≅ B) (U : B.Opens) :
    U ≤ e.inv ⁻¹ᵁ (e.hom ⁻¹ᵁ U) := by
  intro y hy
  show e.hom.base (e.inv.base y) ∈ U
  have hb : e.hom.base (e.inv.base y) = y := by simp
  rw [hb]
  exact hy

private noncomputable def schemeDef_9 {A B : Scheme.{u}} (e : A ≅ B) (U : B.Opens) :
    Γ(B, U) ≅ Γ(A, e.hom ⁻¹ᵁ U) where
  hom := e.hom.appLE U (e.hom ⁻¹ᵁ U) le_rfl
  inv := e.inv.appLE (e.hom ⁻¹ᵁ U) U (le_of_scheme_lem_10 e U)
  hom_inv_id := by
    rw [Scheme.Hom.appLE_comp_appLE]
    exact eq_of_scheme_lem_272 _ e.inv_hom_id U _
  inv_hom_id := by
    rw [Scheme.Hom.appLE_comp_appLE]
    exact eq_of_scheme_lem_272 _ e.hom_inv_id _ _

private theorem comap_of_scheme_sheaf_lem_106 {X : Scheme.{u}} {I : X.IdealSheafData}
    (hI : AuxNs5008 I) : AuxNs5008 (I.comap (𝟙 X)) := by
  intro x
  obtain ⟨U, f, hxU, hf, h_step_29923⟩ := hI x
  refine ⟨U, f, hxU, hf, ?_⟩
  rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 I (𝟙 X) U U le_rfl,
    eq_of_scheme_lem_272 (𝟙 X) rfl (U : X.Opens) le_rfl, h_step_29923]
  simp

theorem sheaf_of_scheme_lem_3 (X : Scheme.{u}) :
    AuxNs5008 (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨U, hxU, -⟩ := le_of_scheme_lem_81 X x ⊤ trivial
  refine ⟨U, 1, hxU, one_mem _, ?_⟩
  simp

theorem aux_sym_7255 {X X' : Scheme.{u}} (f : X' ⟶ X) :
    AuxNs5008 ((⊤ : X.IdealSheafData).comap f) := by
  intro x
  obtain ⟨U, hU, -⟩ := le_of_scheme_lem_81 X (f.base x) ⊤ trivial
  obtain ⟨V, hV, hVU⟩ := le_of_scheme_lem_81 X' x (f ⁻¹ᵁ (U : X.Opens)) hU
  refine ⟨V, 1, hV, one_mem _, ?_⟩
  have h1 : ((⊤ : X.IdealSheafData).ideal U) = ⊤ := by simp
  rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 (⊤ : X.IdealSheafData) f U V hVU, h1,
    Ideal.map_top, Ideal.span_singleton_one]

theorem AuxNs5008.comap_of_scheme_sheaf_lem_73 {X' X'' : Scheme.{u}} {J : X'.IdealSheafData}
    (aux_sym_5952 : AuxNs5008 J) (e : X'' ≅ X') :
    AuxNs5008 (J.comap e.hom) := by
  intro x
  obtain ⟨U, f, hxU, hf, h_step_4137⟩ := aux_sym_5952 (e.hom.base x)
  refine ⟨⟨e.hom ⁻¹ᵁ (U : X'.Opens), IsAffineOpen.preimage_of_isIso U.2 e.hom⟩,
    (e.hom.appLE (U : X'.Opens) (e.hom ⁻¹ᵁ (U : X'.Opens)) le_rfl).hom f, hxU, ?_, ?_⟩
  · exact AuxNs6572.aux_mem_lem_282 (schemeDef_9 e (U : X'.Opens)) hf
  · rw [Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 J e.hom U
      ⟨e.hom ⁻¹ᵁ (U : X'.Opens), IsAffineOpen.preimage_of_isIso U.2 e.hom⟩ le_rfl, h_step_4137,
      Ideal.map_span, Set.image_singleton]

theorem AuxNs5124.comap_of_scheme_sheaf_lem_105 {X X' : Scheme.{u}} {π : X' ⟶ X}
    {I : X.IdealSheafData} (h : AuxNs5124 π I) : AuxNs5008 (I.comap π) :=
  h.1

theorem AuxNs5124.eq_of_scheme_sheaf_lem {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : AuxNs5124 π I) (W : Scheme.{u}) (g : W ⟶ X) (hg : AuxNs5008 (I.comap g)) :
    ∃! k : W ⟶ X', k ≫ π = g :=
  h.2 W g hg

theorem AuxNs5124.aux_eq_lem_244 {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : AuxNs5124 π I) {W : Scheme.{u}} {g : W ⟶ X} (hg : AuxNs5008 (I.comap g))
    {a b : W ⟶ X'} (ha : a ≫ π = g) (hb : b ≫ π = g) : a = b :=
  (h.2 W g hg).unique ha hb

theorem AuxNs5124.of_scheme_sheaf_lem_3 {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : AuxNs5124 π I) (hI : AuxNs5008 I) : IsIso π := by
  obtain ⟨s, hs, -⟩ := h.2 X (𝟙 X) (comap_of_scheme_sheaf_lem_106 hI)
  refine ⟨⟨s, ?_, hs⟩⟩
  exact h.aux_eq_lem_244 h.1 (by rw [Category.assoc, hs, Category.comp_id]) (Category.id_comp π)

theorem AuxNs5124.of_scheme_sheaf_lem_145 {X X' : Scheme.{u}} {π : X' ⟶ X}
    (h : AuxNs5124 π (⊤ : X.IdealSheafData)) : IsIso π :=
  h.of_scheme_sheaf_lem_3 (sheaf_of_scheme_lem_3 X)

theorem of_scheme_sheaf_lem_306 {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : AuxNs5008 I) : AuxNs5124 (𝟙 X) I := by
  constructor
  · rwa [Scheme.IdealSheafData.comap_id]
  · intro W g _
    refine ⟨g, Category.comp_id g, ?_⟩
    intro y hy
    rw [← hy, Category.comp_id]

theorem AuxNs5124.eq_of_scheme_sheaf_lem_281 {X X₁ X₂ : Scheme.{u}} {π₁ : X₁ ⟶ X} {π₂ : X₂ ⟶ X}
    {I : X.IdealSheafData} (h₁ : AuxNs5124 π₁ I) (h₂ : AuxNs5124 π₂ I)
    {a b : X₁ ⟶ X₂} (ha : a ≫ π₂ = π₁) (hb : b ≫ π₂ = π₁) : a = b :=
  h₂.aux_eq_lem_244 h₁.1 ha hb

theorem AuxNs5124.aux_lem_11617 {X X₁ X₂ : Scheme.{u}} {π₁ : X₁ ⟶ X} {π₂ : X₂ ⟶ X}
    {I : X.IdealSheafData} (h₁ : AuxNs5124 π₁ I) (h₂ : AuxNs5124 π₂ I) :
    ∃ e : X₁ ≅ X₂, e.hom ≫ π₂ = π₁ := by
  obtain ⟨a, ha, -⟩ := h₂.2 X₁ π₁ h₁.1
  obtain ⟨b, hb, -⟩ := h₁.2 X₂ π₂ h₂.1
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · exact h₁.aux_eq_lem_244 h₁.1 (by rw [Category.assoc, hb, ha]) (Category.id_comp π₁)
  · exact h₂.aux_eq_lem_244 h₂.1 (by rw [Category.assoc, ha, hb]) (Category.id_comp π₂)

theorem AuxNs5124.of_scheme_lem_190 {X X' X'' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : AuxNs5124 π I) (e : X'' ≅ X') : AuxNs5124 (e.hom ≫ π) I := by
  have hcomp : I.comap (e.hom ≫ π) = (I.comap π).comap e.hom := by
    simp [Scheme.IdealSheafData.comap_comp]
  refine ⟨?_, ?_⟩
  · rw [hcomp]
    exact h.1.comap_of_scheme_sheaf_lem_73 e
  · intro W g hg
    obtain ⟨k, hk, hk'⟩ := h.2 W g hg
    refine ⟨k ≫ e.inv, ?_, ?_⟩
    · show (k ≫ e.inv) ≫ e.hom ≫ π = g
      rw [Category.assoc, ← Category.assoc e.inv e.hom π, e.inv_hom_id, Category.id_comp, hk]
    · intro m hm
      have hm' : m ≫ e.hom ≫ π = g := hm
      have h_step_2717 : m ≫ e.hom = k := hk' _ ((Category.assoc m e.hom π).trans hm')
      rw [← h_step_2717, Category.assoc, e.hom_inv_id, Category.comp_id]

end AuxNs6572
