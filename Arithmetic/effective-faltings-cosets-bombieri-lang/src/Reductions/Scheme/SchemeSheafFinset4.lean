import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeFinsetComap
import Reductions.Scheme.SchemeSheafIdeal27

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs2902

variable {k : Type u} [Field k]

private theorem of_scheme_lem_201 {X Y : Scheme.{u}} (f : X ⟶ Y) [AlgebraicGeometry.Smooth f]
    (U : Y.Opens) : AlgebraicGeometry.Smooth (f.resLE U (f ⁻¹ᵁ U) le_rfl) := by
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth)
    (isPullback_morphismRestrict f U).flip ‹AlgebraicGeometry.Smooth f›

private theorem eq_of_scheme_lem_8 {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f := by
  simp [Scheme.Hom.resLE_comp_ι]

private theorem comap_eq_of_scheme_lem_2 {X X' X'' X₂ : Scheme.{u}} {τ : X ⟶ X'} [IsClosedImmersion τ]
    {g : X'' ⟶ X'} {τ'' : X₂ ⟶ X''} {p : X₂ ⟶ X} (H : IsPullback p τ'' τ g) :
    τ''.ker = τ.ker.comap g := by
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion τ g, ← H.flip.isoPullback_hom_fst,
    Scheme.Hom.ker_comp_of_isIso]

private theorem comap_eq_of_scheme_lem_17 {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f] (U : Y.Opens) :
    (f.resLE U (f ⁻¹ᵁ U) le_rfl).ker = f.ker.comap U.ι := by
  have H := (isPullback_morphismRestrict f U).flip
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  exact comap_eq_of_scheme_lem_2 H

private theorem comap_eq_of_scheme_lem_37 {X Y Z : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f] (φ : Y ≅ Z) :
    (f ≫ φ.hom).ker = f.ker.comap φ.inv :=
  comap_eq_of_scheme_lem_2 (p := 𝟙 X) (IsPullback.of_horiz_isIso ⟨by simp⟩)

theorem of_scheme_lem_300 {X X' X'' X₂ : Scheme.{u}}
    {s : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} [IsClosedImmersion τ]
    {g : X'' ⟶ X'} [AlgebraicGeometry.Smooth g] {τ'' : X₂ ⟶ X''} {p : X₂ ⟶ X}
    {c : ℕ} (H : IsPullback p τ'' τ g) (h : AuxNs2902 s τ c) :
    AuxNs2902 (g ≫ s) τ'' c := by
  intro x
  obtain ⟨U, hU, q, hq, hqs, aux_sym_5181⟩ := h (p.base x)
  have : AlgebraicGeometry.Smooth q := hq
  have : AlgebraicGeometry.Smooth (g.resLE U (g ⁻¹ᵁ U) le_rfl) := of_scheme_lem_201 g U
  have hw : τ.base (p.base x) = g.base (τ''.base x) :=
    congrArg (fun m : X₂ ⟶ X' => m.base x) H.w
  refine ⟨g ⁻¹ᵁ U, ?_, g.resLE U (g ⁻¹ᵁ U) le_rfl ≫ q, inferInstance, ?_, ?_⟩
  · show g.base (τ''.base x) ∈ U
    rw [← hw]
    exact hU
  · rw [Category.assoc, hqs, ← Category.assoc, eq_of_scheme_lem_8 g U, Category.assoc]
  · calc schemeSheafComapDef_13 τ''.ker (g ⁻¹ᵁ U)
        = (τ.ker.comap g).comap (g ⁻¹ᵁ U).ι := by
          rw [comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_lem_2 H]
      _ = τ.ker.comap ((g ⁻¹ᵁ U).ι ≫ g) := by rw [Scheme.IdealSheafData.comap_comp]
      _ = τ.ker.comap (g.resLE U (g ⁻¹ᵁ U) le_rfl ≫ U.ι) := by rw [eq_of_scheme_lem_8 g U]
      _ = (τ.ker.comap U.ι).comap (g.resLE U (g ⁻¹ᵁ U) le_rfl) := by
          rw [Scheme.IdealSheafData.comap_comp]
      _ = ((schemeSheafIdealDef k c Finset.univ).comap q).comap
            (g.resLE U (g ⁻¹ᵁ U) le_rfl) := by rw [← comap_eq_of_scheme_sheaf_lem_196, aux_sym_5181]
      _ = (schemeSheafIdealDef k c Finset.univ).comap
            (g.resLE U (g ⁻¹ᵁ U) le_rfl ≫ q) := by rw [Scheme.IdealSheafData.comap_comp]

theorem of_scheme_lem_265 {X X' : Scheme.{u}}
    {s : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} [IsClosedImmersion τ] {c : ℕ}
    (h : AuxNs2902 s τ c) (O : X'.Opens) :
    AuxNs2902 (O.ι ≫ s) (τ.resLE O (τ ⁻¹ᵁ O) le_rfl) c := by
  intro x
  obtain ⟨U, hU, q, hq, hqs, aux_sym_5181⟩ := h ((τ ⁻¹ᵁ O).ι.base x)
  have : AlgebraicGeometry.Smooth q := hq
  have : AlgebraicGeometry.Smooth O.ι := inferInstance
  have : AlgebraicGeometry.Smooth (O.ι.resLE U (O.ι ⁻¹ᵁ U) le_rfl) := of_scheme_lem_201 O.ι U
  have hw : O.ι.base ((τ.resLE O (τ ⁻¹ᵁ O) le_rfl).base x) = τ.base ((τ ⁻¹ᵁ O).ι.base x) :=
    congrArg (fun m : (τ ⁻¹ᵁ O).toScheme ⟶ X' => m.base x) (eq_of_scheme_lem_8 τ O)
  refine ⟨O.ι ⁻¹ᵁ U, ?_, O.ι.resLE U (O.ι ⁻¹ᵁ U) le_rfl ≫ q, inferInstance, ?_, ?_⟩
  · show O.ι.base ((τ.resLE O (τ ⁻¹ᵁ O) le_rfl).base x) ∈ U
    rw [hw]
    exact hU
  · rw [Category.assoc, hqs, ← Category.assoc, eq_of_scheme_lem_8 O.ι U, Category.assoc]
  · calc schemeSheafComapDef_13 (τ.resLE O (τ ⁻¹ᵁ O) le_rfl).ker (O.ι ⁻¹ᵁ U)
        = (τ.ker.comap O.ι).comap (O.ι ⁻¹ᵁ U).ι := by
          rw [comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_lem_17]
      _ = τ.ker.comap ((O.ι ⁻¹ᵁ U).ι ≫ O.ι) := by rw [Scheme.IdealSheafData.comap_comp]
      _ = τ.ker.comap (O.ι.resLE U (O.ι ⁻¹ᵁ U) le_rfl ≫ U.ι) := by rw [eq_of_scheme_lem_8 O.ι U]
      _ = (τ.ker.comap U.ι).comap (O.ι.resLE U (O.ι ⁻¹ᵁ U) le_rfl) := by
          rw [Scheme.IdealSheafData.comap_comp]
      _ = ((schemeSheafIdealDef k c Finset.univ).comap q).comap
            (O.ι.resLE U (O.ι ⁻¹ᵁ U) le_rfl) := by rw [← comap_eq_of_scheme_sheaf_lem_196, aux_sym_5181]
      _ = (schemeSheafIdealDef k c Finset.univ).comap
            (O.ι.resLE U (O.ι ⁻¹ᵁ U) le_rfl ≫ q) := by rw [Scheme.IdealSheafData.comap_comp]

theorem of_scheme_lem_368 {X X' X'' : Scheme.{u}}
    {s : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} [IsClosedImmersion τ] {c : ℕ}
    (h : AuxNs2902 s τ c) (φ : X' ≅ X'')
    (s' : X'' ⟶ Spec (CommRingCat.of k)) (hφ : φ.hom ≫ s' = s) :
    AuxNs2902 s' (τ ≫ φ.hom) c := by
  intro x
  obtain ⟨U, hU, q, hq, hqs, aux_sym_5181⟩ := h x
  have : AlgebraicGeometry.Smooth q := hq
  have : AlgebraicGeometry.Smooth φ.inv := inferInstance
  have : AlgebraicGeometry.Smooth (φ.inv.resLE U (φ.inv ⁻¹ᵁ U) le_rfl) := of_scheme_lem_201 φ.inv U
  have hs' : φ.inv ≫ s = s' := by rw [← hφ, Iso.inv_hom_id_assoc]
  refine ⟨φ.inv ⁻¹ᵁ U, ?_, φ.inv.resLE U (φ.inv ⁻¹ᵁ U) le_rfl ≫ q, inferInstance, ?_, ?_⟩
  · show φ.inv.base ((τ ≫ φ.hom).base x) ∈ U
    have hb : φ.inv.base ((τ ≫ φ.hom).base x) = τ.base x :=
      congrArg (fun m : X ⟶ X' => m.base x) (by simp : (τ ≫ φ.hom) ≫ φ.inv = τ)
    rw [hb]
    exact hU
  · rw [Category.assoc, hqs, ← Category.assoc, eq_of_scheme_lem_8 φ.inv U, Category.assoc, hs']
  · calc schemeSheafComapDef_13 (τ ≫ φ.hom).ker (φ.inv ⁻¹ᵁ U)
        = (τ.ker.comap φ.inv).comap (φ.inv ⁻¹ᵁ U).ι := by
          rw [comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_lem_37]
      _ = τ.ker.comap ((φ.inv ⁻¹ᵁ U).ι ≫ φ.inv) := by rw [Scheme.IdealSheafData.comap_comp]
      _ = τ.ker.comap (φ.inv.resLE U (φ.inv ⁻¹ᵁ U) le_rfl ≫ U.ι) := by
          rw [eq_of_scheme_lem_8 φ.inv U]
      _ = (τ.ker.comap U.ι).comap (φ.inv.resLE U (φ.inv ⁻¹ᵁ U) le_rfl) := by
          rw [Scheme.IdealSheafData.comap_comp]
      _ = ((schemeSheafIdealDef k c Finset.univ).comap q).comap
            (φ.inv.resLE U (φ.inv ⁻¹ᵁ U) le_rfl) := by rw [← comap_eq_of_scheme_sheaf_lem_196, aux_sym_5181]
      _ = (schemeSheafIdealDef k c Finset.univ).comap
            (φ.inv.resLE U (φ.inv ⁻¹ᵁ U) le_rfl ≫ q) := by rw [Scheme.IdealSheafData.comap_comp]

theorem of_scheme_lem_2 {X X' X₀ : Scheme.{u}}
    {s : X' ⟶ Spec (CommRingCat.of k)} {τ : X ⟶ X'} {c : ℕ}
    (h : AuxNs2902 s τ c) (e : X₀ ≅ X) :
    AuxNs2902 s (e.hom ≫ τ) c := by
  intro x
  obtain ⟨U, hU, q, hq, hqs, aux_sym_5181⟩ := h (e.hom.base x)
  refine ⟨U, hU, q, hq, hqs, ?_⟩
  rw [comap_eq_of_scheme_sheaf_lem_196, Scheme.Hom.ker_comp_of_isIso, ← comap_eq_of_scheme_sheaf_lem_196, aux_sym_5181]

end AuxNs2902

end AuxNs6572

end
