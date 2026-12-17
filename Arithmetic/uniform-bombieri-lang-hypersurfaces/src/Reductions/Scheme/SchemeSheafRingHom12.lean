import Mathlib
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListEq14
import Reductions.Scheme.SchemeSheafRingHom10
import Reductions.Scheme.SchemeSheafRingHom14
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

theorem scheme_lem_12 :
    ∀ (X : Scheme.{u}), AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.id X) := by
  intro X
  infer_instance

theorem scheme_surjective_lem_2 :
    ∀ (X : Scheme.{u}), AlgebraicGeometry.Surjective (CategoryTheory.CategoryStruct.id X) := by
  intro X
  constructor
  intro x
  exact ⟨x, rfl⟩

theorem scheme_sheaf_eq_lem_16 :
    ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (I : Z.IdealSheafData),
      (I.comap g).comap f = I.comap (f ≫ g) := by
  intro X Y Z f g I
  simp

theorem scheme_lem_33 :
    ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S),
      CategoryTheory.IsPullback σ' ψ φ σ → AlgebraicGeometry.Smooth φ →
        AlgebraicGeometry.Smooth ψ := by
  intro X Y S S' σ σ' φ ψ hpb hφ
  have : AlgebraicGeometry.Smooth φ := hφ
  exact MorphismProperty.of_isPullback hpb hφ

theorem scheme_sheaf_ne_lem :
    ∀ (X Y : Scheme.{u}) (h : Y ⟶ X) [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData),
      Z ≠ ⊤ → Z.comap h ≠ ⊤ := by
  intro X Y h hsurj Z aux_sym_5944
  have aux_sym_8036 : (↑Z.support : Set ↥X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    exact aux_sym_5944 ((Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 Z).mpr he)
  obtain ⟨x, hx⟩ := aux_sym_8036
  obtain ⟨y, hy⟩ := hsurj.1 x
  subst hy
  refine (Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_31 _).mp ⟨y, ?_⟩
  simpa [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] using hx

theorem ring_hom_lem_8 :
    ∀ (T : AuxNs6492.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Flat (ringHomDef_27 T K f) := by
  intro T K _ f
  have aux_sym_10493 : AlgebraicGeometry.Flat (schemeRingHomDef_25 T.base K f) := h_step_36374 ..
  exact MorphismProperty.of_isPullback
    ((CategoryTheory.IsPullback.of_hasPullback T.aux_sym_535 (schemeRingHomDef_25 T.base K f)).flip)
    aux_sym_10493

theorem ring_hom_surjective_lem :
    ∀ (T : AuxNs6492.{u}) (K : Type u) [Field K] (f : T.base →+* K),
      AlgebraicGeometry.Surjective (ringHomDef_27 T K f) := by
  intro T K _ f
  have hsurj : AlgebraicGeometry.Surjective (schemeRingHomDef_25 T.base K f) :=
    h_step_27570 ..
  exact surjective_of_scheme_lem_9 T.aux_sym_535
    (CategoryTheory.Limits.pullback.snd T.aux_sym_535 (schemeRingHomDef_25 T.base K f))
    (schemeRingHomDef_25 T.base K f) (ringHomDef_27 T K f)
    (CategoryTheory.IsPullback.of_hasPullback T.aux_sym_535 (schemeRingHomDef_25 T.base K f)).flip

theorem sheaf_ring_hom_ne_lem :
    ∀ (T : AuxNs6492.{u}) (K : Type u) [Field K] (f : T.base →+* K)
      (I : T.scheme.IdealSheafData), I ≠ ⊤ → I.comap (ringHomDef_27 T K f) ≠ ⊤ := by
  intro T K _ f I hI
  have : AlgebraicGeometry.Surjective (ringHomDef_27 T K f) :=
    ring_hom_surjective_lem T K f
  exact scheme_sheaf_ne_lem _ _ (ringHomDef_27 T K f) I hI

end AuxNs6572
