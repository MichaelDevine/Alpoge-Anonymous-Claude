import Mathlib
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def schemeDef_112 (R : schemeDef_214.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ],
    φ ≫ f = f' → AuxNs3978 φ (R k X' f') (R k X f)

def auxDef_2008 : Prop :=
  ∃ R : schemeDef_214.{u},
    schemeDef_160 R ∧ schemeDef_112 R ∧ schemeDef_243 R

theorem aux_lem_30220
    {R : schemeDef_214.{u}} (h : schemeDef_112 R) :
    schemeDef_281 R := by
  intro k _ _ X X' f f' _ _ _ _ _ _ φ r _ hφ
  have : AlgebraicGeometry.Smooth φ := SmoothOfRelativeDimension.smooth r φ
  exact h k X X' f f' φ hφ

theorem aux_lem_14220
    (h : auxDef_2008.{u}) :
    auxDef_3075.{u} := by
  obtain ⟨R, hres, aux_sym_4595, h_step_16375⟩ := h
  exact ⟨R, hres, aux_lem_30220 aux_sym_4595, h_step_16375⟩

end AuxNs6572

end
