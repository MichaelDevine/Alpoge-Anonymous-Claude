import Mathlib
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeMod7
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

def auxDef_4252 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    D.toScheme ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin q)) :=
  AffineSpace.homOfVector
    (D.ι ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin n)))
    (fun i =>
      Sum.elim
        (fun a : Fin M =>
          (ConcreteCategory.hom (Scheme.Hom.appTop D.ι))
            (AffineSpace.coord (Spec (CommRingCat.of k))
              (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n))))
        (fun j : Fin q => (ConcreteCategory.hom (Scheme.Hom.appTop D.ι)) (F j))
        i.down)

theorem scheme_lem_89 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    auxDef_4252 k M n q F D =
      AffineSpace.homOfVector
        (D.ι ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin n)))
        (fun i =>
          Sum.elim
            (fun a : Fin M =>
              (ConcreteCategory.hom (Scheme.Hom.appTop D.ι))
                (AffineSpace.coord (Spec (CommRingCat.of k))
                  (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n))))
            (fun j : Fin q => (ConcreteCategory.hom (Scheme.Hom.appTop D.ι)) (F j))
            i.down) :=
  rfl

theorem aux_lem_29172 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    auxDef_4252 k M n q F D ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin q)) =
      D.ι ≫ schemeDef_189 k (ULift.{u, 0} (Fin M ⊕ Fin n)) := by
  simp [auxDef_4252]

theorem scheme_lem_63 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) (a : Fin M) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_4252 k M n q F D)))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin q))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop D.ι))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inl a) : ULift.{u, 0} (Fin M ⊕ Fin n))) := by
  simp [auxDef_4252]

theorem scheme_lem_74 (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) (j : Fin q) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (auxDef_4252 k M n q F D)))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (ULift.up (Sum.inr j) : ULift.{u, 0} (Fin M ⊕ Fin q))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop D.ι)) (F j) := by
  simp [auxDef_4252]

def schemeIdealRingHomDef_4 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X Y A : Scheme.{u})
    (aux_sym_861 : X ⟶ Spec (CommRingCat.of k)) (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k))
    (aux_sym_2443 : A ⟶ Spec (CommRingCat.of k)) [IsAffine A] [Smooth aux_sym_2443]
    [LocallyOfFiniteType aux_sym_2443] [QuasiCompact aux_sym_2443]
    (i : X ⟶ A) [IsClosedImmersion i], i ≫ aux_sym_2443 = aux_sym_861 →
    ∀ (M : ℕ) (ρ : A ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ],
      ρ ≫ schemeDef_189 k (ULift.{u, 0} (Fin M)) = aux_sym_2443 →
    ∀ (r : ℕ) (h : Y ⟶ X) [SmoothOfRelativeDimension r h], h ≫ aux_sym_861 = aux_sym_9633 →
    ∀ y : Y,
      ∃ (V : Y.Opens) (_ : y ∈ V) (_ : IsAffineOpen V)
        (A' : Scheme.{u}) (h_step_13996 : A' ⟶ Spec (CommRingCat.of k)),
        IsAffine A' ∧ Smooth h_step_13996 ∧ LocallyOfFiniteType h_step_13996 ∧ QuasiCompact h_step_13996 ∧
        ∃ g : A' ⟶ A, Smooth g ∧ g ≫ aux_sym_2443 = h_step_13996 ∧
          ∃ j : V.toScheme ⟶ A', IsClosedImmersion j ∧
            IsPullback j (V.ι ≫ h) g i ∧
            ∃ (n q : ℕ), n = q + r ∧
              ∃ σ : A' ⟶ schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n)),
                IsClosedImmersion σ ∧
                σ ≫ schemeDef_57 k M n = g ≫ ρ ∧
                ∃ (F : Fin q →
                    ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj
                      (Opposite.op ⊤)))
                  (Δ : ↑((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj
                      (Opposite.op ⊤))),
                  RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop σ)) =
                      Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appTop (schemeDef_57 k M n)))
                        (RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop ρ))) ⊔
                      Ideal.span (Set.range F) ∧
                  σ ⁻¹ᵁ ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) = ⊤ ∧
                  Smooth (auxDef_4252 k M n q F
                    ((schemeDef_223 k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ))

end AuxNs6572

end
