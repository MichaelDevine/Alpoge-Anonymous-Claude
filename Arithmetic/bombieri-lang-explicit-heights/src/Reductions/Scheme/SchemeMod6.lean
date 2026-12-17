import Mathlib
import Reductions.Scheme.SchemeMod
import Reductions.Scheme.SchemeFinsetComap

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def schemeDef_139 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X Y A : Scheme.{u})
    (aux_sym_861 : X ⟶ Spec (CommRingCat.of k)) (aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k))
    (aux_sym_2443 : A ⟶ Spec (CommRingCat.of k)) [IsAffine A] [Smooth aux_sym_2443]
    [LocallyOfFiniteType aux_sym_2443] [QuasiCompact aux_sym_2443]
    (i : X ⟶ A) [IsClosedImmersion i], i ≫ aux_sym_2443 = aux_sym_861 →
    ∀ (M c : ℕ) (ρ : A ⟶ schemeDef_223 k (ULift.{u} (Fin M))) [IsClosedImmersion ρ],
      ρ ≫ schemeDef_189 k (ULift.{u} (Fin M)) = aux_sym_2443 →
      AuxNs2902 (schemeDef_189 k (ULift.{u} (Fin M))) ρ c →
    ∀ (r : ℕ) (h : Y ⟶ X) [SmoothOfRelativeDimension r h], h ≫ aux_sym_861 = aux_sym_9633 →
    ∀ y : Y,
      ∃ (V : Y.Opens) (_ : y ∈ V) (_ : IsAffineOpen V)
        (A' : Scheme.{u}) (h_step_13996 : A' ⟶ Spec (CommRingCat.of k)),
        IsAffine A' ∧ Smooth h_step_13996 ∧ LocallyOfFiniteType h_step_13996 ∧ QuasiCompact h_step_13996 ∧
        ∃ g : A' ⟶ A, Smooth g ∧ g ≫ aux_sym_2443 = h_step_13996 ∧
          ∃ j : V.toScheme ⟶ A', IsClosedImmersion j ∧
            IsPullback j (V.ι ≫ h) g i ∧
            ∃ N₀ : ℕ, r ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
              ∃ σ : A' ⟶ schemeDef_223 k (ULift.{u} (Fin (M + N))),
                IsClosedImmersion σ ∧
                σ ≫ schemeDef_189 k (ULift.{u} (Fin (M + N))) = h_step_13996 ∧
                AuxNs2902
                  (schemeDef_189 k (ULift.{u} (Fin (M + N)))) σ (c + (N - r))

end AuxNs6572

end
