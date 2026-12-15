import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme222
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs408

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

def ClosedSchemeStruct6 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X Y A : Scheme.{u})
    (mvpolyPolyIdealDef_20 : X ⟶ Spec (CommRingCat.of k)) (polynomial_rings_eq_lem_6492 : Y ⟶ Spec (CommRingCat.of k))
    (polynomial_rings_eq_lem_1446 : A ⟶ Spec (CommRingCat.of k)) [IsAffine A] [Smooth polynomial_rings_eq_lem_1446]
    [LocallyOfFiniteType polynomial_rings_eq_lem_1446] [QuasiCompact polynomial_rings_eq_lem_1446]
    (i : X ⟶ A) [IsClosedImmersion i], i ≫ polynomial_rings_eq_lem_1446 = mvpolyPolyIdealDef_20 →
    ∀ (M c : ℕ) (ρ : A ⟶ schemeDef_222 k (ULift.{u} (Fin M))) [IsClosedImmersion ρ],
      ρ ≫ schemesCurvesDef_584 k (ULift.{u} (Fin M)) = polynomial_rings_eq_lem_1446 →
      SchemesCurvesNs408 (schemesCurvesDef_584 k (ULift.{u} (Fin M))) ρ c →
    ∀ (r : ℕ) (h : Y ⟶ X) [SmoothOfRelativeDimension r h], h ≫ mvpolyPolyIdealDef_20 = polynomial_rings_eq_lem_6492 →
    ∀ y : Y,
      ∃ (V : Y.Opens) (_ : y ∈ V) (_ : IsAffineOpen V)
        (A' : Scheme.{u}) (h_step_hyp_15860 : A' ⟶ Spec (CommRingCat.of k)),
        IsAffine A' ∧ Smooth h_step_hyp_15860 ∧ LocallyOfFiniteType h_step_hyp_15860 ∧ QuasiCompact h_step_hyp_15860 ∧
        ∃ g : A' ⟶ A, Smooth g ∧ g ≫ polynomial_rings_eq_lem_1446 = h_step_hyp_15860 ∧
          ∃ j : V.toScheme ⟶ A', IsClosedImmersion j ∧
            IsPullback j (V.ι ≫ h) g i ∧
            ∃ N₀ : ℕ, r ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
              ∃ σ : A' ⟶ schemeDef_222 k (ULift.{u} (Fin (M + N))),
                IsClosedImmersion σ ∧
                σ ≫ schemesCurvesDef_584 k (ULift.{u} (Fin (M + N))) = h_step_hyp_15860 ∧
                SchemesCurvesNs408
                  (schemesCurvesDef_584 k (ULift.{u} (Fin (M + N)))) σ (c + (N - r))

end SchemesCurvesNs936

end
