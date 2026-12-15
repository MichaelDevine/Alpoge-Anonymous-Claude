import Mathlib
import Reductions.MatrixLinear.SchemesCurvesNs936DataMvpolyPoly756

universe u

open scoped TensorProduct

namespace SchemesCurvesNs936

namespace MatrixLinearDataNs

section Dimension

variable {S R B : Type u} [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] {ι σ : Type} [Finite ι] [Finite σ]
  (hsurj : Function.Surjective (algebraMap S R))
  (P : Algebra.SubmersivePresentation R B ι σ)

theorem core_arithmetic_eq_lem_16590 :
    (matrixLinearDef_168 hsurj P).dimension = P.dimension := by
  have hu : Nat.card Unit = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_unit]
  have h1 : Nat.card (Unit ⊕ ι) = Nat.card ι + 1 := by
    rw [Nat.card_sum, hu]
    omega
  have h2 : Nat.card (Unit ⊕ σ) = Nat.card σ + 1 := by
    rw [Nat.card_sum, hu]
    omega
  show Nat.card (Unit ⊕ ι) - Nat.card (Unit ⊕ σ) = Nat.card ι - Nat.card σ
  rw [h1, h2]
  omega

theorem core_arithmetic_eq_lem_16320
    [Algebra S B] [IsScalarTower S R B] :
    ∃ Q : Algebra.SubmersivePresentation S (MatrixLinearStruct294 hsurj P) (Unit ⊕ ι) (Unit ⊕ σ),
      Q.dimension = P.dimension :=
  ⟨matrixLinearDef_168 hsurj P, core_arithmetic_eq_lem_16590 hsurj P⟩

end Dimension

end MatrixLinearDataNs

section Statement

variable (S R B : Type u) [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] [Algebra S B] [IsScalarTower S R B]

theorem core_arithmetic_eq_of_surj_lem_10 (r : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension r R B]
    (hsurj : Function.Surjective (algebraMap S R)) :
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra S B') (f : B' →ₐ[S] B),
      Algebra.IsStandardSmoothOfRelativeDimension r S B' ∧ Function.Surjective f ∧
        ∃ e : (R ⊗[S] B') ≃ₐ[R] B, ∀ b' : B', e (1 ⊗ₜ[S] b') = f b' := by
  have hinst : Algebra.IsStandardSmoothOfRelativeDimension r R B := ‹_›
  obtain ⟨ι, σ, hσ, hι, P, hdim⟩ := hinst.out
  have : Finite ι := hι
  have : Finite σ := hσ
  refine ⟨MatrixLinearDataNs.MatrixLinearStruct294 hsurj P, inferInstance, inferInstance,
    MatrixLinearDataNs.matrixLinearDef_612 hsurj P, ?_,
    MatrixLinearDataNs.surj_eq_lem_62 hsurj P,
    MatrixLinearDataNs.bijDef_34 hsurj P,
    MatrixLinearDataNs.matrix_linear_eq_lem_634 hsurj P⟩
  exact ⟨⟨Unit ⊕ ι, Unit ⊕ σ, inferInstance, inferInstance,
    MatrixLinearDataNs.matrixLinearDef_168 hsurj P,
    (MatrixLinearDataNs.core_arithmetic_eq_lem_16590 hsurj P).trans hdim⟩⟩

end Statement

end SchemesCurvesNs936
