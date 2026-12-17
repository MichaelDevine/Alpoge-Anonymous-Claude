import Mathlib
import Reductions.MvPolynomial.MvpolyMatrixDet

universe u

open scoped TensorProduct

namespace AuxNs6572

namespace AuxNs2412

section Dimension

variable {S R B : Type u} [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] {ι σ : Type} [Finite ι] [Finite σ]
  (hsurj : Function.Surjective (algebraMap S R))
  (P : Algebra.SubmersivePresentation R B ι σ)

theorem aux_eq_lem_10705 :
    (auxDef_1327 hsurj P).dimension = P.dimension := by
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

theorem aux_eq_lem_10534
    [Algebra S B] [IsScalarTower S R B] :
    ∃ Q : Algebra.SubmersivePresentation S (localizationDef_9 hsurj P) (Unit ⊕ ι) (Unit ⊕ σ),
      Q.dimension = P.dimension :=
  ⟨auxDef_1327 hsurj P, aux_eq_lem_10705 hsurj P⟩

end Dimension

end AuxNs2412

section Statement

variable (S R B : Type u) [CommRing S] [CommRing R] [CommRing B]
  [Algebra S R] [Algebra R B] [Algebra S B] [IsScalarTower S R B]

theorem alg_hom_eq_lem_206 (r : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension r R B]
    (hsurj : Function.Surjective (algebraMap S R)) :
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra S B') (f : B' →ₐ[S] B),
      Algebra.IsStandardSmoothOfRelativeDimension r S B' ∧ Function.Surjective f ∧
        ∃ e : (R ⊗[S] B') ≃ₐ[R] B, ∀ b' : B', e (1 ⊗ₜ[S] b') = f b' := by
  have hinst : Algebra.IsStandardSmoothOfRelativeDimension r R B := ‹_›
  obtain ⟨ι, σ, hσ, hι, P, hdim⟩ := hinst.out
  have : Finite ι := hι
  have : Finite σ := hσ
  refine ⟨AuxNs2412.localizationDef_9 hsurj P, inferInstance, inferInstance,
    AuxNs2412.aux_sym_4269 hsurj P, ?_,
    AuxNs2412.aux_surjective_lem_64 hsurj P,
    AuxNs2412.algHomDef_254 hsurj P,
    AuxNs2412.aux_eq_lem_813 hsurj P⟩
  exact ⟨⟨Unit ⊕ ι, Unit ⊕ σ, inferInstance, inferInstance,
    AuxNs2412.auxDef_1327 hsurj P,
    (AuxNs2412.aux_eq_lem_10705 hsurj P).trans hdim⟩⟩

end Statement

end AuxNs6572
