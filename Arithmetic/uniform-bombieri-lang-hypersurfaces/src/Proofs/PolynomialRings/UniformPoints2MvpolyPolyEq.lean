import Proofs.ArtinGalois.UniformBoundsPolynomialRingsNs2322

set_option autoImplicit false
namespace UniformPoints2
open IntermediateField GT UniformBounds Set
def IsMvpolyPolyEqPred26 : Prop := PolynomialRingsNs2322 fun k Ω R _ _ _ _ _ _ => ∀ (s q d : ℕ) (t : Fin q → Ω) (y : Fin d → R) (θ : R) (P : MvPolynomial (Option (Fin q ⊕ Fin d)) k),
  let x : Option (Fin q ⊕ Fin d) → R := (·.elim θ (Sum.elim (algebraMap Ω R ∘ t) y))
  CoreArithmeticNs184 k Ω → CoreArithmeticNs184 Ω R → GeneralType Ω R → IsTranscendenceBasis k t → IsTranscendenceBasis Ω y → adjoin k (range x) = ⊤ → P ≠ 0 → MvPolynomial.aeval x P = 0 →
    q + d + P.totalDegree ≤ s → ∀ n ≥ ack 8 (s + 1), ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] (ι : Fin n → R →ₐ[Ω] L), MatrixLinearDefsNs2 ι →
      ∃ W : IntermediateField k L, GeneralType k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
end UniformPoints2
