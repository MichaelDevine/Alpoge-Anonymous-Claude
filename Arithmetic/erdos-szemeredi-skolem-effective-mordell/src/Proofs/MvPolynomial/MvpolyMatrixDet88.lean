module
public import Proofs.NumberField.NumberFieldMvpolyPoly39

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5786

open MvPolynomial Module Fintype

def mvpolyIdealRingHomDef_31 : Prop := ∀ (K κ σ : Type) [Field K] [CharZero K] [Fintype κ] [Fintype σ]
  (z : κ → K) (t : σ → κ) (q : Ideal (MvPolynomial κ ℚ)) (f : MvPolynomial σ ℚ),
  AlgebraicIndependent ℚ (z ∘ t) → (∀ k, IsIntegral (AuxNs2876.subalgebraDef_35 (z ∘ t)) (z k)) →
  IsIntegrallyClosed (AuxNs2876.subalgebraDef_35 z) → q.IsPrime → RingHom.ker (aeval (R := ℚ) z) ≤ q → Prime f →
  q.comap (rename t) = Ideal.span {f} →
    ∃ π ∈ q, ∀ a ∈ q, ∃ s ∉ q, ∃ b, s * a - b * π ∈ RingHom.ker (aeval (R := ℚ) z)

def matrixDetFinrankDef_2 : Prop := ∀ (L κ μ : Type) [Field L] [Fintype κ] [DecidableEq κ] (r : μ → κ → L) (n : ℕ)
  (V : Submodule L (κ → L)), n ≤ card κ → (∀ v : κ → L, (∀ i, ∑ j, r i j * v j = 0) → v ∈ V) →
  finrank L V ≤ n →
    ∃ (B : Finset κ) (e : B → μ), B.card + n = card κ ∧ (Matrix.of fun i j : B => r (e i) j).det ≠ 0

def mvpolyPrimeDef_9 : Prop := ∀ (σ : Type) (f : MvPolynomial σ ℚ), Prime f → ∃ j, ¬ f ∣ pderiv j f

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5786
