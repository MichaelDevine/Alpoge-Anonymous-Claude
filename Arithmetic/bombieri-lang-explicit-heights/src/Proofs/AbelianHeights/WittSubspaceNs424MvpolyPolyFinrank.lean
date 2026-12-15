module
public import Proofs.WittSubspace.WittSubspaceNs424ConvexMeasurePerm

@[expose] public section

namespace WittSubspaceNs424

open NumberField Height MvPolynomial Module

def IsMvpolyPolyFinrankNeZeroPred6 (d : ℕ) (e C : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, ConvexMeasurePermNs β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
      (∀ i, aeval x (ρ i) = 0) → (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) → (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ ConvexMeasurePermNs (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, logHeightDef β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, logHeightDef β x b +
            (Real.log |(discr F : ℝ)| + C n)

def PolynomialRingsNs1034 : Prop := ∀ d, ∃ e C, IsMvpolyPolyFinrankNeZeroPred6 d e C

end WittSubspaceNs424
