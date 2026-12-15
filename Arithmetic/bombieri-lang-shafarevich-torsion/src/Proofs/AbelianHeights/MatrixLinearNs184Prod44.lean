import Proofs.AbelianHeights.MatrixLinearNs184NumberFieldAbelianHeightsNs180

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

def prodDef_44 {K : Type} [Field K] {r : ℕ} (y : Fin r ⊕ Fin r → K) (σ : Equiv.Perm (Fin r ⊕ Fin r)) : K :=
  ∏ i, (y (σ (.inl i)) - y (σ (.inr i)))

def prodDef_56 {K : Type} [Field K] {r : ℕ} (y : Fin r ⊕ Fin r → K) (σ : Equiv.Perm (Fin r ⊕ Fin r)) : K :=
  (∏ i, ∏ j ∈ Finset.Ioi i, (y (σ (.inl j)) - y (σ (.inl i)))) *
    ∏ i, ∏ j ∈ Finset.Ioi i, (y (σ (.inr j)) - y (σ (.inr i)))

def IsMvpolyPolyLogHeightExistsPred22 (r : ℕ) : Prop :=
  ∃ (Θ : MvPolynomial (Fin r ⊕ Fin r) ℤ) (C : ℝ) (B : ℕ), Θ ≠ 0 ∧
    ∀ (K : Type) [Field K] [NumberField K] (y : Fin r ⊕ Fin r → K), Function.Injective y →
      MvPolynomial.aeval y Θ ≠ 0 →
        Height.logHeight (prodDef_44 y) / (Module.finrank ℚ K : ℝ) ≤
          13 / (2 * (r : ℝ)) * (Height.logHeight (prodDef_56 y) / (Module.finrank ℚ K : ℝ)) +
            C * Real.log (2 * (Module.finrank ℚ K : ℝ)) ^ B *
              (1 + Real.log |((NumberField.discr K : ℤ) : ℝ)| / (Module.finrank ℚ K : ℝ))

def IsAbelianHeightsLePred16 (de : ℕ) : Prop := 2 ≤ de → (∀ r, 16 ≤ r → IsMvpolyPolyLogHeightExistsPred22 r) → ContainsSpecialLinear de

end MatrixLinearNs184
