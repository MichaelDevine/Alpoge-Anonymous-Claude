module
public import Proofs.ArtinGalois.CoreArithmeticNs3868ArtinGaloisLt
public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred54
public import Proofs.PolynomialRings.AbelianHeightsMatrix878
public import Proofs.PolynomialRings.AbelianHeightsMatrixDetExists

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs3868

open MvPolynomial Matrix

def IsMatrixEqPred14 (g M : ℕ) : Prop :=
  ∀ (I : Option (Fin g) → CoreArithmeticNs3768 g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
    (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), Siegel τ₁ → Siegel τ₂ →
    matrixDef_34 M τ₁ z₁ s₁ t₁ = matrixDef_34 M τ₂ z₂ s₂ t₂ →
    s₁ ^ 2 * t₁ ^ (g + 1) * matrixDef_878 M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * matrixDef_878 M τ₂ z₂ I

def IsContEqPred4 (g M : ℕ) : Prop :=
  ∀ I : Option (Fin g) → CoreArithmeticNs3768 g M, ContinuousOn (polynomialRingsDef_498 M I) (IsAbsExistsPred320 g M)

def IsMvpolyPolyMatrixExistsPred26 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel τ →
    (∃ c, matrixDef_362 M τ z₀ c ≠ 0) →
    ∃ (d : ℕ) (𝒢 : PolynomialRingsNs2284 (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) d)
      (h : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ),
      𝒢.IsPresentation (mvpolyPolyIdealDef_52 g M) h ∧
      (∀ x ∈ zeroLocus ℂ (mvpolyPolyIdealDef_52 g M), eval x h ≠ 0 → x ∈ IsAbsExistsPred320 g M) ∧
      eval (𝒢.combinatorics_graph_eq_of_finrank_lem (matrixDef_232 M τ z₀)) 𝒢.matrix_linear_eq_lem_10600 ≠ 0

def IsMvpolyPolyMatrixExistsPred158 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (I : Option (Fin g) → CoreArithmeticNs3768 g M) (b : CoreArithmeticNs3768 g M),
      matrixDef_668 M τ b ≠ 0 → (∃ z, matrixDef_878 M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) (d e : ℕ),
        WittSubspaceLawsNs A d e ∧ WittSubspaceLawsNs B d e ∧ IsMvpolyPolyPropPred54 M I b A B ∧
          ∃ z, eval (matrixDef_232 M τ z) B ≠ 0 ∧ matrixDef_878 M τ z I ≠ 0

def IsMvpolyPolyMatrixExistsPred40 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (I : Option (Fin g) → CoreArithmeticNs3768 g M) (b : CoreArithmeticNs3768 g M),
      matrixDef_668 M τ b ≠ 0 → (∃ z, matrixDef_878 M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ) (d e : ℕ),
        (∀ m, A.coeff m ∈ mvpolyPolyDef_190 M) ∧ (∀ m, B.coeff m ∈ mvpolyPolyDef_190 M) ∧
        WittSubspaceLawsNs A d e ∧ WittSubspaceLawsNs B d e ∧ IsMvpolyPolyPropPred54 M I b A B ∧
          ∃ z, eval (matrixDef_232 M τ z) B ≠ 0 ∧ matrixDef_878 M τ z I ≠ 0

def IsPolynomialRingsExistsPred210 (g M : ℕ) : Prop :=
  ∀ x ∈ zeroLocus ℂ (mvpolyPolyIdealDef_52 g M),
    (∃ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T ∧
      eval (fun c => x (Sum.inl c)) (mvpolyPolyProdDef_52 T) ≠ 0) →
    (∃ c : CoreArithmeticNs3768 g M, x (Sum.inr c) ≠ 0) → x ∈ IsMvpolyPolyIdealExistsPred84 g M

def IsMatrixExistsPred36 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel τ →
    (∃ c, matrixDef_362 M τ z₀ c ≠ 0) →
    ∀ ε : ℝ, 0 < ε → ∃ O ∈ nhds (matrixDef_232 M τ z₀),
      ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), Siegel τ' →
        matrixDef_34 M τ' z s r ∈ O →
        ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), Siegel τ'' ∧
          matrixDef_34 M τ'' z' s' r' = matrixDef_34 M τ' z s r ∧
          (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
          ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def IsMatrixExistsPred184 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∃ f : Frame g M, matrixDetMatrixDef_8 M τ f ≠ 0

def IsMatrixExistsPred18 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → CoreArithmeticNs3768 g M, matrixDef_878 M τ z I ≠ 0

def IsMatrixExistsPred262 (g : ℕ) (c : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, IsMatrixAbsSumLePred c (matrixMatrixDef_50 γ τ)

def IsPolynomialRingsLtPred88 (c : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < c g ∧ IsMatrixExistsPred262 g (c g)

def IsPolynomialRingsLtPred32 (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → 0 < N g M ∧ IsMvpolyPolyWeightedHomogExistsPred4 g M (N g M)

end Arithmetic2.AbelianHeights.CoreArithmeticNs3868
