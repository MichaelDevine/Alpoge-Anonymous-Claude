module
public import Proofs.Galois.GaloisIntermediateFieldNumberField8
public import Proofs.Matrix.MatrixComplexNhds
public import Proofs.MvPolynomial.MvpolyMatrixDet47
public import Proofs.MvPolynomial.MvpolyMatrixDet71

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6654

open MvPolynomial Matrix

def matrixComplexOptionDef_4 (g M : ℕ) : Prop :=
  ∀ (I : Option (Fin g) → aux_sym_10374 g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
    (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), AuxNs1421 τ₁ → AuxNs1421 τ₂ →
    aux_sym_534 M τ₁ z₁ s₁ t₁ = aux_sym_534 M τ₂ z₂ s₂ t₂ →
    s₁ ^ 2 * t₁ ^ (g + 1) * matrixDetComplexDef_71 M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * matrixDetComplexDef_71 M τ₂ z₂ I

def continuousOptionDef_2 (g M : ℕ) : Prop :=
  ∀ I : Option (Fin g) → aux_sym_10374 g M, ContinuousOn (matrixComplexOptionDef_8 M I) (complexFinsetEvalDef_7 g M)

def mvpolyMatrixComplexDef_5 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), AuxNs1421 τ →
    (∃ c, aux_sym_3667 M τ z₀ c ≠ 0) →
    ∃ (d : ℕ) (𝒢 : AuxNs6719 (aux_sym_10374 g M ⊕ aux_sym_10374 g M) d)
      (h : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ),
      𝒢.aux_decl_163 (mvpolyIdealComplexDef_17 g M) h ∧
      (∀ x ∈ zeroLocus ℂ (mvpolyIdealComplexDef_17 g M), eval x h ≠ 0 → x ∈ complexFinsetEvalDef_7 g M) ∧
      eval (𝒢.aux_sym_313 (matrixComplexDef_45 M τ z₀)) 𝒢.aux_sym_8326 ≠ 0

def mvpolyMatrixComplexDef_52 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (I : Option (Fin g) → aux_sym_10374 g M) (b : aux_sym_10374 g M),
      matrixComplexDef_138 M τ b ≠ 0 → (∃ z, matrixDetComplexDef_71 M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) (d e : ℕ),
        AuxNs499 A d e ∧ AuxNs499 B d e ∧ mvpolyMatrixComplexDef_6 M I b A B ∧
          ∃ z, eval (matrixComplexDef_45 M τ z) B ≠ 0 ∧ matrixDetComplexDef_71 M τ z I ≠ 0

def mvpolyMatrixComplexDef_10 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (I : Option (Fin g) → aux_sym_10374 g M) (b : aux_sym_10374 g M),
      matrixComplexDef_138 M τ b ≠ 0 → (∃ z, matrixDetComplexDef_71 M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (aux_sym_10374 g M ⊕ aux_sym_10374 g M) ℂ) (d e : ℕ),
        (∀ m, A.coeff m ∈ subfieldComplexDef M) ∧ (∀ m, B.coeff m ∈ subfieldComplexDef M) ∧
        AuxNs499 A d e ∧ AuxNs499 B d e ∧ mvpolyMatrixComplexDef_6 M I b A B ∧
          ∃ z, eval (matrixComplexDef_45 M τ z) B ≠ 0 ∧ matrixDetComplexDef_71 M τ z I ≠ 0

def complexFinsetEvalDef_4 (g M : ℕ) : Prop :=
  ∀ x ∈ zeroLocus ℂ (mvpolyIdealComplexDef_17 g M),
    (∃ T : Finset (aux_sym_10374 g M), finsetDef_323 M T ∧
      eval (fun c => x (Sum.inl c)) (mvpolyComplexFinsetDef_19 T) ≠ 0) →
    (∃ c : aux_sym_10374 g M, x (Sum.inr c) ≠ 0) → x ∈ matrixComplexDef_86 g M

def matrixComplexNhdsDef_2 (g M : ℕ) : Prop :=
  ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), AuxNs1421 τ →
    (∃ c, aux_sym_3667 M τ z₀ c ≠ 0) →
    ∀ ε : ℝ, 0 < ε → ∃ O ∈ nhds (matrixComplexDef_45 M τ z₀),
      ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ), AuxNs1421 τ' →
        aux_sym_534 M τ' z s r ∈ O →
        ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), AuxNs1421 τ'' ∧
          aux_sym_534 M τ'' z' s' r' = aux_sym_534 M τ' z s r ∧
          (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
          ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε

def matrixComplexDef_143 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∃ f : Frame g M, auxDef_8630 M τ f ≠ 0

def matrixComplexOptionDef_3 (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → aux_sym_10374 g M, matrixDetComplexDef_71 M τ z I ≠ 0

def matrixComplexDef_209 (g : ℕ) (c : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∃ γ ∈ symplecticGroup (Fin g) ℤ, matrixComplexSumDef_13 c (matrixComplexDef_22 γ τ)

def auxDef_7165 (c : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < c g ∧ matrixComplexDef_209 g (c g)

def auxDef_2685 (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → 0 < N g M ∧ mvpolyMatrixComplexDef_11 g M (N g M)

end aux_sym_5167.aux_sym_6953.AuxNs6654
