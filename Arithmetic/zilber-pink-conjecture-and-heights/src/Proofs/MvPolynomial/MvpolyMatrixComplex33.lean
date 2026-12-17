module
public import Proofs.Galois.GaloisIntermediateFieldNumberField8
public import Proofs.Matrix.MatrixComplex3
public import Proofs.MvPolynomial.MvpolyMatrixDet47
public import Proofs.MvPolynomial.MvpolyMatrixDet71
public import Proofs.MvPolynomial.MvpolyMatrixComplex52
public import Proofs.MvPolynomial.MvpolyMatrixComplex9

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6654

open MvPolynomial Matrix

variable {g M : ℕ}

def finsetEvalDef_2 (g M : ℕ) : Prop :=
  ∀ x ∈ closure (matrixComplexDef_86 g M),
    (∃ T : Finset (aux_sym_10374 g M), finsetDef_323 M T ∧
      eval (fun c => x (Sum.inl c)) (mvpolyComplexFinsetDef_19 T) ≠ 0) →
    (∃ c : aux_sym_10374 g M, x (Sum.inr c) ≠ 0) → x ∈ matrixComplexDef_86 g M

def matrixComplexOptionDef_6 (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → matrixComplexSumDef_13 c τ →
    ∀ z : Fin g → ℂ, ∃ I : Option (Fin g) → aux_sym_10374 g M, matrixDetComplexDef_71 M τ z I ≠ 0

def matrixComplexNormDef_9 (g : ℕ) (c : ℝ) (M : ℕ) : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → matrixComplexSumDef_13 c τ →
      (∃ c' : aux_sym_10374 g M, δ ≤ ‖matrixComplexDef_138 M τ c'‖) ∧
      (∀ c' : aux_sym_10374 g M, ‖matrixComplexDef_138 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (aux_sym_10374 g M), finsetDef_323 M T →
        ‖eval (aux_sym_5297 M τ) (mvpolyComplexFinsetDef_19 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def matrixComplexDef_150 (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → AuxNs1421 τ' →
    (∀ p q, matrixComplexDef_174 2 τ τ' (aux_sym_728 τ M p q) (aux_sym_728 τ' M p q)) →
      ∀ z, ∃ z', matrixComplexDef_174 2 τ τ' z z'

def matrixComplexDef_116 (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → AuxNs1421 τ' → matrixComplexDef_166 M τ τ' →
    ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
      AuxNs5772 (M * 2) γ ∧ τ' = matrixComplexDef_3 γ τ

def matrixComplexDef_146 (g M : ℕ) : Prop :=
  ∀ τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ₁ → AuxNs1421 τ₂ → matrixComplexDef_166 M τ₁ τ₂ →
    ∀ z, ∃ z', matrixComplexDef_174 M τ₁ τ₂ z z'

def mvpolyMatrixComplexDef_53 (k : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < k g ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ y : aux_sym_10374 g 2 → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (aux_sym_10374 g 2) ℂ, G.IsHomogeneous (k g) →
        (∀ z, eval (matrixComplexDef_77 2 τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • matrixComplexDef_77 2 τ z

def mvpolyMatrixComplexDef_38 (m : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ g N k : ℕ, 0 < N → 2 ∣ N → 0 < k → 0 < m g N k ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (aux_sym_10374 g N) ℂ), AuxNs1421 τ →
      G.IsHomogeneous k →
      (∀ p q, eval (matrixComplexDef_77 N τ (aux_sym_728 τ (m g N k) p q)) G = 0) →
        ∀ z, eval (matrixComplexDef_77 N τ z) G = 0

def matrixComplexDef_9 (K : ℕ → ℕ → ℕ) : Prop :=
  ∀ g N : ℕ, 2 ≤ N → 0 < K g N ∧ ∀ M : ℕ, 0 < M → K g N ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      AuxNs5772 (M * N) γ → ∃ ε : aux_sym_10374 g M → ℂ,
        (∀ c c', auxDef_3789 M N c c' → ε c = ε c') ∧
        ∀ τ, AuxNs1421 τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, aux_sym_3667 M (matrixComplexDef_3 γ τ) (A *ᵥ z) c = h z * ε c * aux_sym_3667 M τ z c

def auxDef_9802 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → complexFinsetEvalDef_4 g M

def auxDef_8514 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → matrixComplexDef_146 g M

def auxDef_6062 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → mvpolyMatrixRingHomDef g M hM

def auxDef_1743 (L B B' : ℕ → ℕ) (g : ℕ) : ℕ :=
  L g * (2 * max (B g) 1) * (4 * max (B' g) 1)

def auxDef_4525 (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ) (g : ℕ) : ℕ :=
  Nat.lcm (2 * m g 2 (k g)) (K g 2)

def auxDef_10351 (L L' : ℕ → ℕ) (g : ℕ) : ℕ :=
  2 * Nat.lcm 4 (Nat.lcm (L g) (L' g))

def auxDef_4780 : Prop :=
  matrixComplexDef_9 fun _ N => 2 * N

def auxDef_2589 : Prop :=
  matrixComplexDef_192 → matrixComplexDef_55 → matrixComplexDef_5 →
    matrixComplexDef_188 → matrixComplexDef_101 → matrixComplexDef_63 →
    ∀ (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ → ℕ), mvpolyMatrixComplexDef_53 k →
      mvpolyMatrixComplexDef_38 m → matrixComplexDef_9 K →
      ∀ g M : ℕ, 0 < M → 2 * m g 2 (k g) ∣ M → K g 2 ∣ M → matrixComplexDef_146 g M

def auxDef_307 : Prop :=
  matrixDetComplexDef_61 → matrixDetComplexDef_55 → matrixComplexDistDef_5 →
    ∀ (g : ℕ) (c : ℝ) (B : ℕ), 0 < c → matrixComplexDef_209 g c →
      (∀ M : ℕ, B ≤ M → matrixComplexOptionDef_6 g c M) →
      ∀ M : ℕ, 0 < M → 2 * max B 1 ∣ M → matrixComplexOptionDef_3 g M

def auxDef_7415 : Prop :=
  matrixDetComplexDef_61 → matrixDetComplexDef_55 → matrixComplexDistDef_5 →
    matrixComplexDef_103 →
    ∀ (g : ℕ) (c : ℝ) (B : ℕ), 0 < c → matrixComplexDef_209 g c →
      (∀ M : ℕ, B ≤ M → matrixComplexNormDef_9 g c M) →
      ∀ M : ℕ, 0 < M → 4 * max B 1 ∣ M → finsetEvalDef_2 g M

def auxDef_12318 : Prop :=
  auxDef_2312 → mvpolyComplexAevalDef_15 → matrixComplexDistDef_4 → matrixComplexDistDef_5 →
    mvpolyIdealComplexDef_19 → mvpolyIdealComplexDef_54 → mvpolyPolyComplexDef_28 →
    mvpolyFinrankIdealDef_4 →
    ∀ g M : ℕ, 0 < M → matrixComplexDef_143 g M → matrixComplexOptionDef_3 g M →
      finsetEvalDef_2 g M → complexFinsetEvalDef_4 g M

def auxDef_10670 : Prop :=
  matrixComplexFinsetDef → coprimeFinsetDef → matrixComplexDef_55 → normDef_21 →
    ∀ (g M : ℕ) (hM : 0 < M), 4 ∣ M → complexFinsetEvalDef_4 g M → matrixComplexDef_146 g M →
      matrixRingHomCoprimeDef_3 g M hM → matrixRingHomCoprimeDef g M hM

def auxDef_7428 : Prop :=
  auxDef_307 → auxDef_7415 → auxDef_12318 →
  mvpolyComplexAevalDef_15 →
    ∀ (L B B' : ℕ → ℕ) (c : ℕ → ℝ),
      (∀ g, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M → matrixComplexDef_143 g M) →
      auxDef_7165 c →
      (∀ g M : ℕ, B g ≤ M → matrixComplexOptionDef_6 g (c g) M) →
      (∀ g M : ℕ, B' g ≤ M → matrixComplexNormDef_9 g (c g) M) →
      auxDef_9802 (auxDef_1743 L B B')

def auxDef_1212 : Prop :=
  auxDef_10670 → matrixRingHomComplexDef_2 → mvpolyMatrixRingHomDef_27 → matrixComplexDef_55 →
    ∀ L L' : ℕ → ℕ, auxDef_9802 L → auxDef_8514 L' →
      auxDef_6062 (auxDef_10351 L L')

end aux_sym_5167.aux_sym_6953.AuxNs6654
