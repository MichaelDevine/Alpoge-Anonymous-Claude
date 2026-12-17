module
public import Proofs.Galois.GaloisIntermediateFieldNumberField8
public import Proofs.MvPolynomial.MvpolyMatrixDet71
public import Proofs.MvPolynomial.MvpolyMatrixIdeal18
public import Proofs.Matrix.MatrixDetRingHom
public import Proofs.MvPolynomial.MvpolyMatrixComplex9

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6654

open Matrix Complex MvPolynomial

variable {g M : ℕ}

def matrixDetProdDef (C : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < C g ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ ∏ i, aux_sym_9437 Y U i i ≤ C g * Y.det

def aux_sym_3312 (g : ℕ) : ℝ :=
  (4 / 3 : ℝ) ^ (g * (g - 1) / 2)

def auxDef_3228 : Prop :=
  matrixDetProdDef aux_sym_3312

def matrixDetSumDef_4 (c : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < c g ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      let Y' := (U.map (Int.cast : ℤ → ℝ))ᵀ * Y * U.map (Int.cast : ℤ → ℝ)
      (∀ i j, i ≤ j → Y' i i ≤ Y' j j) ∧ (∀ i j, i < j → 2 * |Y' i j| ≤ Y' i i) ∧
        ∀ m : Fin g → ℝ, c g * ∑ i, Y' i i * m i ^ 2 ≤ m ⬝ᵥ Y' *ᵥ m

def auxDef_9002 (C : ℕ → ℝ) (g : ℕ) : ℝ :=
  1 / (C g * (g.factorial * g + 1))

def auxDef_5797 : Prop :=
  ∀ C : ℕ → ℝ, matrixDetProdDef C → matrixDetSumDef_4 (auxDef_9002 C)

def auxDef_4612 : Prop :=
  ∀ c : ℕ → ℝ, matrixDetComplexDef_61 → matrixDetSumDef_4 c → matrixDetComplexDef_24 →
    auxDef_7165 fun g => min (c g) (1 / 2)

def expSumDef_7 (g : ℕ) (c : ℝ) : ℝ :=
  ∑' m : Fin g → ℤ, (∑ i, (m i : ℝ) ^ 2) *
    Real.exp (-(Real.pi * c ^ 2 / 2 * ∑ i, (m i : ℝ) ^ 2))

def expCardOptionDef (g : ℕ) (c : ℝ) : ℕ :=
  ⌊4 * g / c ^ 2 + 4 * (Fintype.card (Option (auxDef_8359 g)) + 1) *
    ((2 * g + 3) * (2 * Real.exp (Real.pi * c ^ 2 / 2) / (Real.pi * c ^ 2 / 2) ^ 2) *
      expSumDef_7 g c) + 1⌋₊ + 1

def matrixComplexDef_199 (M₁ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, M₁ g c ≤ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → matrixComplexSumDef_13 c τ →
      ∃ f : Frame g M, auxDef_8630 M τ f ≠ 0

def auxDef_7862 : Prop :=
  matrixComplexDef_199 expCardOptionDef

def matrixComplexDef_201 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∃ f : Frame g M, auxDef_8630 M τ f ≠ 0

def auxDef_12495 : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), matrixDetComplexDef_61 → auxDef_7165 c →
    matrixComplexDef_199 M₁ → matrixComplexDef_126 →
      matrixComplexDef_201 fun g => 2 * max (M₁ g (c g)) 1

def expSumDef_8 (g : ℕ) (c : ℝ) : ℝ :=
  ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * c ^ 2 / 4 * ∑ i, (n i : ℝ) ^ 2))

def auxDef_1986 (g : ℕ) (c : ℝ) : ℕ :=
  ⌊2 * expSumDef_8 g c / (Real.pi * c ^ 2 / 4)⌋₊ + 2

def matrixComplexNormDef_16 (M₁ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ M : ℕ, M₁ g c ≤ M → ∃ C δ : ℝ, 0 < δ ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → matrixComplexSumDef_13 c τ →
      (∃ c' : aux_sym_10374 g M, δ ≤ ‖matrixComplexDef_138 M τ c'‖) ∧
      (∀ c' : aux_sym_10374 g M, ‖matrixComplexDef_138 M τ c'‖ ≤ C) ∧
      ∀ T : Finset (aux_sym_10374 g M), finsetDef_323 M T →
        ‖eval (aux_sym_5297 M τ) (mvpolyComplexFinsetDef_19 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

def auxDef_2429 : Prop :=
  matrixComplexNormDef_16 auxDef_1986

def finsetEvalDef_3 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ closure (matrixComplexDef_108 g M),
      (∃ T : Finset (aux_sym_10374 g M), finsetDef_323 M T ∧ eval x (mvpolyComplexFinsetDef_19 T) ≠ 0) →
        x ∈ matrixComplexDef_108 g M

def auxDef_700 : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), matrixDetComplexDef_61 → auxDef_7165 c →
    matrixDetComplexDef_55 → matrixComplexDistDef_4 → matrixComplexNormDef_16 M₁ →
      finsetEvalDef_3 fun g => 2 * max (M₁ g (c g)) 1

def complexFinsetEvalDef_6 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ zeroLocus ℂ (mvpolyIdealComplexDef_29 g M),
      (∃ T : Finset (aux_sym_10374 g M), finsetDef_323 M T ∧ eval x (mvpolyComplexFinsetDef_19 T) ≠ 0) →
        x ∈ matrixComplexDef_108 g M

def auxDef_7903 : Prop :=
  ∀ L₁ L₂ : ℕ → ℕ, auxDef_2945 → mvpolyComplexAevalDef_12 → matrixComplexDef_201 L₁ →
    matrixComplexDistDef_4 → finsetEvalDef_3 L₂ → mvpolyIdealComplexDef_19 →
      mvpolyIdealComplexDef_54 → mvpolyPolyComplexDef_28 → mvpolyFinrankIdealDef_4 →
        complexFinsetEvalDef_6 fun g => L₁ g * L₂ g

def finsetEvalDef_6 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ closure (matrixComplexDef_120 g M),
      (∃ T : Finset (aux_sym_10374 g M), finsetDef_323 M T ∧
        eval (fun c => x (Sum.inl c)) (mvpolyComplexFinsetDef_19 T) ≠ 0) → x ∈ matrixComplexDef_120 g M

def auxDef_11932 : Prop :=
  ∀ (c : ℕ → ℝ) (M₁ : ℕ → ℝ → ℕ), matrixDetComplexDef_61 → auxDef_7165 c →
    matrixDetComplexDef_53 → matrixComplexDistDef_4 → matrixComplexDistDef_3 → matrixComplexNormDef_16 M₁ →
      finsetEvalDef_6 fun g => 2 * (M₁ g (c g) + 1)

def complexFinsetEvalDef_2 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∀ x ∈ zeroLocus ℂ (mvpolyIdealComplexDef_25 g M),
      (∃ T : Finset (aux_sym_10374 g M), finsetDef_323 M T ∧
        eval (fun c => x (Sum.inl c)) (mvpolyComplexFinsetDef_19 T) ≠ 0) → x ∈ matrixComplexDef_120 g M

def auxDef_10444 : Prop :=
  ∀ L₁ L₂ : ℕ → ℕ, auxDef_11709 → mvpolyComplexAevalDef_16 →
    matrixComplexDef_201 L₁ → matrixComplexDistDef_4 → matrixComplexDistDef_3 →
      finsetEvalDef_6 L₂ → mvpolyIdealComplexDef_19 → mvpolyIdealComplexDef_54 →
        mvpolyPolyComplexDef_28 → mvpolyFinrankIdealDef_4 → complexFinsetEvalDef_2 fun g => L₁ g * L₂ g

def mvpolyComplexEvalDef_23 (L : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, 0 < M → L g ∣ M →
    ∃ h : MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ,
      (∃ τ, AuxNs1421 τ ∧ eval (aux_sym_2204 M τ) h ≠ 0) ∧
      ∀ x : aux_sym_10374 g M ⊕ Frame g M → ℂ,
        (∀ G : MvPolynomial (aux_sym_10374 g M ⊕ Frame g M) ℂ,
          (∀ τ, AuxNs1421 τ → eval (aux_sym_2204 M τ) G = 0) → eval x G = 0) →
        eval x h ≠ 0 → ∃ τ, AuxNs1421 τ ∧ ∃ s : ℂ,
          x = Sum.elim (fun c => s * matrixComplexDef_138 M τ c)
            (fun f => s ^ auxDef_4242 g * auxDef_8630 M τ f)

def auxDef_9460 : Prop :=
  ∀ L : ℕ → ℕ, complexFinsetEvalDef_2 L → matrixComplexFinsetDef →
    mvpolyComplexEvalDef_23 fun g => 4 * L g

def matrixComplexExpDef_7 (K : ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    matrixComplexSumDef_13 c τ → ∀ κ : ℝ, K g c ≤ κ → ∀ ρ : Fin g → ℝ, (∀ j, |ρ j| ≤ 1 / (2 * κ)) →
      Summable (fun d : Fin g → ℤ => Real.exp (-(Real.pi * κ *
        ((fun j => (d j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d j : ℝ) + ρ j)))) ∧
      2 * ∑' d : {d : Fin g → ℤ // d ≠ 0}, Real.exp (-(Real.pi * κ *
        ((fun j => (d.1 j : ℝ) + ρ j) ⬝ᵥ τ.map Complex.im *ᵥ fun j => (d.1 j : ℝ) + ρ j))) <
        Real.exp (-(Real.pi * κ * (ρ ⬝ᵥ τ.map Complex.im *ᵥ ρ)))

def auxDef_11661 (g : ℕ) (c : ℝ) : ℝ :=
  (2 * g + 1) / c ^ 2

def auxDef_8321 : Prop :=
  matrixComplexExpDef_7 auxDef_11661

def matrixComplexDef_141 (N₀ : ℕ → ℝ → ℕ) : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → ∀ a b : ℕ, N₀ g c ≤ a → N₀ g c ≤ b →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → matrixComplexSumDef_13 c τ →
      ∀ F : (Fin g → ℂ) → ℂ, matrixComplexDerivDef_6 (a + b) τ F → F ∈ aux_decl_924 a b τ

def auxDef_2814 : Prop :=
  ∀ K : ℕ → ℝ → ℝ, matrixComplexDef_158 → matrixSubmoduleComplexDef_6 → matrixComplexSumDef_20 →
    matrixComplexExpDef_7 K → matrixComplexDef_141 fun g c => ⌈2 * K g c⌉₊ + 1

def matrixComplexDef_57 (N₀ : ℕ → ℕ) : Prop :=
  ∀ g a b : ℕ, N₀ g ≤ a → N₀ g ≤ b → ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ F : (Fin g → ℂ) → ℂ, matrixComplexDerivDef_6 (a + b) τ F → F ∈ aux_decl_924 a b τ

def auxDef_7065 : Prop :=
  ∀ (c : ℕ → ℝ) (N₀ : ℕ → ℝ → ℕ), matrixDetComplexDef_61 → auxDef_7165 c →
    matrixComplexDef_141 N₀ → matrixDetComplexDef_49 →
      matrixComplexDef_57 fun g => max (N₀ g (c g)) 1

end aux_sym_5167.aux_sym_6953.AuxNs6654
