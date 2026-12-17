module
public import Proofs.NumberField.NumberFieldMatrixDet20

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex MvPolynomial

variable {g : ℕ}

def matrixComplexExpDef_11 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, let w : Fin g → ℂ := fun j => n j + (u j : ℂ) / a
    exp (Real.pi * I * a * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * a * (w ⬝ᵥ z))

def complexDef_594 (m : Fin g → ℤ) : Fin g → ℂ := fun j => (m j : ℂ)

def matrixComplexDerivDef_6 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ (m : Fin g → ℤ) (z : Fin g → ℂ),
    f (z + complexDef_594 m) = f z ∧
      f (z + τ *ᵥ complexDef_594 m) =
        exp (-(Real.pi * I * a * (complexDef_594 m ⬝ᵥ τ *ᵥ complexDef_594 m)) -
          2 * Real.pi * I * a * (complexDef_594 m ⬝ᵥ z)) * f z

def aux_decl_924 (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : Submodule ℂ ((Fin g → ℂ) → ℂ) :=
  Submodule.span ℂ {F | ∃ f h, matrixComplexDerivDef_6 a τ f ∧ matrixComplexDerivDef_6 b τ h ∧ F = f * h}

def matrixComplexExpDef_9 (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u v d : Fin g → ℤ) : ℂ :=
  let w : Fin g → ℂ := fun j => d j + (u j : ℂ) / a - (v j : ℂ) / b
  exp (Real.pi * I * ((a * b : ℕ) : ℂ) / ((a + b : ℕ) : ℂ) * (w ⬝ᵥ τ *ᵥ w))

def matrixComplexDef_17 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * τ + γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)

def matrixComplexDef_19 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ + γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)

def matrixComplexDef_22 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  matrixComplexDef_17 γ τ * (matrixComplexDef_19 γ τ)⁻¹

def matrixComplexSumDef_13 (c : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  (∀ i, c ≤ (τ i i).im) ∧ (∀ i j, c * |(τ i j).im| ≤ min (τ i i).im (τ j j).im) ∧
    (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m) ∧
      ∀ i j, |(τ i j).re| ≤ 1 / 2

def matrixComplexSumDef_16 (τ : Matrix (Fin g) (Fin g) ℂ) (t : auxDef_8359 g → ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  τ + ∑ p, t p • matrixComplexDef_129 p

def aux_sym_5297 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : aux_sym_10374 g M → ℂ :=
  fun c => matrixComplexDef_138 M τ c

def matrixComplexDef_108 (g M : ℕ) : Set (aux_sym_10374 g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ ∧ ∃ s : ℂ, x = s • aux_sym_5297 M τ}

def mvpolyIdealComplexDef_29 (g M : ℕ) : Ideal (MvPolynomial (aux_sym_10374 g M) ℂ) :=
  vanishingIdeal ℂ (matrixComplexDef_108 g M)

def auxDef_6642 (M : ℕ) (c : aux_sym_10374 g M) : Prop :=
  ∀ j, M ∣ 4 * (c.1 j : ℕ) ∧ M ∣ 4 * (c.2 j : ℕ)

def auxDef_8465 (M : ℕ) (c : aux_sym_10374 g M) : (Fin g → ℕ) × (Fin g → ℕ) :=
  (fun j => 4 * (c.1 j : ℕ) / M % 2, fun j => 4 * (c.2 j : ℕ) / M % 2)

def finsetDef_323 (M : ℕ) (T : Finset (aux_sym_10374 g M)) : Prop :=
  (∀ c ∈ T, auxDef_6642 M c) ∧
    Set.BijOn (auxDef_8465 M) (T : Set (aux_sym_10374 g M)) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2}

def mvpolyComplexFinsetDef_19 {M : ℕ} (T : Finset (aux_sym_10374 g M)) : MvPolynomial (aux_sym_10374 g M) ℂ :=
  ∏ c ∈ T, X c

def auxDef_8561 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ) (y : ℂ) : ℂ :=
  (F.map (MvPolynomial.eval s)).eval y

structure AuxNs6719 (ι : Type) (d : ℕ) where
  coord : Fin d → MvPolynomial ι ℂ
  sep : MvPolynomial ι ℂ
  eqn : Polynomial (MvPolynomial (Fin d) ℂ)
  aux_sym_8326 : MvPolynomial (Fin d) ℂ
  aux_sym_1845 : ι → Polynomial (MvPolynomial (Fin d) ℂ)

namespace AuxNs6719

variable {ι : Type} {d : ℕ} (𝒢 : AuxNs6719 ι d)

def aux_sym_313 (x : ι → ℂ) : Fin d → ℂ := fun j => eval x (𝒢.coord j)

def aux_decl_163 (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) : Prop :=
  𝒢.eqn.Monic ∧ Irreducible 𝒢.eqn ∧ 𝒢.aux_sym_8326 ≠ 0 ∧
    (∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval 𝒢.coord R ∉ P) ∧
    (∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, auxDef_8561 E (𝒢.aux_sym_313 x) (x i) = 0) ∧
    (∀ x ∈ zeroLocus ℂ P, auxDef_8561 𝒢.eqn (𝒢.aux_sym_313 x) (eval x 𝒢.sep) = 0) ∧
    (∀ x ∈ zeroLocus ℂ P, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 ≠ 0 → eval x h ≠ 0 ∧
      ∀ i, eval (𝒢.aux_sym_313 x) 𝒢.aux_sym_8326 * x i = auxDef_8561 (𝒢.aux_sym_1845 i) (𝒢.aux_sym_313 x) (eval x 𝒢.sep)) ∧
    (∀ (s : Fin d → ℂ) (y : ℂ), eval s 𝒢.aux_sym_8326 ≠ 0 → auxDef_8561 𝒢.eqn s y = 0 →
      ∃ x ∈ zeroLocus ℂ P, 𝒢.aux_sym_313 x = s ∧ eval x 𝒢.sep = y) ∧
    ∀ s : Fin d → ℂ, eval s 𝒢.aux_sym_8326 ≠ 0 → (𝒢.eqn.map (MvPolynomial.eval s)).Separable

end AuxNs6719

end aux_sym_5167.aux_sym_6953
