module
public import Proofs.AbelianHeights.Siegel

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}

def sumMatrixDef_4 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, let w : Fin g → ℂ := fun j => n j + (u j : ℂ) / a
    exp (Real.pi * I * a * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * a * (w ⬝ᵥ z))

def matrixDef_858 (m : Fin g → ℤ) : Fin g → ℂ := fun j => (m j : ℂ)

def IsDiffSubmoduleMatrixEqPred (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ (m : Fin g → ℤ) (z : Fin g → ℂ),
    f (z + matrixDef_858 m) = f z ∧
      f (z + τ *ᵥ matrixDef_858 m) =
        exp (-(Real.pi * I * a * (matrixDef_858 m ⬝ᵥ τ *ᵥ matrixDef_858 m)) -
          2 * Real.pi * I * a * (matrixDef_858 m ⬝ᵥ z)) * f z

def IsSubmoduleMatrixAbsExistsPred6 (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : Submodule ℂ ((Fin g → ℂ) → ℂ) :=
  Submodule.span ℂ {F | ∃ f h, IsDiffSubmoduleMatrixEqPred a τ f ∧ IsDiffSubmoduleMatrixEqPred b τ h ∧ F = f * h}

def matrixDef_368 (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u v d : Fin g → ℤ) : ℂ :=
  let w : Fin g → ℂ := fun j => d j + (u j : ℂ) / a - (v j : ℂ) / b
  exp (Real.pi * I * ((a * b : ℕ) : ℂ) / ((a + b : ℕ) : ℂ) * (w ⬝ᵥ τ *ᵥ w))

def matrixMatrixDef_42 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * τ + γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)

def matrixMatrixDef_46 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ + γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)

def matrixMatrixDef_50 (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  matrixMatrixDef_42 γ τ * (matrixMatrixDef_46 γ τ)⁻¹

def IsMatrixAbsSumLePred (c : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  (∀ i, c ≤ (τ i i).im) ∧ (∀ i j, c * |(τ i j).im| ≤ min (τ i i).im (τ j j).im) ∧
    (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m) ∧
      ∀ i j, |(τ i j).re| ≤ 1 / 2

def matrixSumMatrixDef_22 (τ : Matrix (Fin g) (Fin g) ℂ) (t : matrixDef_580 g → ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  τ + ∑ p, t p • matrixDef_632 p

def matrixDef_484 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : CoreArithmeticNs3768 g M → ℂ :=
  fun c => matrixDef_668 M τ c

def IsMvpolyPolyIdealExistsPred106 (g M : ℕ) : Set (CoreArithmeticNs3768 g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧ ∃ s : ℂ, x = s • matrixDef_484 M τ}

def mvpolyPolyIdealDef_102 (g M : ℕ) : Ideal (MvPolynomial (CoreArithmeticNs3768 g M) ℂ) :=
  vanishingIdeal ℂ (IsMvpolyPolyIdealExistsPred106 g M)

def IsPolynomialRingsDvdPred2 (M : ℕ) (c : CoreArithmeticNs3768 g M) : Prop :=
  ∀ j, M ∣ 4 * (c.1 j : ℕ) ∧ M ∣ 4 * (c.2 j : ℕ)

def polynomialRingsDef_768 (M : ℕ) (c : CoreArithmeticNs3768 g M) : (Fin g → ℕ) × (Fin g → ℕ) :=
  (fun j => 4 * (c.1 j : ℕ) / M % 2, fun j => 4 * (c.2 j : ℕ) / M % 2)

def IsMvpolyPolyAbsLtPred (M : ℕ) (T : Finset (CoreArithmeticNs3768 g M)) : Prop :=
  (∀ c ∈ T, IsPolynomialRingsDvdPred2 M c) ∧
    Set.BijOn (polynomialRingsDef_768 M) (T : Set (CoreArithmeticNs3768 g M)) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2}

def mvpolyPolyProdDef_52 {M : ℕ} (T : Finset (CoreArithmeticNs3768 g M)) : MvPolynomial (CoreArithmeticNs3768 g M) ℂ :=
  ∏ c ∈ T, X c

def mvpolyPolyMvpolyDef_266 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ) (y : ℂ) : ℂ :=
  (F.map (MvPolynomial.eval s)).eval y

structure PolynomialRingsNs2284 (ι : Type) (d : ℕ) where
  coord : Fin d → MvPolynomial ι ℂ
  sep : MvPolynomial ι ℂ
  eqn : Polynomial (MvPolynomial (Fin d) ℂ)
  matrix_linear_eq_lem_10600 : MvPolynomial (Fin d) ℂ
  coreArithmeticDef_472 : ι → Polynomial (MvPolynomial (Fin d) ℂ)

namespace PolynomialRingsNs2284

variable {ι : Type} {d : ℕ} (𝒢 : PolynomialRingsNs2284 ι d)

def combinatorics_graph_eq_of_finrank_lem (x : ι → ℂ) : Fin d → ℂ := fun j => eval x (𝒢.coord j)

def IsPresentation (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) : Prop :=
  𝒢.eqn.Monic ∧ Irreducible 𝒢.eqn ∧ 𝒢.matrix_linear_eq_lem_10600 ≠ 0 ∧
    (∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval 𝒢.coord R ∉ P) ∧
    (∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, mvpolyPolyMvpolyDef_266 E (𝒢.combinatorics_graph_eq_of_finrank_lem x) (x i) = 0) ∧
    (∀ x ∈ zeroLocus ℂ P, mvpolyPolyMvpolyDef_266 𝒢.eqn (𝒢.combinatorics_graph_eq_of_finrank_lem x) (eval x 𝒢.sep) = 0) ∧
    (∀ x ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 → eval x h ≠ 0 ∧
      ∀ i, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 * x i = mvpolyPolyMvpolyDef_266 (𝒢.coreArithmeticDef_472 i) (𝒢.combinatorics_graph_eq_of_finrank_lem x) (eval x 𝒢.sep)) ∧
    (∀ (s : Fin d → ℂ) (y : ℂ), eval s 𝒢.matrix_linear_eq_lem_10600 ≠ 0 → mvpolyPolyMvpolyDef_266 𝒢.eqn s y = 0 →
      ∃ x ∈ zeroLocus ℂ P, 𝒢.combinatorics_graph_eq_of_finrank_lem x = s ∧ eval x 𝒢.sep = y) ∧
    ∀ s : Fin d → ℂ, eval s 𝒢.matrix_linear_eq_lem_10600 ≠ 0 → (𝒢.eqn.map (MvPolynomial.eval s)).Separable

end PolynomialRingsNs2284

end Arithmetic2.AbelianHeights
