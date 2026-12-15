module
public import Proofs.PolynomialRings.AbelianHeightsMatrix232
public import Proofs.WittSubspace.AbelianHeightsWittSubspace512
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyIdealPart5

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

def matrixDef_34 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂ) :
    CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ :=
  Sum.elim (s • matrixDef_484 M τ) (t • fun c => matrixDef_362 M τ z c)

open Classical in
def polynomialRingsDef_498 (M : ℕ) (I : Option (Fin g) → CoreArithmeticNs3768 g M)
    (x : CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ) : ℂ :=
  if h : ∃ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      Siegel p.1 ∧ x = matrixDef_34 M p.1 p.2.1 p.2.2.1 p.2.2.2 then
    h.choose.2.2.1 ^ 2 * h.choose.2.2.2 ^ (g + 1) *
      (matrixDef_878 M h.choose.1 h.choose.2.1 I / (2 * Real.pi * Complex.I) ^ g)
  else 0

def IsAbsExistsPred320 (g M : ℕ) : Set (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M → ℂ) :=
  {x | x ∈ zeroLocus ℂ (mvpolyPolyIdealDef_52 g M) ∧
    (∃ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T ∧
      eval (fun c => x (Sum.inl c)) (mvpolyPolyProdDef_52 T) ≠ 0) ∧ ∃ c, x (Sum.inr c) ≠ 0}

def IsMatrixExistsPred234 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (I : Option (Fin g) → CoreArithmeticNs3768 g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), Siegel τ₁ → Siegel τ₂ →
      matrixDef_34 M τ₁ z₁ s₁ t₁ = matrixDef_34 M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * matrixDef_878 M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * matrixDef_878 M τ₂ z₂ I

def IsContExistsPred18 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ I : Option (Fin g) → CoreArithmeticNs3768 g M,
      ContinuousOn (polynomialRingsDef_498 M I) (IsAbsExistsPred320 g M)

def IsMvpolyPolyMatrixExistsPred38 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel τ →
      (∃ c, matrixDef_362 M τ z₀ c ≠ 0) →
      ∃ (d : ℕ) (𝒢 : PolynomialRingsNs2284 (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) d)
        (h : MvPolynomial (CoreArithmeticNs3768 g M ⊕ CoreArithmeticNs3768 g M) ℂ),
        𝒢.IsPresentation (mvpolyPolyIdealDef_52 g M) h ∧
        (∀ x ∈ zeroLocus ℂ (mvpolyPolyIdealDef_52 g M), eval x h ≠ 0 → x ∈ IsAbsExistsPred320 g M) ∧
        eval (𝒢.combinatorics_graph_eq_of_finrank_lem (matrixDef_232 M τ z₀)) 𝒢.matrix_linear_eq_lem_10600 ≠ 0

def MvpolyPolyIdealStruct110 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PolynomialRingsNs2284 ι d), P.IsPrime → 𝒢.IsPresentation P h →
    ∀ (q : Polynomial (MvPolynomial ι ℂ)) (w : (ι → ℂ) → ℂ), q.Monic →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 →
        (q.map (MvPolynomial.eval x)).eval (w x) = 0) →
      ContinuousOn w {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0} →
      ∃ A B : MvPolynomial ι ℂ, B ∉ P ∧ ∀ x ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 →
        eval x B * w x = eval x A

def MvpolyPolyIdealStruct84 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PolynomialRingsNs2284 ι d), P.IsPrime → 𝒢.IsPresentation P h →
    ∀ (q : Polynomial (MvPolynomial ι ℂ)) (w : (ι → ℂ) → ℂ) (A B : MvPolynomial ι ℂ), q.Monic →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 →
        (q.map (MvPolynomial.eval x)).eval (w x) = 0) → B ∉ P →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 → eval x B * w x = eval x A) →
      ∃ (A' : MvPolynomial ι ℂ) (k : ℕ), ∀ x ∈ zeroLocus ℂ P, eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 →
        eval x B ≠ 0 → eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ^ k * w x = eval x A'

def MvpolyPolyIdealStruct40 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : PolynomialRingsNs2284 ι d) (B : MvPolynomial ι ℂ), P.IsPrime → 𝒢.IsPresentation P h → B ∉ P →
      zeroLocus ℂ P ⊆ closure {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) 𝒢.matrix_linear_eq_lem_10600 ≠ 0 ∧ eval x B ≠ 0}

def IsPrimeLtPred4 : Prop :=
  ∀ g M : ℕ, 0 < M → (mvpolyPolyIdealDef_52 g M).IsPrime

def IsPolynomialRingsExistsPred110 : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → IsMvpolyPolyMatrixExistsPred94 g M) →
    IsMatrixExistsPred234 → IsContExistsPred18 → IsMvpolyPolyMatrixExistsPred38 →
    MvpolyPolyIdealStruct110 → MvpolyPolyIdealStruct84 → IsPrimeLtPred4 → IsMatrixExistsPred126 →
    IsAnalyticMatrixEqPred → MvpolyPolyIdealStruct40 → IsMatrixExistsPred114 → IsMvpolyPolyMatrixExistsPred78

end Arithmetic2.AbelianHeights
