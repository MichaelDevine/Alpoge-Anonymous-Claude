import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ArtinGaloisNs1088

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (PolynomialRingsNs272 : Set A → Prop)

def Closed2 (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {p ∈ X | ∀ f ∈ T, f p = 0}
def Subvariety (W : Set A) : Prop :=
  Closed2 X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, Closed2 X 𝓕 Y → Closed2 X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def chains_2 (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, Subvariety X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (chains_2 X 𝓕 W)
def defect (W : Set A) : ℤ := (sInf {n | ∃ S, PolynomialRingsNs272 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def Optimal (V W : Set A) : Prop := Subvariety X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', Subvariety X 𝓕 W' → W ⊂ W' → W' ⊆ V → defect X 𝓕 PolynomialRingsNs272 W < defect X 𝓕 PolynomialRingsNs272 W'
def Atypical (S V W : Set A) : Prop :=
  ∃ T, PolynomialRingsNs272 T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def IsAbsEqPred30 : Prop := ∀ V, Subvariety X 𝓕 V → {W | Optimal X 𝓕 PolynomialRingsNs272 V W}.Finite
def AtypFinite : Prop :=
  ∀ S V, PolynomialRingsNs272 S → Subvariety X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical X 𝓕 PolynomialRingsNs272 S V Q) ∧ ∀ W, Atypical X 𝓕 PolynomialRingsNs272 S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def IsAbsExistsPred14 (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}
def ZilberPinkHolds (R : A → A → Prop) (N : ℕ) : Prop :=
  ((∀ p ∈ X, Subvariety X 𝓕 (IsAbsExistsPred14 R {p})) ∧ (∀ W, Closed2 X 𝓕 W → IsAbsExistsPred14 R W = W) ∧
    (∀ S, PolynomialRingsNs272 S → Subvariety X 𝓕 S) ∧ IsGreatest (chains_2 X 𝓕 X) N ∧
    ∀ W, Subvariety X 𝓕 W → ∃ S, IsLeast {S | PolynomialRingsNs272 S ∧ W ⊆ S} S) ∧
  IsAbsEqPred30 X 𝓕 PolynomialRingsNs272 ∧ AtypFinite X 𝓕 PolynomialRingsNs272
end

def complexAnalyticDef_42 (t : ℂ) : ℂ := exp (2 * Real.pi * I * t)
variable {g n r : ℕ}

abbrev matrixLinearDef_306 (g n : ℕ) := ArtinGaloisNs1088 g × (Fin g → ℂ) × (Fin n → ℂ)
def convex_measure_eq_lem (g n : ℕ) : Set (matrixLinearDef_306 g n) := {p | p.1 ∈ absDef_314 g ∧ ∀ j, p.2.2 j ≠ 0}
def convex_measure_exists_lem_240 (τ : ArtinGaloisNs1088 g) (v : Fin g ⊕ Fin g → ℝ) : Fin g → ℂ := fromCols (1 : ArtinGaloisNs1088 g) (-τ) *ᵥ fun i => (v i : ℂ)
def matrixLinearDef_470 (γ : AbelianHeightsNs14 g ℤ) (τ : ArtinGaloisNs1088 g) (z : Fin g → ℂ) : Fin g → ℂ := ((den γ τ)⁻¹)ᵀ *ᵥ z
def IsMatrixLinearExistsPred542 (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (p q : matrixLinearDef_306 g n) : Prop :=
  ∃ γ ∈ Γ, ∃ l : Fin g ⊕ Fin g → ℤ,
    q = (arithmeticAction γ.1 p.1, matrixLinearDef_470 γ.1 p.1 (p.2.1 + convex_measure_exists_lem_240 p.1 fun i => (l i : ℝ)), p.2.2)

structure DiffOnDiffStruct2 (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (k m : ℕ) (f : ArtinGaloisNs1088 g → (Fin g → ℂ) → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
    {p | Matrix.of p.1 ∈ absDef_314 g}
  inv : ∀ γ ∈ Γ, ∀ τ ∈ absDef_314 g, ∀ z, f (arithmeticAction γ.1 τ) (matrixLinearDef_470 γ.1 τ z) = (den γ.1 τ).det ^ k *
    complexAnalyticDef_42 (m * (z ⬝ᵥ ((den γ.1 τ)⁻¹ * (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) *ᵥ z)) * f τ z
  coeffAbsSumDef : ∀ τ ∈ absDef_314 g, ∀ z, ∀ a b : Fin g → ℤ,
    f τ (z + τ *ᵥ (fun i => (a i : ℂ)) + fun i => (b i : ℂ)) =
      complexAnalyticDef_42 (-(m * ((fun i => (a i : ℂ)) ⬝ᵥ (τ *ᵥ (fun i => (a i : ℂ)) + (2 : ℂ) • z)))) * f τ z
  bdd : ∀ (γ : IsMultiplicativeSpectrumPoint g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ absDef_314 g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ∀ z : Fin g → ℂ,
      ‖f (arithmeticAction γ.1 τ) z‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k * Real.exp (2 * Real.pi * m *
        ((fun i => (z i).im) ⬝ᵥ ((arithmeticAction γ.1 τ).map im)⁻¹ *ᵥ fun i => (z i).im))

def IsSubmoduleAbsSumExistsPred2 (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (n : ℕ) : Set (matrixLinearDef_306 g n → ℂ) :=
  {F | ∃ (k m : ℕ) (s : Finset (Fin n → ℕ)) (f : (Fin n → ℕ) → ArtinGaloisNs1088 g → (Fin g → ℂ) → ℂ),
    (∀ α ∈ s, DiffOnDiffStruct2 Γ k m (f α)) ∧ F = fun p => ∑ α ∈ s, f α p.1 p.2.1 * ∏ j, p.2.2 j ^ α j}

def submoduleDef_192 (K : Type) [Field K] {ι : Type} (B : Set (ι → ℚ)) : Submodule K (ι → K) :=
  Submodule.span K ((fun b i => (b i : K)) '' B)

def IsSubmoduleAbsExistsPred4 (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)) (S : Set (matrixLinearDef_306 g n)) : Prop :=
  ∃ (𝔥 : LieSubalgebra ℚ (AbelianHeightsNs14 g ℚ)) (B : Submodule ℚ (Fin g ⊕ Fin g → ℚ)) (v₀ : Fin g ⊕ Fin g → ℚ)
    (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ), (IsAbsExistsPred6 𝔥).Nonempty ∧ (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧
      S = IsAbsExistsPred14 (IsMatrixLinearExistsPred542 Γ) {p | p.1 ∈ IsAbsExistsPred6 𝔥 ∧
        (∃ v ∈ submoduleDef_192 ℝ (B : Set (Fin g ⊕ Fin g → ℚ)), p.2.1 = convex_measure_exists_lem_240 p.1 fun i => (v₀ i : ℝ) + v i) ∧
        ∃ w ∈ submoduleDef_192 ℂ (L : Set (Fin n → ℚ)), p.2.2 = fun j => complexAnalyticDef_42 ((w₀ j : ℂ) + w j)}

def IsMatrixLinearEqPred374 : Prop :=
  ∀ (g n : ℕ) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)), CoreArithmeticNs122 Γ →
    ZilberPinkHolds (convex_measure_eq_lem g n) (IsSubmoduleAbsSumExistsPred2 Γ n) (IsSubmoduleAbsExistsPred4 Γ) (IsMatrixLinearExistsPred542 Γ) (g * (g + 1) / 2 + g + n)

def absDef_574 (g r : ℕ) : Set (ArtinGaloisNs1088 (g + r)) :=
  {T | T.IsSymm ∧ T.submatrix (Fin.castAdd r) (Fin.castAdd r) ∈ absDef_314 g}
def low (R : Type) [Zero R] [One R] (g : ℕ) (j : Fin r) : Fin (g + r) ⊕ Fin (g + r) → R :=
  Pi.single (.inl (Fin.natAdd g j)) 1
def MatrixLinearNs1276 (γ : IsMultiplicativeSpectrumPoint (g + r)) : Prop := ∀ j, γ.1 *ᵥ low ℤ g j = low ℤ g j
def IsMatrixCoeffMatrixEqZeroPred (g : ℕ) (S : ArtinGaloisNs1088 r) : ArtinGaloisNs1088 (g + r) := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)

structure MatrixStruct34 (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))) (k : ℕ) (μ : Matrix (Fin r) (Fin r) ℚ)
    (f : ArtinGaloisNs1088 (g + r) → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T))
    {T | Matrix.of T ∈ absDef_574 g r}
  inv : ∀ γ ∈ Γ, ∀ T ∈ absDef_574 g r, f (arithmeticAction γ.1 T) = (den γ.1 T).det ^ k * f T
  index : ∀ T ∈ absDef_574 g r, ∀ S : ArtinGaloisNs1088 r, S.IsSymm →
    f (T + IsMatrixCoeffMatrixEqZeroPred g S) = complexAnalyticDef_42 (μ.map (Rat.cast : ℚ → ℂ) * S).trace * f T
  bdd : ∀ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ → ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ T ∈ absDef_574 g r,
    (T.map im - c • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef →
      ‖f (arithmeticAction γ.1 T)‖ ≤ C * ‖(den γ.1 T).det‖ ^ k

def IsMatrixAbsSumExistsPred4 (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))) : Set (ArtinGaloisNs1088 (g + r) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Matrix (Fin r) (Fin r) ℚ)) (f : Matrix (Fin r) (Fin r) ℚ → ArtinGaloisNs1088 (g + r) → ℂ),
    (∀ μ ∈ s, MatrixStruct34 Γ k μ (f μ)) ∧ F = ∑ μ ∈ s, f μ}

def IsMatrixLinearEqPred1162 (T : ArtinGaloisNs1088 (g + r)) (J : AbelianHeightsNs14 (g + r) ℂ) : Prop :=
  J * fromRows T (1 : ArtinGaloisNs1088 (g + r)) = I • fromRows T (1 : ArtinGaloisNs1088 (g + r)) ∧
  (∀ i : Fin g, J *ᵥ star (fun a => fromRows T (1 : ArtinGaloisNs1088 (g + r)) a (Fin.castAdd r i)) =
    -I • star (fun a => fromRows T (1 : ArtinGaloisNs1088 (g + r)) a (Fin.castAdd r i))) ∧
  ∀ j, J *ᵥ low ℂ g j = -I • low ℂ g j

def IsSubmoduleAbsExistsPred22 (𝔥 : LieSubalgebra ℚ (AbelianHeightsNs14 (g + r) ℚ)) : Set (ArtinGaloisNs1088 (g + r)) :=
  {T ∈ absDef_574 g r | ∃ J ∈ Submodule.span ℂ ((fun A : AbelianHeightsNs14 (g + r) ℚ => A.map (Rat.cast : ℚ → ℂ)) ''
    (𝔥 : Set (AbelianHeightsNs14 (g + r) ℚ))), IsMatrixLinearEqPred1162 T J}

def IsMatrixLinearExistsPred106 (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))) (T T' : ArtinGaloisNs1088 (g + r)) : Prop := ∃ γ ∈ Γ, T' = arithmeticAction γ.1 T
def IsMatrixLinearExistsPred438 (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))) (S : Set (ArtinGaloisNs1088 (g + r))) : Prop :=
  ∃ 𝔥, (IsSubmoduleAbsExistsPred22 𝔥).Nonempty ∧ S = IsAbsExistsPred14 (IsMatrixLinearExistsPred106 Γ) (IsSubmoduleAbsExistsPred22 𝔥)
def IsMatrixLinearExistsPred32 (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))) : Prop :=
  (∀ γ ∈ Γ, MatrixLinearNs1276 γ) ∧ ∃ N : ℕ, 0 < N ∧ ∀ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

def IsMatrixLinearEqPred1270 : Prop :=
  ∀ (g r : ℕ) (Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))), IsMatrixLinearExistsPred32 Γ →
    ZilberPinkHolds (absDef_574 g r) (IsMatrixAbsSumExistsPred4 Γ) (IsMatrixLinearExistsPred438 Γ) (IsMatrixLinearExistsPred106 Γ) ((g + r) * (g + r + 1) / 2)

end OptimalSubvarieties
