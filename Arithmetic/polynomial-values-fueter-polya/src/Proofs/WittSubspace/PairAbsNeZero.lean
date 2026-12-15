module
public import Proofs.CoreArithmetic.CoreArithmeticNs2110NcardAbsNe
public import Proofs.WittSubspace.WittSubspaceNs1002Tangent2
public import Mathlib.NumberTheory.Divisors

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.Pair
open Arithmetic2.TorusFourierNs28.WittSubspaceNs1002 MvPolynomial

def IsAbsNeZeroPred24 (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    coreArithmeticDef_812 (coreArithmeticDef_130 y) ≤ coreArithmeticDef_812 e ∧ coreArithmeticDef_812 (coreArithmeticDef_130 (z - y)) ≤ coreArithmeticDef_812 e}

def wittSubspaceDef_630 (e Y : Fin 4 → ℤ) : ℤ := Finset.univ.gcd fun p : Fin 4 × Fin 4 => e p.1 * Y p.2 - e p.2 * Y p.1

def coreArithmeticDef_444 (ε : ℝ) : ℝ := (1 + 2 / ε) ^ (2 : ℝ) ^ (1 / ε)

def CombinatoricsGraphNs954 : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 0 < N → (N.divisors.card : ℝ) ≤ coreArithmeticDef_444 ε * (N : ℝ) ^ ε

def ArtinGaloisNs58 : Prop := ∀ e Y : Fin 4 → ℤ, coreArithmeticDef_150 e = 1 → e ⬝ᵥ Y = 0 → Y ≠ 0 →
  0 < wittSubspaceDef_630 e Y ∧ ∃ (s : ℤ) (y₁ : Fin 4 → ℤ), Y = s • e + wittSubspaceDef_630 e Y • y₁ ∧ |s| ≤ wittSubspaceDef_630 e Y ∧
    ∀ j, |y₁ j| ≤ |Y j| + |e j|

def IsWittSubspaceLtPred48 : Prop := ∀ e z y : Fin 4 → ℤ, coreArithmeticDef_150 e = 1 → y ∈ IsAbsNeZeroPred24 e z →
  0 < wittSubspaceDef_630 e (z - (2 : ℤ) • y) ∧ wittSubspaceDef_630 e (z - (2 : ℤ) • y) ∣ coreArithmeticDef_812 z

def IsWittSubspaceExistsPred14 : Prop := ∀ (e Y u v : Fin 4 → ℤ) (g : ℤ), e ⬝ᵥ Y = 0 → e ⬝ᵥ u = 0 → e ⬝ᵥ v = 0 → Y ⬝ᵥ u = 0 →
  Y ⬝ᵥ v = 0 → (∃ i j, u i * v j ≠ u j * v i) → (∀ i j, wittSubspaceDef_630 e Y * g ∣ 4 * (u i * v j - u j * v i)) →
    g ^ 2 * coreArithmeticDef_812 e * coreArithmeticDef_812 Y ≤ 16 * (coreArithmeticDef_812 u * coreArithmeticDef_812 v - (u ⬝ᵥ v) ^ 2)

def IsPadicValPrimeNeZeroPred : Prop := ∀ (e e' w₁ w₂ v₁ v₂ : Fin 4 → ℤ) (g c α₁ α₂ β₁ β₂ : ℤ), coreArithmeticDef_150 e = 1 → g ≠ 0 →
  (∀ q : ℕ, q.Prime → (q : ℤ) ∣ c → (α₁ = 0 ∨ padicValInt q g ≤ padicValInt q α₁) ∧
    (α₂ = 0 ∨ padicValInt q g ≤ padicValInt q α₂)) →
  (2 : ℤ) • (α₁ • e' + g • w₁) = β₁ • e + c • v₁ → (2 : ℤ) • (α₂ • e' + g • w₂) = β₂ • e + c • v₂ →
    ∀ i j, c * g ∣ 4 * ((α₁ * e' i + g * w₁ i) * (α₂ * e' j + g * w₂ j) -
      (α₁ * e' j + g * w₁ j) * (α₂ * e' i + g * w₂ i))

def IsSchemesCurvesExistsPred118 : Prop := ∀ (B : ℕ) (δ : ℝ), 0 < δ → 1 ≤ B → ∃ (N : ℕ) (cell : (Fin 4 → ℤ) → Fin N),
  (N : ℝ) ≤ (Real.logb 2 B + 2) * (8 * Real.exp (δ * Real.log B) + 2) ^ 4 ∧ ∀ y y' : Fin 4 → ℤ, y ≠ 0 → y' ≠ 0 →
    coreArithmeticDef_812 y ≤ B → coreArithmeticDef_812 y' ≤ B → cell y = cell y' →
      ∀ j, ((y j - y' j : ℤ) : ℝ) ^ 2 * Real.exp (2 * δ * Real.log B) ≤ coreArithmeticDef_812 y

def IsMvpolyPolyNcardExistsPred4 : Prop := ∀ D : ℕ, ∀ ε > (0 : ℝ), ∃ K : ℝ, ∀ (e z : Fin 4 → ℤ) (j₁ j₂ m : Fin 4)
  (G : MvPolynomial (Fin 2) ℚ), z ≠ 0 → e m ≠ 0 → j₁ ≠ j₂ → m ≠ j₁ → m ≠ j₂ → G ≠ 0 → G.totalDegree ≤ D →
    ({y : Fin 4 → ℤ | e ⬝ᵥ y = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧ eval ![(y j₁ : ℚ), y j₂] G = 0}.ncard : ℝ) ≤
      K * (coreArithmeticDef_812 z : ℝ) ^ ε

def IsLogExpCardExistsPred2 : Prop := ∀ δ > (0 : ℝ), ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ (e z : Fin 4 → ℤ) (c : ℤ) (S : Finset (Fin 4 → ℤ)),
  coreArithmeticDef_150 e = 1 → coreArithmeticDef_812 e ≤ B → coreArithmeticDef_812 z ≤ B → (∀ y ∈ S, y ∈ IsAbsNeZeroPred24 e z ∧ wittSubspaceDef_630 e (z - (2 : ℤ) • y) = c) →
    (∀ y ∈ S, ∀ y' ∈ S, ∀ j, ((y j - y' j : ℤ) : ℝ) ^ 2 * Real.exp (2 * δ * Real.log B) ≤ coreArithmeticDef_812 y) →
      (S.card : ℝ) ≤ Real.exp (δ * Real.log B)

def IsWittSubspaceEqPred1384 : Prop := ArtinGaloisNs58 → IsWittSubspaceLtPred48
def IsWittSubspaceEqPred198 : Prop := IsMvpolyPolyExpExistsPred18 → IsMvpolyPolyNcardExistsPred4 → ArtinGaloisNs58 → IsWittSubspaceExistsPred14 → IsPadicValPrimeNeZeroPred → IsLogExpCardExistsPred2
def IsWittSubspaceExistsPred262 : Prop := IsSchemesCurvesExistsPred118 → CombinatoricsGraphNs954 → IsWittSubspaceLtPred48 → IsLogExpCardExistsPred2 → ∃ C : ℝ → ℝ, CoreArithmeticNs2110.IsNcardAbsNeZeroPred C

theorem witt_subspace_prop_lem_558 (frames : IsMvpolyPolyExpExistsPred18) (core_arithmetic_eq_lem_7248 : IsMvpolyPolyNcardExistsPred4) (divisors : CombinatoricsGraphNs954)
    (decomposition : ArtinGaloisNs58) (wedge : IsWittSubspaceExistsPred14) (h_step_hyp_45264 : IsPadicValPrimeNeZeroPred) (cells : IsSchemesCurvesExistsPred118)
    (content : IsWittSubspaceEqPred1384) (IsSumExistsPred118 : IsWittSubspaceEqPred198) (pair : IsWittSubspaceExistsPred262) : ∃ C : ℝ → ℝ, CoreArithmeticNs2110.IsNcardAbsNeZeroPred C :=
  pair cells divisors (content decomposition) (IsSumExistsPred118 frames core_arithmetic_eq_lem_7248 decomposition wedge h_step_hyp_45264)

end Arithmetic2.TorusFourierNs28.Pair
