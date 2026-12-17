module
public import Proofs.Complex.ComplexMod12
public import Proofs.MvPolynomial.MvpolyFinrankSubmodule16
public import Mathlib.NumberTheory.Divisors

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.Pair
open aux_sym_5167.AuxNs6785.MvpolyFinrankNs7 MvPolynomial

def auxDef_3427 (e z : Fin 4 → ℤ) : Set (Fin 4 → ℤ) :=
  {y | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
    aux_sym_3072 (aux_sym_497 y) ≤ aux_sym_3072 e ∧ aux_sym_3072 (aux_sym_497 (z - y)) ≤ aux_sym_3072 e}

def finsetDef_269 (e Y : Fin 4 → ℤ) : ℤ := Finset.univ.gcd fun p : Fin 4 × Fin 4 => e p.1 * Y p.2 - e p.2 * Y p.1

def auxDef_2057 (ε : ℝ) : ℝ := (1 + 2 / ε) ^ (2 : ℝ) ^ (1 / ε)

def AuxNs6130 : Prop := ∀ ε > (0 : ℝ), ∀ N : ℕ, 0 < N → (N.divisors.card : ℝ) ≤ auxDef_2057 ε * (N : ℝ) ^ ε

def AuxNs277 : Prop := ∀ e Y : Fin 4 → ℤ, aux_sym_552 e = 1 → e ⬝ᵥ Y = 0 → Y ≠ 0 →
  0 < finsetDef_269 e Y ∧ ∃ (s : ℤ) (y₁ : Fin 4 → ℤ), Y = s • e + finsetDef_269 e Y • y₁ ∧ |s| ≤ finsetDef_269 e Y ∧
    ∀ j, |y₁ j| ≤ |Y j| + |e j|

def auxDef_11716 : Prop := ∀ e z y : Fin 4 → ℤ, aux_sym_552 e = 1 → y ∈ auxDef_3427 e z →
  0 < finsetDef_269 e (z - (2 : ℤ) • y) ∧ finsetDef_269 e (z - (2 : ℤ) • y) ∣ aux_sym_3072 z

def auxDef_339 : Prop := ∀ (e Y u v : Fin 4 → ℤ) (g : ℤ), e ⬝ᵥ Y = 0 → e ⬝ᵥ u = 0 → e ⬝ᵥ v = 0 → Y ⬝ᵥ u = 0 →
  Y ⬝ᵥ v = 0 → (∃ i j, u i * v j ≠ u j * v i) → (∀ i j, finsetDef_269 e Y * g ∣ 4 * (u i * v j - u j * v i)) →
    g ^ 2 * aux_sym_3072 e * aux_sym_3072 Y ≤ 16 * (aux_sym_3072 u * aux_sym_3072 v - (u ⬝ᵥ v) ^ 2)

def primeDef_29 : Prop := ∀ (e e' w₁ w₂ v₁ v₂ : Fin 4 → ℤ) (g c α₁ α₂ β₁ β₂ : ℤ), aux_sym_552 e = 1 → g ≠ 0 →
  (∀ q : ℕ, q.Prime → (q : ℤ) ∣ c → (α₁ = 0 ∨ padicValInt q g ≤ padicValInt q α₁) ∧
    (α₂ = 0 ∨ padicValInt q g ≤ padicValInt q α₂)) →
  (2 : ℤ) • (α₁ • e' + g • w₁) = β₁ • e + c • v₁ → (2 : ℤ) • (α₂ • e' + g • w₂) = β₂ • e + c • v₂ →
    ∀ i j, c * g ∣ 4 * ((α₁ * e' i + g * w₁ i) * (α₂ * e' j + g * w₂ j) -
      (α₁ * e' j + g * w₁ j) * (α₂ * e' i + g * w₂ i))

def auxDef_9803 : Prop := ∀ (B : ℕ) (δ : ℝ), 0 < δ → 1 ≤ B → ∃ (N : ℕ) (cell : (Fin 4 → ℤ) → Fin N),
  (N : ℝ) ≤ (Real.logb 2 B + 2) * (8 * Real.exp (δ * Real.log B) + 2) ^ 4 ∧ ∀ y y' : Fin 4 → ℤ, y ≠ 0 → y' ≠ 0 →
    aux_sym_3072 y ≤ B → aux_sym_3072 y' ≤ B → cell y = cell y' →
      ∀ j, ((y j - y' j : ℤ) : ℝ) ^ 2 * Real.exp (2 * δ * Real.log B) ≤ aux_sym_3072 y

def mvpolyEvalDef_45 : Prop := ∀ D : ℕ, ∀ ε > (0 : ℝ), ∃ K : ℝ, ∀ (e z : Fin 4 → ℤ) (j₁ j₂ m : Fin 4)
  (G : MvPolynomial (Fin 2) ℚ), z ≠ 0 → e m ≠ 0 → j₁ ≠ j₂ → m ≠ j₁ → m ≠ j₂ → G ≠ 0 → G.totalDegree ≤ D →
    ({y : Fin 4 → ℤ | e ⬝ᵥ y = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧ eval ![(y j₁ : ℚ), y j₂] G = 0}.ncard : ℝ) ≤
      K * (aux_sym_3072 z : ℝ) ^ ε

def expLogFinsetDef_4 : Prop := ∀ δ > (0 : ℝ), ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ (e z : Fin 4 → ℤ) (c : ℤ) (S : Finset (Fin 4 → ℤ)),
  aux_sym_552 e = 1 → aux_sym_3072 e ≤ B → aux_sym_3072 z ≤ B → (∀ y ∈ S, y ∈ auxDef_3427 e z ∧ finsetDef_269 e (z - (2 : ℤ) • y) = c) →
    (∀ y ∈ S, ∀ y' ∈ S, ∀ j, ((y j - y' j : ℤ) : ℝ) ^ 2 * Real.exp (2 * δ * Real.log B) ≤ aux_sym_3072 y) →
      (S.card : ℝ) ≤ Real.exp (δ * Real.log B)

def auxDef_12426 : Prop := AuxNs277 → auxDef_11716
def auxDef_1884 : Prop := mvpolyExpFinsetDef_5 → mvpolyEvalDef_45 → AuxNs277 → auxDef_339 → primeDef_29 → expLogFinsetDef_4
def auxDef_11700 : Prop := auxDef_9803 → AuxNs6130 → auxDef_11716 → expLogFinsetDef_4 → ∃ C : ℝ → ℝ, aux_sym_5642.auxDef_4977 C

theorem aux_exists_lem_322 (frames : mvpolyExpFinsetDef_5) (aux_sym_3265 : mvpolyEvalDef_45) (divisors : AuxNs6130)
    (decomposition : AuxNs277) (wedge : auxDef_339) (h_step_39965 : primeDef_29) (cells : auxDef_9803)
    (content : auxDef_12426) (aux_sym_9164 : auxDef_1884) (pair : auxDef_11700) : ∃ C : ℝ → ℝ, aux_sym_5642.auxDef_4977 C :=
  pair cells divisors (content decomposition) (aux_sym_9164 frames aux_sym_3265 decomposition wedge h_step_39965)

end aux_sym_5167.AuxNs6785.Pair
