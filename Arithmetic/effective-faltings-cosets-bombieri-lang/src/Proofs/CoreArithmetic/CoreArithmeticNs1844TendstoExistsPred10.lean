module
public import Proofs.CoreArithmetic.CoreArithmeticNs1844ProdExistsPred20

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844

open AbcStatement Corollaries Filter Topology

def IsTendstoExistsPred10 : Prop := ∀ A : ℝ, 0 < A → ∃ L : ℝ, Tendsto (sumDef_616 A) atTop (𝓝 L)

noncomputable def IsAbsLePred136 (m : ℕ) : ℕ := sInf {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)}

def CoreArithmeticNs3524 : Prop :=
  ∀ m g : ℕ, 1 ≤ g →
    (IsAbsLePred136 m = g ↔ Squarefree (m + g) ∧ ∀ i : ℕ, 1 ≤ i → i < g → ¬ Squarefree (m + i))

def CoreArithmeticNs3370 : Prop :=
  ∀ (A : ℝ) (N : ℕ),
    sumDef_616 A N = (∑ m ∈ Finset.Icc 1 N with Squarefree m, (IsAbsLePred136 m : ℝ) ^ A) / N

def CoreArithmeticNs1204 : Prop :=
  ∀ y t : ℕ, 1 ≤ t → (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (y + i)) →
    (t : ℝ) ≤ 7 * ({i : ℕ | 1 ≤ i ∧ i ≤ t ∧ ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ y + i}.ncard : ℝ)

def CoreArithmeticNs3572 : Prop :=
  ∀ M q : ℕ, 0 < M → Squarefree q → q ^ 2 ∣ M → q * naturalRadical M ≤ M

def IsCoreArithmeticLePred506 : Prop :=
  ∀ m t : ℕ, 1 ≤ m → (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) → t < m

def CombinatoricsGraphNs886 : Prop :=
  ∀ (J t : ℕ) (S : Finset ℕ), 1 ≤ J → J ^ 2 ≤ t → (∀ i ∈ S, 1 ≤ i ∧ i ≤ t) → (t : ℝ) ≤ 7 * S.card →
    ∃ b : ℕ, b + J ≤ t ∧ (J : ℝ) / 7 - 1 ≤ ((S.filter (fun i => b < i ∧ i ≤ b + J)).card : ℝ)

def IsCardProdExistsPred4 : Prop :=
  ∀ (s : Finset ℕ) (k : ℕ), 4 * k ≤ s.card → (∀ p ∈ s, 1 ≤ p) →
    ∃ u ⊆ s, u.card = k ∧ (∏ p ∈ u, p) ^ 4 ≤ ∏ p ∈ s, p

def IsPrimeInjProdExistsPred2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ x₀ t₀ : ℕ, ∀ x t m : ℕ, x₀ ≤ x → t₀ ≤ t → x ≤ m → m ≤ 2 * x →
    (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) →
      ∃ (n : ℕ) (a p : Fin k → ℕ), m < n ∧ n ≤ m + t ∧ (∀ j, a j < 60 * k) ∧
        (∀ j, (p j).Prime) ∧ Function.Injective p ∧ (∀ j, t < 10 * p j) ∧
        ∏ j, p j ^ 2 ≤ x ∧ ∀ j, p j ^ 2 ∣ n + a j

def CombinatoricsGraphNs1008 : Prop :=
  CoreArithmeticNs1204 → CoreArithmeticNs3572 → IsProdExistsPred24 → CombinatoricsGraphNs886 →
    IsCardProdExistsPred4 → IsPrimeInjProdExistsPred2

def IsPrimeInjNcardLePred : Prop :=
  ∀ (k : ℕ) (p a : Fin k → ℕ) (x L : ℕ), (∀ i, (p i).Prime) → Function.Injective p →
    ({n : ℕ | x ≤ n ∧ n ≤ x + L ∧ ∀ i, p i ^ 2 ∣ n + a i}.ncard : ℝ) ≤
      (L + 1) / ((∏ i, p i ^ 2 : ℕ) : ℝ) + 1

def CoreArithmeticNs1774 : Prop :=
  ∀ y : ℝ, 1 ≤ y → ∀ T : Finset ℕ, (∀ m ∈ T, y < m) → ∑ m ∈ T, 1 / (m : ℝ) ^ 2 ≤ 2 / y

def IsNcardAbsExistsPred36 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∃ x₀ : ℕ, ∀ x t : ℕ, x₀ ≤ x → 1 ≤ t →
    ({m : ℕ | x ≤ m ∧ m ≤ 2 * x ∧ Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      C * x / (t : ℝ) ^ k

def CombinatoricsGraphNs732 : Prop :=
  IsPrimeInjProdExistsPred2 → IsCoreArithmeticLePred506 → IsPrimeInjNcardLePred → CoreArithmeticNs1774 → IsNcardAbsExistsPred36

def IsNcardAbsExistsPred : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, ∃ x₀ : ℕ, 1 ≤ x₀ ∧ ∀ N t : ℕ, 1 ≤ t →
    ({m : ℕ | x₀ ≤ m ∧ m ≤ N ∧ Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard : ℝ) ≤
      C * N / (t : ℝ) ^ k

def CoreArithmeticNs2562 : Prop := IsNcardAbsExistsPred36 → IsNcardAbsExistsPred

def IsTendstoNcardAbsIffPred : Prop :=
  ∀ (P : ℕ → Prop) (q : ℕ), 0 < q → (∀ m, P (m + q) ↔ P m) →
    Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard : ℝ) / N) atTop
      (𝓝 (({m : ℕ | m < q ∧ P m}.ncard : ℝ) / q))

def IsTendstoNcardAbsIffPred2 : Prop :=
  ∀ P : ℕ → Prop, (∀ η : ℝ, 0 < η → ∃ (Q : ℕ → Prop) (δ : ℝ),
      Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m}.ncard : ℝ) / N) atTop (𝓝 δ) ∧
      ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ¬ (P m ↔ Q m)}.ncard : ℝ) ≤ η * N) →
    ∃ L : ℝ, Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard : ℝ) / N) atTop (𝓝 L)

def CoreArithmeticNs2036 : Prop :=
  ∀ z g N : ℕ, 1 ≤ z →
    ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i}.ncard : ℝ) ≤
      (g + 1) * ((N : ℝ) / z + Real.sqrt (N + g))

def IsTendstoNcardAbsExistsPred : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ δ : ℝ,
    Tendsto (fun N : ℕ => ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ IsAbsLePred136 m = g}.ncard : ℝ) / N) atTop (𝓝 δ)

def CoreArithmeticNs2894 : Prop :=
  CoreArithmeticNs3524 → IsTendstoNcardAbsIffPred → IsTendstoNcardAbsIffPred2 → CoreArithmeticNs2036 → IsTendstoNcardAbsExistsPred

def IsCoreArithmeticEqPred690 : Prop :=
  CoreArithmeticNs3370 → CoreArithmeticNs3524 → IsNcardAbsExistsPred → IsTendstoNcardAbsExistsPred → IsTendstoExistsPred10

end Arithmetic2.CoreArithmeticNs1844
