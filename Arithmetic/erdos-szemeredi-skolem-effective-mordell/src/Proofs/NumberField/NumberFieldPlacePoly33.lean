module
public import Proofs.NumberField.NumberFieldPolyMatrix17

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

def complexNormDef_2 : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℂ), complexNormDef_5 x → ∀ η : ℝ, 0 < η → ∀ M : ℕ,
    ∃ p : ℕ, M ≤ p ∧ 0 < p ∧ ∀ j, ‖x j ^ p - 1‖ < η

def complexDef_621 : Prop :=
  ∀ (n : ℕ) (e z : Fin n → ℂ), Function.Injective z → (∀ m, (complexSumDef_30 e z m).im = 0) →
    ∀ (R : ℝ) (m : ℕ), (complexNormFinsetDef_7 e z R m).im = 0

def numberFieldFinrankRingHomDef_36 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (τ : K →+* K),
    (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) → ∀ (a b : K) (h : ℕ), a ≠ 0 → b ≠ 0 →
    numberFieldDef_78 a ≤ h → numberFieldDef_78 b ≤ h → ‖σ a‖ < ‖σ b‖ →
    ‖σ a‖ ≤ (1 - 1 / (auxDef_3594 (Module.finrank ℚ K) h : ℝ)) * ‖σ b‖

def numberFieldFinrankDef_32 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), x ≠ 0 →
    numberFieldDef_78 x < 1 / (auxDef_8740 (Module.finrank ℚ K) : ℝ) → ∃ m : ℕ, 0 < m ∧ x ^ m = 1

def numberFieldPlaceFinrankDef_63 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (y : K), y ≠ 0 →
    2 * (Module.finrank ℚ K : ℝ) * numberFieldDef_78 y =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * |Real.log (w y)| + ∑ᶠ v : FinitePlace K, |Real.log (v y)|

def numberFieldFinrankRingHomDef_34 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    (∀ (ι : Type) (S : Finset ι) (x : ι → K),
      numberFieldDef_78 (∑ i ∈ S, x i) ≤ ∑ i ∈ S, numberFieldDef_78 (x i) + S.card * Real.log 2) ∧
    (∀ (ι : Type) (S : Finset ι) (x : ι → K),
      numberFieldDef_78 (∏ i ∈ S, x i) ≤ ∑ i ∈ S, numberFieldDef_78 (x i)) ∧
    (∀ x : K, 0 ≤ numberFieldDef_78 x) ∧
    (∀ z : ℤ, numberFieldDef_78 (z : K) ≤ Real.log (|(z : ℝ)| + 1)) ∧
    (∀ (τ : K →+* K) (x : K), numberFieldDef_78 (τ x) = numberFieldDef_78 x) ∧
    ∀ (σ : K →+* ℂ) (x : K), ‖σ x‖ ≤ Real.exp (Module.finrank ℚ K * numberFieldDef_78 x)

def submoduleComplexDef_24 : Prop :=
  ∀ (n : ℕ) (ν : Fin n → ℂ), complexNormDef_5 ν → ∀ (r β : ℕ) (b : Fin r → Fin n → ℤ),
    (∀ i j, |b i j| ≤ β) →
    (∀ c : Fin n → ℤ, complexProdDef_11 ν c = 1 ↔
      ∃ q : ℤ, q ≠ 0 ∧ q • c ∈ Submodule.span ℤ (Set.range b)) →
    ∃ (s : ℕ) (B : Fin n → Fin s → ℤ) (y : Fin s → ℂ), s ≤ n ∧ complexNormDef_5 y ∧
      (∀ j i, |B j i| ≤ auxDef_9929 n β) ∧ (∀ j, ν j = complexProdDef_11 y (B j)) ∧
      ∀ x : Fin s → ℂ, complexNormDef_5 x → ∀ c : Fin n → ℤ, complexProdDef_11 ν c = 1 →
        complexProdDef_11 (fun j => complexProdDef_11 x (B j)) c = 1

def complexNormDef_4 : Prop :=
  ∀ (n : ℕ) (ν z : Fin n → ℂ), complexNormDef_5 ν → complexNormDef_5 z →
    (∀ c : Fin n → ℤ, complexProdDef_11 ν c = 1 → complexProdDef_11 z c = 1) →
    ∀ k κ : ℕ, 0 < k → 0 < κ →
    (∀ c : Fin n → ℤ, (∀ j, |c j| ≤ auxDef_7292 n k) → complexProdDef_11 ν c ≠ 1 →
      1 / (κ : ℝ) ≤ ‖complexProdDef_11 ν c - 1‖) →
    ∀ N₀ : ℕ, ∃ q : ℕ, N₀ ≤ q ∧ q < N₀ + auxDef_12223 n k κ ∧
      ∀ j, ‖ν j ^ q - z j‖ < 1 / (k : ℝ)

def complexSumDef_72 : Prop :=
  ∀ (s m : ℕ) (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ),
    (∀ x, complexNormDef_5 x → (complexSumDef_74 c e x).im = 0) → ∀ (D : ℕ) (t : ℝ), 0 < t →
    ∃ x : Fin s → ℂ, complexNormDef_5 x ∧
      (∀ y, complexNormDef_5 y → (complexSumDef_74 c e x).re + t * complexSumDef_22 D x ≤
        (complexSumDef_74 c e y).re + t * complexSumDef_22 D y) ∧
      ∀ j, x j ^ (D : ℤ) - x j ^ (-(D : ℤ)) =
        -(1 / (t * D)) * ∑ i, (e i j : ℂ) * c i * complexProdDef_11 x (e i)

def numberFieldPolyFinrankDef_42 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (p : Polynomial K) (h : ℕ), p ≠ 0 →
    (∀ i, numberFieldDef_78 (p.coeff i) ≤ h) → ∀ y : ℂ, y ≠ 0 → (p.map σ).eval y = 0 →
    1 / (((p.natDegree : ℝ) + 1) * 3 ^ (2 * Module.finrank ℚ K * h)) ≤ ‖y‖

end aux_sym_5167.AuxNs191.AuxNs380
