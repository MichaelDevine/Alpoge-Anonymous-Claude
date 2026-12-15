import Proofs.PolynomialRings.WittSubspaceNs908PolynomialRingsStruct44

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville MvPolynomial

def CardStruct148 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  Fintype.card (PolynomialRingsStruct44 ι φ s) ≤ polynomialRingsDef_150 k ∧ Fintype.card (PolynomialRingsStruct392 κ φ s) ≤ polynomialRingsDef_150 k ∧ Fintype.card φ ≤ polynomialRingsDef_150 k ∧ n ≤ polynomialRingsDef_150 k ∧ s ≤ polynomialRingsDef_150 k ∧
    k < polynomialRingsDef_150 k ∧ 1 ≤ k

def PolynomialRingsNs398 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (IsAbsExistsPred382 : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), 0 < J → ConstantTuple.IsMvpolyPolyPropPred182 s k IsAbsExistsPred382 J z ρ u g τ γ → M ≠ 0 → artinGaloisDef M ≤ k * J →
  (∀ l, 0 ≤ mvpolyPolyDef_390 (s := s) n k τ u l ∧ mvpolyPolyDef_390 (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, (∀ f, g j f ≤ polynomialRingsDef_150 k ∧ 0 < eval z (u j f) ∧ eval z (u j f) ∣ M' s z u M ∧
      artinGaloisDef (eval z (u j f)) ≤ (polynomialRingsDef_1130 k * J) / 4) ∧
    Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧ 0 ≤ polynomialRingsDef_592 k γ j ∧
    polynomialRingsDef_592 k γ j + 1 / (polynomialRingsDef_150 k : ℝ) ≤ ∑ f, g j f * (artinGaloisDef (eval z (u j f)) / (polynomialRingsDef_1130 k * J))) ∧
  M' s z u M ≠ 0 ∧ artinGaloisDef (M' s z u M) ≤ (polynomialRingsDef_150 k : ℝ) * (polynomialRingsDef_1130 k * J)

def MvpolyPolyPrimeStruct26 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (IsAbsExistsPred382 Q' : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J → Q' + 1 ≤ IsAbsExistsPred382 →
    ConstantTuple.IsMvpolyPolyPropPred182 s k IsAbsExistsPred382 J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (polynomialRingsDef_1130 k * J) ^ 10 →
  ∀ l : PolynomialRingsStruct44 ι φ s, e' n k q J τ z u l * Real.log q ≤ mvpolyPolyDef_390 n k τ u l * (polynomialRingsDef_1130 k * J) ∧
    Q' * (artinGaloisDef (y' n k q J z u l) - e' n k q J τ z u l * Real.log q) ≤ polynomialRingsDef_1130 k * J

def MvpolyPolyPrimeStruct4 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (IsAbsExistsPred382 Q' : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J → Q' + 1 ≤ IsAbsExistsPred382 →
    ConstantTuple.IsMvpolyPolyPropPred182 s k IsAbsExistsPred382 J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (polynomialRingsDef_1130 k * J) ^ 10 →
  (∀ i : PolynomialRingsStruct392 κ φ s, ArtinGaloisNs60 (polynomialRingsDef_150 k) Q' (polynomialRingsDef_1130 k * J) (mvpolyPolyAbsDef_80 n k τ ρ u i) ∧
    aeval (fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l) (mvpolyPolyAbsDef_80 n k τ ρ u i) = 0) ∧
  ∀ j < s, ∀ f, y' n k q J z u (IsMvpolyPolyLtPred4 s j f) = eval z (u j f)

def MvpolyPolyPrimeStruct8 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (IsAbsExistsPred382 : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), 0 < J → ConstantTuple.IsMvpolyPolyPropPred182 s k IsAbsExistsPred382 J z ρ u g τ γ →
    ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ q →
    (∀ z', IsPolynomialRingsEqPred136 q ((p : ℤ) ^ n) (y' n k q J z u) (e' n k q J τ z u) z' →
      ConstantTuple.IsMvpolyPolyPropPred30 n s (polynomialRingsDef_150 k) p z' (mvpolyPolyAbsDef_80 n k τ ρ u) (fun j f => X (IsMvpolyPolyLtPred4 s j f)) g (mvpolyPolyDef_390 n k τ u) (polynomialRingsDef_592 k γ)) →
    ConstantTuple.IsMvpolyPolyPropPred30 n s k p z ρ u g τ γ

end Arithmetic2.E.WittSubspaceNs908
