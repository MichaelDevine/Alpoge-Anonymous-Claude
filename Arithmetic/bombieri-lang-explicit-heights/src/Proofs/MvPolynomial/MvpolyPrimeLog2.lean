import Proofs.MvPolynomial.MvpolyLogNnreal

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5223
open aux_sym_4249 MvPolynomial

def cardDef_147 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  Fintype.card (auxDef_1121 ι φ s) ≤ aux_sym_1369 k ∧ Fintype.card (auxDef_12142 κ φ s) ≤ aux_sym_1369 k ∧ Fintype.card φ ≤ aux_sym_1369 k ∧ n ≤ aux_sym_1369 k ∧ s ≤ aux_sym_1369 k ∧
    k < aux_sym_1369 k ∧ 1 ≤ k

def AuxNs1286 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (aux_sym_10966 : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), 0 < J → aux_sym_10514.mvpolyEvalSumDef_2 s k aux_sym_10966 J z ρ u g τ γ → M ≠ 0 → aux_sym_17 M ≤ k * J →
  (∀ l, 0 ≤ aux_decl_585 (s := s) n k τ u l ∧ aux_decl_585 (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, (∀ f, g j f ≤ aux_sym_1369 k ∧ 0 < eval z (u j f) ∧ eval z (u j f) ∣ M' s z u M ∧
      aux_sym_17 (eval z (u j f)) ≤ (auxDef_12700 k * J) / 4) ∧
    Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧ 0 ≤ auxDef_6641 k γ j ∧
    auxDef_6641 k γ j + 1 / (aux_sym_1369 k : ℝ) ≤ ∑ f, g j f * (aux_sym_17 (eval z (u j f)) / (auxDef_12700 k * J))) ∧
  M' s z u M ≠ 0 ∧ aux_sym_17 (M' s z u M) ≤ (aux_sym_1369 k : ℝ) * (auxDef_12700 k * J)

def mvpolyPrimeLogDef_5 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (aux_sym_10966 Q' : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J → Q' + 1 ≤ aux_sym_10966 →
    aux_sym_10514.mvpolyEvalSumDef_2 s k aux_sym_10966 J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (auxDef_12700 k * J) ^ 10 →
  ∀ l : auxDef_1121 ι φ s, e' n k q J τ z u l * Real.log q ≤ aux_decl_585 n k τ u l * (auxDef_12700 k * J) ∧
    Q' * (aux_sym_17 (y' n k q J z u l) - e' n k q J τ z u l * Real.log q) ≤ auxDef_12700 k * J

def mvpolyPrimeCardDef_2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (aux_sym_10966 Q' : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J → Q' + 1 ≤ aux_sym_10966 →
    aux_sym_10514.mvpolyEvalSumDef_2 s k aux_sym_10966 J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (auxDef_12700 k * J) ^ 10 →
  (∀ i : auxDef_12142 κ φ s, AuxNs296 (aux_sym_1369 k) Q' (auxDef_12700 k * J) (mvpolyDef_326 n k τ ρ u i) ∧
    aeval (fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l) (mvpolyDef_326 n k τ ρ u i) = 0) ∧
  ∀ j < s, ∀ f, y' n k q J z u (aux_sym_671 s j f) = eval z (u j f)

def mvpolyPrimeCardDef_4 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (aux_sym_10966 : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), 0 < J → aux_sym_10514.mvpolyEvalSumDef_2 s k aux_sym_10966 J z ρ u g τ γ →
    ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ q →
    (∀ z', auxDef_1642 q ((p : ℤ) ^ n) (y' n k q J z u) (e' n k q J τ z u) z' →
      aux_sym_10514.mvpolyPrimeAevalDef_2 n s (aux_sym_1369 k) p z' (mvpolyDef_326 n k τ ρ u) (fun j f => X (aux_sym_671 s j f)) g (aux_decl_585 n k τ u) (auxDef_6641 k γ)) →
    aux_sym_10514.mvpolyPrimeAevalDef_2 n s k p z ρ u g τ γ

end aux_sym_5167.E.AuxNs5223
