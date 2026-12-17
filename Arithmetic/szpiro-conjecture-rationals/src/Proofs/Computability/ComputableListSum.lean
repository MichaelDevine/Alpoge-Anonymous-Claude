import Proofs.MvPolynomial.MvpolyZmodPrime

namespace aux_sym_5167.E.AuxNs3967
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

def auxDef_10747 : Prop := ∀ (T : aux_sym_5167.AuxNs4834), T.AuxNs406 → ∀ k' : ℕ, T.k ≤ k' → ∀ r ∈ T.rules,
  r.S.AuxNs366 (aux_sym_5167.AuxNs4792.AuxNs149 k') ∧ (r.K T.o).AuxNs366 (aux_sym_5167.AuxNs4792.AuxNs149 k') ∧ aux_decl_877 (r.K T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.AuxNs366 (aux_sym_5167.AuxNs4792.AuxNs149 k') ∧ aux_decl_877 f.P ≤ T.k ∧
    (aux_sym_7815.atom (aux_sym_5167.AuxNs4792.t r.z {f.ϖ} r.θ) : aux_sym_7815 (aux_sym_5167.AuxNs4792 T.ι T.V)).AuxNs366 (aux_sym_5167.AuxNs4792.AuxNs149 k')

def auxDef_1354 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  T.AuxNs406 → 1 ≤ Q → 0 < J → aux_sym_5167.E.LogStruct3 T Q J q y e → ∀ v l, 0 ≤ aux_sym_5167.aux_sym_17 (y v l) / J ∧ aux_sym_5167.aux_sym_17 (y v l) / J ≤ 3

def auxDef_4182 : Prop := ∀ (T : aux_sym_5167.AuxNs4834) (Q Q' : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ),
  Q ≤ Q' → 0 ≤ J → aux_sym_5167.E.LogStruct3 T Q' J q y e → aux_sym_5167.E.LogStruct3 T Q J q y e

def listSumDef_8 : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R D l₀ η e : ℝ),
  0 < l₀ → 0 ≤ η → (∀ f ∈ pl, 0 ≤ c f) → |R - l₀ * D| ≤ η * l₀ →
  (∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * D ≤ (pl.map fun f => c f * (a' f + b' f)).sum +
    ((|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * η + e / l₀)

def listSumDef_11 : Prop := ∀ {α : Type} (pl : List α) (c : α → ℝ) (k : ℕ) (b : ℝ),
  pl.length ≤ k → 0 ≤ b → (∀ f ∈ pl, 0 ≤ c f ∧ c f ≤ b) → 0 ≤ (pl.map c).sum ∧ (pl.map c).sum ≤ k * b

def auxDef_10238 : Prop := ∀ (k F m : ℕ) (C γ l₀ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * l₀ → 0 ≤ C → C ≤ k * (3 * k) →
  0 ≤ γ → γ ≤ k → (|C - γ| + 2 * C) * (1 / ((20 * k ^ 4 : ℕ) : ℝ)) + 1 / (m : ℝ) / l₀ ≤ 1 / (k : ℝ)

def auxDef_401 : Prop := ∀ (k F m : ℕ) (A aux_sym_1581 : ℝ), 1 ≤ k → m = 2 * k * F → A ≤ F → aux_sym_1581 ≤ 1 → 1 ≤ F * aux_sym_1581 →
  k + 1 ≤ 20 * k ^ 4 ∧ k ≤ m ∧ A ≤ m ∧ 1 ≤ (m : ℝ) * aux_sym_1581

def auxDef_10332 : Prop := ∀ (k F m p : ℕ) (aux_sym_1581 σ : ℝ), 1 ≤ k → m = 2 * k * F → 1 ≤ F * aux_sym_1581 → aux_sym_1581 ≤ 1 → (m : ℝ) ≤ σ →
  σ ^ 3 ≤ p → (k : ℝ) ≤ aux_sym_1581 * σ ∧ (aux_sym_1581 * σ) ^ 3 ≤ p ∧ k < p ∧ (F : ℝ) ≤ σ

def computableDef_183 : Prop := ∀ aux_sym_4804 FP : ℕ → ℕ, Computable aux_sym_4804 → Computable FP → Monotone aux_sym_4804 → Monotone FP →
  Computable (fun k => FP (2 * k * aux_sym_4804 (20 * k ^ 4)) + 1) ∧ Monotone (fun k => FP (2 * k * aux_sym_4804 (20 * k ^ 4)) + 1)

end aux_sym_5167.E.AuxNs3967
