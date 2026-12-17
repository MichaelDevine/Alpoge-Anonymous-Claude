module
public import Proofs.MvPolynomial.MvpolyIdealPrime2
public import Proofs.MvPolynomial.MvpolyPrimeComputableDefs
public import Proofs.MvPolynomial.MvpolyComputableCard

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

def primeCoeffEvalDef_2 (C₀ p₀ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : AuxNs426 ι) (N k T k₁ : ℕ),
    V.AuxNs597 N → k ≤ N → T ≤ N → k₁ ≤ N → ∀ a : ℕ, 0 < a →
    ∀ (p : ℕ) [Fact p.Prime], max (p₀ N) (k' N a) < p →
      ∀ (τ : ι → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1) → ∀ (u : ι) (γ : ℝ)
        (P R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2))
        (B : V.dependent → Fin 2 → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)),
        P ∈ submoduleDef_45 p _ _ 1 k → R ∈ submoduleDef_45 p _ _ 1 k → P ∈ submoduleDef_45 p _ _ τ γ → (∀ i j, B i j ∈ submoduleDef_45 p _ _ 1 k₁) →
        V.primeDef_119 p ^ T * (P - aux_sym_2528 p _ _ (X u) * R) = ∑ i, ∑ j, B i j * (V.aux_decl_31 p i).coeff j →
        ∀ z : ι → ℤ, (∀ i, eval z (V.eqn i) = 0) → ¬ (p : ℤ) ∣ eval z V.Δ →
        ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) P ≠ 0 →
        ∃ P' ∈ null p (aux_sym_1256.aux_sym_7932 p) 2 (k' N a) (V.aux_decl_31 p) τ (fun _ => a * γ + C₀ N)
            (fun _ (_ : Unit) => aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) (X u) ^ a) 1,
          ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) P' ≠ 0

def computableDef_100 : Prop :=
  ∃ (C₀ p₀ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ), Computable C₀ ∧ Computable p₀ ∧ Computable₂ k' ∧
    primeCoeffEvalDef_2 C₀ p₀ k'

def primeEvalDef_3 (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : AuxNs426 ι) (N k n : ℕ), V.AuxNs456 →
    V.AuxNs597 N → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, aux_sym_17 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → aux_sym_17 M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2),
          P ∈ submoduleDef_45 p _ _ 1 k ∧ R ∈ submoduleDef_45 p _ _ 1 k ∧ P ∈ submoduleDef_45 p _ _ τ γ ∧
          ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p ι S), V.aux_decl_954 x →
            ev (aux_sym_1256.aux_sym_7932 p) _ x P = ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_sym_2528 p _ _ (X u) * R)) →
      aux_sym_17 (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def computableDef_130 : Prop := ∃ J₀ : ℕ → ℕ → ℕ, Computable₂ J₀ ∧ primeEvalDef_3 J₀

def computableDef_86 : Prop :=
  ∀ B : ℕ → ℕ, Computable B → cardDef_25 B → computableDef_142 → computableDef_100 →
    computableDef_130

end aux_sym_5167.aux_sym_6953
