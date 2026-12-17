module
public import Proofs.General.Card12

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167

structure AuxNs426 (ι : Type) [DecidableEq ι] where
  dependent : Finset ι
  eqn : dependent → MvPolynomial ι ℤ
  Δ : MvPolynomial ι ℤ
  matrix_fld_6 : (Matrix.of fun i j : dependent => pderiv (j : ι) (eqn i)).det ∣ Δ

namespace AuxNs426

variable {ι : Type} [DecidableEq ι] (V : AuxNs426 ι)

def aux_decl_954 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (x : aux_sym_3628 p ι S) : Prop :=
  (∀ i, aeval x (V.eqn i) = 0) ∧ IsUnit ((aeval x V.Δ).coeff 0)

def aux_decl_31 (p : ℕ) [Fact p.Prime] : aux_sym_3628 p V.dependent (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => 2) :=
  fun i => aeval (aux_sym_3790 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p)) (V.eqn i)

def primeDef_119 (p : ℕ) [Fact p.Prime] : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => 2 :=
  aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) (map (Int.castRingHom (aux_sym_1256.aux_sym_7932 p)) V.Δ)

end AuxNs426

def mvpolyPrimeAevalDef_4 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : AuxNs426 ι), ∃ T C p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C) ∧
        map (Int.castRingHom K) V.Δ ^ T * f = ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def primeCoeffSumDef : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : AuxNs426 ι) (k : ℕ), ∃ T k₁ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2),
      A ∈ submoduleDef_45 p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p ι S), V.aux_decl_954 x →
        ev (aux_sym_1256.aux_sym_7932 p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ submoduleDef_45 p _ _ 1 k₁) ∧
        V.primeDef_119 p ^ T * A = ∑ i, ∑ j, B i j * (V.aux_decl_31 p i).coeff j

def auxDef_7148 : Prop := mvpolyPrimeAevalDef_4 → primeCoeffSumDef

def primeCoeffEvalDef : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : AuxNs426 ι) (k T k₁ : ℕ),
    ∃ (C₀ : ℝ) (p₀ : ℕ), ∀ a : ℕ, 0 < a → ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], max p₀ k' < p →
      ∀ (τ : ι → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1) → ∀ (u : ι) (γ : ℝ)
        (P R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2))
        (B : V.dependent → Fin 2 → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2)),
        P ∈ submoduleDef_45 p _ _ 1 k → R ∈ submoduleDef_45 p _ _ 1 k → P ∈ submoduleDef_45 p _ _ τ γ → (∀ i j, B i j ∈ submoduleDef_45 p _ _ 1 k₁) →
        V.primeDef_119 p ^ T * (P - aux_sym_2528 p _ _ (X u) * R) = ∑ i, ∑ j, B i j * (V.aux_decl_31 p i).coeff j →
        ∀ z : ι → ℤ, (∀ i, eval z (V.eqn i) = 0) → ¬ (p : ℤ) ∣ eval z V.Δ →
        ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) P ≠ 0 →
        ∃ P' ∈ null p (aux_sym_1256.aux_sym_7932 p) 2 k' (V.aux_decl_31 p) τ (fun _ => a * γ + C₀)
            (fun _ (_ : Unit) => aux_sym_2528 p (fun _ : ι => 2) (aux_sym_1256.aux_sym_7932 p) (X u) ^ a) 1,
          ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) P' ≠ 0

def primeEvalDef_4 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : AuxNs426 ι) (k : ℕ), 0 < k →
    ∀ η : ℝ, 0 < η → ∃ J₀ : ℝ, ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      J₀ ≤ J → (∀ l, aux_sym_17 (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → aux_sym_17 M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2),
          P ∈ submoduleDef_45 p _ _ 1 k ∧ R ∈ submoduleDef_45 p _ _ 1 k ∧ P ∈ submoduleDef_45 p _ _ τ γ ∧
          ev (aux_sym_1256.aux_sym_7932 p) _ (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p ι S), V.aux_decl_954 x →
            ev (aux_sym_1256.aux_sym_7932 p) _ x P = ev (aux_sym_1256.aux_sym_7932 p) _ x (aux_sym_2528 p _ _ (X u) * R)) →
      aux_sym_17 (z u) ≤ (γ + η) * J

def auxDef_10822 : Prop :=
  aux_sym_5167.aux_sym_10678.Core.cardDef_28 → primeCoeffSumDef → primeCoeffEvalDef → primeEvalDef_4

end aux_sym_5167.aux_sym_6953
