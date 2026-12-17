module
public import Proofs.WittVector.WittMvpolyPoly2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def AuxNs426.AuxNs597 {ι : Type} [Fintype ι] [DecidableEq ι] (V : AuxNs426 ι) (s : ℕ) :
    Prop :=
  Fintype.card ι ≤ s ∧ (∀ i, (V.eqn i).totalDegree ≤ s ∧ ∀ a, |(V.eqn i).coeff a| ≤ s) ∧
    V.Δ.totalDegree ≤ s ∧ ∀ a, |V.Δ.coeff a| ≤ s

def mvpolyCardCoeffDef_2 {ι κ : Type} [Fintype ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ) :
    Prop :=
  Fintype.card ι ≤ s ∧ Fintype.card κ ≤ s ∧ ∀ j, (ρ j).totalDegree ≤ s ∧ ∀ a, |(ρ j).coeff a| ≤ s

def mvpolyPrimeAevalDef_21 (T C p₀ : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : AuxNs426 ι) (s : ℕ), V.auxDef_11764 →
    V.AuxNs597 s → ∀ (p : ℕ) [Fact p.Prime], p₀ s < p →
    ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C s) ∧
        map (Int.castRingHom K) V.Δ ^ T s * f = ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def computableDef_132 : Prop :=
  ∃ T C p₀ : ℕ → ℕ, Computable T ∧ Computable C ∧ Computable p₀ ∧
    mvpolyPrimeAevalDef_21 T C p₀

def mvpolyIdealAevalDef_16 (m s' : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ) (s : ℕ),
    mvpolyCardCoeffDef_2 ρ s →
    ∃ (V : Fin (m s) → AuxNs426 ι), (∀ t, (V t).auxDef_11764 ∧ (V t).AuxNs597 (s' s)) ∧
      (∀ t j, (V t).Δ * ρ j ∈ Ideal.span (Set.range (V t).eqn)) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : ι → K), (∀ j, aeval x (ρ j) = 0) →
        ∃ t, (∀ i, aeval x ((V t).eqn i) = 0) ∧ aeval x (V t).Δ ≠ 0

def computableDef_7 : Prop :=
  ∃ m s' : ℕ → ℕ, Computable m ∧ Computable s' ∧ mvpolyIdealAevalDef_16 m s'

def primeCoeffSumDef_3 (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : AuxNs426 ι) (s k : ℕ), V.auxDef_11764 →
    V.AuxNs597 s → ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2), A ∈ submoduleDef_45 p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (aux_sym_1256.aux_sym_7932 p) S] (x : aux_sym_3628 p ι S), V.aux_decl_954 x →
        ev (aux_sym_1256.aux_sym_7932 p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ submoduleDef_45 p _ _ 1 (k₁ s k)) ∧
        V.primeDef_119 p ^ T s k * A = ∑ i, ∑ j, B i j * (V.aux_decl_31 p i).coeff j

def computableDef_182 : Prop :=
  ∃ T k₁ p₀ : ℕ → ℕ → ℕ, Computable₂ T ∧ Computable₂ k₁ ∧ Computable₂ p₀ ∧
    primeCoeffSumDef_3 T k₁ p₀

def auxDef_3101 : Prop := computableDef_132 → computableDef_182

end aux_sym_5167.aux_sym_6953
