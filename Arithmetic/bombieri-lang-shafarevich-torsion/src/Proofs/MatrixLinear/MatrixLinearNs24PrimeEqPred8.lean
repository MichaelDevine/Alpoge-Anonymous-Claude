module
public import Proofs.CoreArithmetic.MatrixLinearNs24Sum32

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open MvPolynomial

def IsPrimeEqPred8 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K : Type) [CommRing K] (a b c : K),
    sumDef_32 p a b = sumDef_32 p b a ∧
      sumDef_32 p a b + sumDef_32 p (a + b) c = sumDef_32 p b c + sumDef_32 p a (b + c) ∧
      sumDef_32 p (c * a) (c * b) = c ^ p * sumDef_32 p a b

def IsPrimeEqPred136 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (R K : Type) [CommRing R] [CommRing K] [Algebra R K]
    (D : Derivation R K K) (a b : K),
    D (sumDef_32 p a b) = (a + b) ^ (p - 1) * D (a + b) - a ^ (p - 1) * D a - b ^ (p - 1) * D b

def WittSubspaceStruct16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ε : K),
    ∃ (V : Type) (_ : CommRing V) (first : V →+* K) (second : V → K),
      CoreArithmeticNs1076 p first ε second ∧ Function.Bijective fun v => (first v, second v)

def IsMatrixLinearEqPred112 : Prop := IsPrimeEqPred8 → WittSubspaceStruct16

def IsPrimeExistsPred228 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B A K : Type) [CommRing B] [CommRing A] [CommRing K] [CharP K p]
    [Algebra B A] [Algebra.FormallySmooth B A] (π : A →+* K) (ε : K) (δ : B → K),
    CoreArithmeticNs1076 p (π.comp (algebraMap B A)) ε δ →
      ∃ δ' : A → K, CoreArithmeticNs1076 p π ε δ' ∧ ∀ b, δ' (algebraMap B A b) = δ b

def IsMatrixLinearEqPred408 : Prop := WittSubspaceStruct16 → IsPrimeExistsPred228

def IsPrimeExistsPred122 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B A K : Type) [CommRing B] [CommRing A] [CommRing K] [CharP K p]
    [Algebra B A] (π : A →+* K) (h : A → K), CoreArithmeticNs1076 p π 0 h → (∀ b, h (algebraMap B A b) = 0) →
      ∃ Λ : Ω[A⁄B] →+ K, (∀ a ω, Λ (a • ω) = π a ^ p * Λ ω) ∧
        ∀ a, Λ (KaehlerDifferential.D B A a) = h a

def IsPrimeExistsPred154 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R K : Type) [CommRing R] [CommRing K] [CharP K p] [Algebra R K]
    (D : Derivation R K K), ∃ E : Derivation R K K, ∀ z, E z = D^[p] z

def IsPrimeEqPred26 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R K : Type) [CommRing R] [CommRing K] [CharP K p] [Algebra R K]
    (D : Derivation R K K) (v : K),
    D^[p - 1] (v ^ (p - 1) * D v) = v ^ (p - 1) * D^[p] v - D v ^ p

def IsLinIndepMatrixDetEqZeroPred : Prop :=
  ∀ (R S κ η : Type) [CommRing R] [IsDomain R] [CommRing S] [Fintype κ] [DecidableEq κ]
    (x : R →+* S) (v : η → κ → R) (j : η ↪ κ) (M : Matrix κ κ S),
    ¬ LinearIndependent R v → (∀ e i, M i (j e) = x (v e i)) → M.det = 0

def IsLinIndepMatrixDetExistsPred2 : Prop :=
  ∀ (S κ L : Type) [Field S] [Fintype κ] [DecidableEq κ] [Finite L] (v : κ → L → S),
    LinearIndependent S v → ∃ γ : κ → L, (Matrix.of fun i j => v j (γ i)).det ≠ 0

def MvpolyPolyMatrixStruct42 : Prop :=
  ∀ (R σ : Type) [CommRing R] (g r : ℕ)
    (M : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) (MvPolynomial σ R)),
    (∀ i a, (M i (.inl a)).totalDegree ≤ 1) → (∀ i b, (M i (.inr b)).totalDegree = 0) →
      M.det.totalDegree ≤ g

def SubmoduleStruct90 : Prop :=
  ∀ (k T : Type) [Field k] [CommRing T] [Algebra k T] (𝒜 : ℕ → Submodule k T) [GradedAlgebra 𝒜]
    (U : Set kˣ) (c : T) (e : ℤ), U.Infinite →
    (∀ t ∈ U, ∃ σ : T →ₐ[k] T, (∀ d, ∀ a ∈ 𝒜 d, σ a = (t : k) ^ d • a) ∧ σ c = (t : k) ^ e • c) →
      c = 0 ∨ ∃ d : ℕ, (d : ℤ) = e ∧ c ∈ 𝒜 d

def IsMvpolyPolyMemPred10 : Prop :=
  ∀ (k T σ : Type) [Field k] [CommRing T] [IsDomain T] [Algebra k T] (P : MvPolynomial σ T)
    (a : σ → T) (U : Set k), U.Infinite →
    (∀ z ∈ U, aeval (fun i => X i + C (z • a i)) P = P) →
      ∀ (S : Type) [CommRing S] (x : T →+* S) (t : σ → S) (z : S),
        eval₂ x (fun i => t i + z * x (a i)) P = eval₂ x t P

def IsSumExistsPred22 : Prop :=
  ∀ (k Λ D : Type) [Field k] [Infinite k] [Fintype Λ] [Finite D] (S : D → Type)
    [∀ j, Field (S j)] [∀ j, Algebra k (S j)] (v : ∀ j, Λ → S j), (∀ j, v j ≠ 0) →
      ∃ c : Λ → k, ∀ j, ∑ l, c l • v j l ≠ 0

def IsWittPrimeCoeffEqPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p],
    CoreArithmeticNs1076 p (WittVector.constantCoeff : WittVector p K →+* K) 1 fun w => w.coeff 1

end Arithmetic2.AbelianHeights.MatrixLinearNs24
