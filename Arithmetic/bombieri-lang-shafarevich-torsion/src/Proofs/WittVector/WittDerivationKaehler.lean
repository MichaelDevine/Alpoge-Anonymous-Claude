module
public import Proofs.Derivation.DerivationRingHomZmod

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open MvPolynomial

def auxDef_1842 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K : Type) [CommRing K] (a b c : K),
    aux_decl_454 p a b = aux_decl_454 p b a ∧
      aux_decl_454 p a b + aux_decl_454 p (a + b) c = aux_decl_454 p b c + aux_decl_454 p a (b + c) ∧
      aux_decl_454 p (c * a) (c * b) = c ^ p * aux_decl_454 p a b

def derivationPrimeDef_5 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (R K : Type) [CommRing R] [CommRing K] [Algebra R K]
    (D : Derivation R K K) (a b : K),
    D (aux_decl_454 p a b) = (a + b) ^ (p - 1) * D (a + b) - a ^ (p - 1) * D a - b ^ (p - 1) * D b

def auxDef_642 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ε : K),
    ∃ (V : Type) (_ : CommRing V) (first : V →+* K) (second : V → K),
      AuxNs1965 p first ε second ∧ Function.Bijective fun v => (first v, second v)

def auxDef_1002 : Prop := auxDef_1842 → auxDef_642

def ringHomAlgHomPrimeDef_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B A K : Type) [CommRing B] [CommRing A] [CommRing K] [CharP K p]
    [Algebra B A] [Algebra.FormallySmooth B A] (π : A →+* K) (ε : K) (δ : B → K),
    AuxNs1965 p (π.comp (algebraMap B A)) ε δ →
      ∃ δ' : A → K, AuxNs1965 p π ε δ' ∧ ∀ b, δ' (algebraMap B A b) = δ b

def auxDef_3358 : Prop := auxDef_642 → ringHomAlgHomPrimeDef_6

def kaehlerRingHomAlgHomDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B A K : Type) [CommRing B] [CommRing A] [CommRing K] [CharP K p]
    [Algebra B A] (π : A →+* K) (h : A → K), AuxNs1965 p π 0 h → (∀ b, h (algebraMap B A b) = 0) →
      ∃ Λ : Ω[A⁄B] →+ K, (∀ a ω, Λ (a • ω) = π a ^ p * Λ ω) ∧
        ∀ a, Λ (KaehlerDifferential.D B A a) = h a

def derivationPrimeDef_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R K : Type) [CommRing R] [CommRing K] [CharP K p] [Algebra R K]
    (D : Derivation R K K), ∃ E : Derivation R K K, ∀ z, E z = D^[p] z

def derivationPrimeDef_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R K : Type) [CommRing R] [CommRing K] [CharP K p] [Algebra R K]
    (D : Derivation R K K) (v : K),
    D^[p - 1] (v ^ (p - 1) * D v) = v ^ (p - 1) * D^[p] v - D v ^ p

def matrixDetLinIndepDef_4 : Prop :=
  ∀ (R S κ η : Type) [CommRing R] [IsDomain R] [CommRing S] [Fintype κ] [DecidableEq κ]
    (x : R →+* S) (v : η → κ → R) (j : η ↪ κ) (M : Matrix κ κ S),
    ¬ LinearIndependent R v → (∀ e i, M i (j e) = x (v e i)) → M.det = 0

def matrixDetLinIndepDef_5 : Prop :=
  ∀ (S κ L : Type) [Field S] [Fintype κ] [DecidableEq κ] [Finite L] (v : κ → L → S),
    LinearIndependent S v → ∃ γ : κ → L, (Matrix.of fun i j => v j (γ i)).det ≠ 0

def mvpolyMatrixDetDef_17 : Prop :=
  ∀ (R σ : Type) [CommRing R] (g r : ℕ)
    (M : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) (MvPolynomial σ R)),
    (∀ i a, (M i (.inl a)).totalDegree ≤ 1) → (∀ i b, (M i (.inr b)).totalDegree = 0) →
      M.det.totalDegree ≤ g

def submoduleAlgHomDef_9 : Prop :=
  ∀ (k T : Type) [Field k] [CommRing T] [Algebra k T] (𝒜 : ℕ → Submodule k T) [GradedAlgebra 𝒜]
    (U : Set kˣ) (c : T) (e : ℤ), U.Infinite →
    (∀ t ∈ U, ∃ σ : T →ₐ[k] T, (∀ d, ∀ a ∈ 𝒜 d, σ a = (t : k) ^ d • a) ∧ σ c = (t : k) ^ e • c) →
      c = 0 ∨ ∃ d : ℕ, (d : ℤ) = e ∧ c ∈ 𝒜 d

def mvpolyRingHomAevalDef_5 : Prop :=
  ∀ (k T σ : Type) [Field k] [CommRing T] [IsDomain T] [Algebra k T] (P : MvPolynomial σ T)
    (a : σ → T) (U : Set k), U.Infinite →
    (∀ z ∈ U, aeval (fun i => X i + C (z • a i)) P = P) →
      ∀ (S : Type) [CommRing S] (x : T →+* S) (t : σ → S) (z : S),
        eval₂ x (fun i => t i + z * x (a i)) P = eval₂ x t P

def sumDef_35 : Prop :=
  ∀ (k Λ D : Type) [Field k] [Infinite k] [Fintype Λ] [Finite D] (S : D → Type)
    [∀ j, Field (S j)] [∀ j, Algebra k (S j)] (v : ∀ j, Λ → S j), (∀ j, v j ≠ 0) →
      ∃ c : Λ → k, ∀ j, ∑ l, c l • v j l ≠ 0

def wittRingHomPrimeDef_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p],
    AuxNs1965 p (WittVector.constantCoeff : WittVector p K →+* K) 1 fun w => w.coeff 1

end aux_sym_5167.aux_sym_6953.AuxNs60
