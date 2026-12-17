import Proofs.WittVector.WittDerivationMvpoly6

noncomputable section
namespace aux_sym_5167.D
open Polynomial aux_sym_4249.AuxNs4096.aux_sym_9450

def auxDef_9292 : Fin 3 → Fin 5 := ![0, 1, 2]

def aux_sym_1184 (l : Fin 5) (j : Fin 2) : aux_sym_384 aux_decl_560 := ⟨(l, (j : ℕ)), j.isLt⟩

def mvpolyAlgHomDef_21 (K : Type) [CommRing K] : aux_sym_1455 K →ₐ[K] AuxStruct4 K aux_decl_560 := MvPolynomial.rename fun v => aux_sym_1184 (auxDef_9292 v.1) v.2

def wittCoeffDef_4 {p : ℕ} {K : Type} (ζ : Fin 5 → WittVector p K) : Fin 3 × Fin 2 → K := fun v => (ζ (auxDef_9292 v.1)).coeff v.2

def wittMvpolyPrimeDef_32 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (G : (MvPolynomial (Fin 2) (WittVector p K))[X])
    (m0 : WittVector p K) : Fin 2 → WittVector p (AuxStruct4 K aux_decl_560) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_3790 p aux_decl_560 K) (aux_sym_7793 G m0 q)

def aux_sym_3521 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (i : ℕ) :
    aux_sym_1455 K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) (mvpolyEvalDef_53 G)).coeff i

def wittMvpolyPrimeDef_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ)
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) (ζ : Fin 5 → WittVector p K),
    AuxNs6769 a N G →
    (mvpolyEvalDef_53 G).IsWeightedHomogeneous (aux_sym_9490 a) (a * N) ∧
    MvPolynomial.map aux_decl_983 (mvpolyEvalDef_53 G) = mvpolyEvalDef_53 (G.map (MvPolynomial.map aux_decl_983)) ∧
    (∀ i < 2, mvpolyAlgHomDef_21 K (aux_sym_3521 p K G i) = (wittMvpolyPrimeDef_32 p K G m0 0).coeff i) ∧
    (wittMvpolyPrimeDef_32 p K G m0 1).coeff 0 = MvPolynomial.C (aux_decl_983 m0) -
      (MvPolynomial.X (aux_sym_1184 3 0) * MvPolynomial.X (aux_sym_1184 0 0) + MvPolynomial.X (aux_sym_1184 4 0) * MvPolynomial.X (aux_sym_1184 2 0)) ∧
    (∀ P : aux_sym_1455 K, ev K aux_decl_560 ζ (mvpolyAlgHomDef_21 K P) = MvPolynomial.eval (wittCoeffDef_4 ζ) P) ∧
    (MvPolynomial.eval ζ (aux_sym_7793 G m0 0) = 0 → ∀ i < 2, MvPolynomial.eval (wittCoeffDef_4 ζ) (aux_sym_3521 p K G i) = 0) ∧
    (1 ≤ a → ∀ (e : ℕ) (P : aux_sym_1455 K), P.IsWeightedHomogeneous (aux_sym_2875 a p) e →
      mvpolyAlgHomDef_21 K P ∈ submoduleDef_45 p aux_decl_560 K (wt a) ((e : ℝ) / p) ∧ mvpolyAlgHomDef_21 K P ∈ submoduleDef_45 p aux_decl_560 K 1 ((e : ℝ) / p)) ∧
    aux_sym_2528 p aux_decl_560 K (MvPolynomial.X 0) = mvpolyAlgHomDef_21 K (MvPolynomial.X (0, 0)) ^ p

def AuxNs1244 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ)
    (aux_sym_5668 : (MvPolynomial (Fin 2) (WittVector p K))[X]) (C0 : MvPolynomial (Fin 3) K) (b : K[X][X])
    (ξ : Fin 3 × Fin 2 → K), Lift p K a N aux_sym_5668 C0 → (mvpolyEvalDef_53 aux_sym_5668).IsWeightedHomogeneous (aux_sym_9490 a) (a * N) →
    AuxNs838 p a N (aux_sym_3706 (aux_sym_5668.map (MvPolynomial.map aux_decl_983))) b (mvpolyPolyAevalDef_21 C0)
      (mvpolyPolyAevalDef_23 (aux_sym_81 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)) (derivative (aux_sym_5668.map (MvPolynomial.map aux_decl_983))))) →
    (aux_sym_81 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)) (derivative (aux_sym_5668.map (MvPolynomial.map aux_decl_983)))).IsHomogeneous
      (a * N * (N - 1)) →
    derivationMvpolyDef_4 p K (aux_sym_3521 p K aux_sym_5668 1) = -(mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 (aux_sym_5668.map (MvPolynomial.map aux_decl_983))) ^ (p - 1) *
      derivationMvpolyDef_4 p K (mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 (aux_sym_5668.map (MvPolynomial.map aux_decl_983))))) ∧
    (derivationMvpolyDef_4 p K (mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 (aux_sym_5668.map (MvPolynomial.map aux_decl_983))))).IsWeightedHomogeneous (aux_sym_2875 a p) (a * (N - 1)) ∧
    (mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)))).IsWeightedHomogeneous (aux_sym_2875 a p) (a * N) ∧
    (aux_sym_3521 p K aux_sym_5668 1).IsWeightedHomogeneous (aux_sym_2875 a p) (p * (a * N)) ∧
    (MvPolynomial.eval ξ (mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)))) = 0 → ξ (0, 0) ≠ 0 →
      MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]
        (aux_sym_81 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)) (derivative (aux_sym_5668.map (MvPolynomial.map aux_decl_983)))) ≠ 0 →
      aux_sym_7609 (aux_sym_3706 (aux_sym_5668.map (MvPolynomial.map aux_decl_983))) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 ∧
      (mvpolyPolyAevalDef_23 (aux_sym_81 (aux_sym_5668.map (MvPolynomial.map aux_decl_983)) (derivative (aux_sym_5668.map (MvPolynomial.map aux_decl_983))))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 ∧
      MvPolynomial.eval ξ (derivationMvpolyDef_4 p K (mvpolyAlgHomDef_11 K (mvpolyEvalDef_53 (aux_sym_5668.map (MvPolynomial.map aux_decl_983))))) ≠ 0)

def mvpolyIdealPrimeDef_4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N δ : ℕ)
    (aux_sym_6643 aux_sym_3055 Q : aux_sym_1455 K) (Δ : MvPolynomial (Fin 2) K), AuxNs4425 → primeDef_111 → mvpolyIdealSumDef → 1 ≤ a → 1 ≤ N →
    derivationMvpolyDef_4 p K aux_sym_6643 ≠ 0 → derivationMvpolyDef_4 p K aux_sym_3055 = -(aux_sym_6643 ^ (p - 1) * derivationMvpolyDef_4 p K aux_sym_6643) →
    (derivationMvpolyDef_4 p K aux_sym_6643).IsWeightedHomogeneous (aux_sym_2875 a p) (a * (N - 1)) → aux_sym_6643.IsWeightedHomogeneous (aux_sym_2875 a p) (a * N) →
    aux_sym_3055.IsWeightedHomogeneous (aux_sym_2875 a p) (p * (a * N)) → Q.IsWeightedHomogeneous (aux_sym_2875 a p) (aux_sym_6867 p a N) →
    Δ.IsHomogeneous δ →
    mvpolyAlgHomDef_11 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ p * Q ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (aux_sym_6867 p a N + aux_sym_5336 p N), aux_sym_6643, aux_sym_3055} →
    ∃ P A aux_sym_5432 aux_sym_10280 : aux_sym_1455 K, P.IsWeightedHomogeneous (aux_sym_2875 a p) (p * aux_decl_457 a N) ∧
      (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ aux_sym_6643 = 0 →
        MvPolynomial.eval ξ P = MvPolynomial.eval ξ (derivationMvpolyDef_4 p K aux_sym_6643) ^ (2 * p) * MvPolynomial.eval ξ Q ^ aux_sym_4230 a N) ∧
      mvpolyAlgHomDef_11 K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ (p * aux_sym_4230 a N) * P =
        A * MvPolynomial.X (0, 0) ^ (p * (aux_decl_457 a N + 1)) + aux_sym_5432 * aux_sym_6643 ^ p + aux_sym_10280 * aux_sym_3055 ∧
      A.IsWeightedHomogeneous (aux_sym_2875 a p) (p * (aux_sym_4230 a N * δ + aux_decl_457 a N) - p * (aux_decl_457 a N + 1)) ∧
      aux_sym_5432.IsWeightedHomogeneous (aux_sym_2875 a p) (p * (aux_sym_4230 a N * δ + aux_decl_457 a N) - p * (a * N)) ∧
      aux_sym_10280.IsWeightedHomogeneous (aux_sym_2875 a p) (p * (aux_sym_4230 a N * δ + aux_decl_457 a N) - p * (a * N))

def wittMvpolySubmoduleDef_29 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (r : Fin 2 → WittVector p (AuxStruct4 K aux_decl_560)) (m : K) (Δ : MvPolynomial (Fin 2) K) (P A aux_sym_5432 aux_sym_10280 : AuxStruct4 K aux_decl_560)
    (δ T n c k : ℕ), mvpolyEvalDef_10 → m ≠ 0 →
    (r 1).coeff 0 = MvPolynomial.C m -
      (MvPolynomial.X (aux_sym_1184 3 0) * MvPolynomial.X (aux_sym_1184 0 0) + MvPolynomial.X (aux_sym_1184 4 0) * MvPolynomial.X (aux_sym_1184 2 0)) →
    Δ.IsHomogeneous δ → MvPolynomial.eval ![0, 1] Δ ≠ 0 →
    P ∈ submoduleDef_45 p aux_decl_560 K 1 n → A ∈ submoduleDef_45 p aux_decl_560 K 1 c → aux_sym_5432 ∈ submoduleDef_45 p aux_decl_560 K 1 c → aux_sym_10280 ∈ submoduleDef_45 p aux_decl_560 K 1 c →
    MvPolynomial.aeval ![MvPolynomial.X (aux_sym_1184 0 0), MvPolynomial.X (aux_sym_1184 2 0)] Δ ^ (p * T) * P =
      A * aux_sym_2528 p aux_decl_560 K (MvPolynomial.X 0) ^ (n + 1) + aux_sym_5432 * (r 0).coeff 0 ^ p + aux_sym_10280 * (r 0).coeff 1 →
    1 ≤ k → 2 * T * δ + 3 * n + 2 + c ≤ k →
    P ∈ (Submodule.span K {aux_sym_2528 p aux_decl_560 K (MvPolynomial.X 0) ^ (n + 1)} ⊔ aux_sym_8787 p K 2 k r) * submoduleDef_45 p aux_decl_560 K 1 k

end aux_sym_5167.D
