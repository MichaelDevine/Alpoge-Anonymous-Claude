import Proofs.WittVector.WittNumberFieldMvpolyDefs
import Proofs.Polynomial.PolyPrimeLt
import Proofs.WittVector.WittMvpolyPoly19

noncomputable section
namespace aux_sym_5167.AuxNs4750
open Polynomial aux_sym_4249.AuxNs4096.aux_sym_9450
open D (aux_sym_1455 aux_sym_10939 mvpolyAlgHomDef_11 derivationMvpolyDef_4 aux_sym_7418 aux_sym_96 aux_sym_7609 aux_decl_560 aux_decl_983 aux_sym_1184 mvpolyAlgHomDef_21 wittCoeffDef_4)

def auxDef_11965 (a N : ℕ) : Fin 3 → ℕ := ![2 * N, 2 * N * a, 1]
def aux_sym_5807 (ω : Fin 3 → ℕ) (p : ℕ) : Fin 3 × Fin 2 → ℕ := fun v => (if v.2 = 0 then 1 else p) * ω v.1

section
variable {K : Type} [Field K]
def hom (a N e : ℕ) (u : K[X][X]) : aux_sym_1455 K :=
  u.sum fun i c => c.sum fun j k => (MvPolynomial.C k : aux_sym_1455 K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ j *
    MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i * MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ (e - 2 * N * (j + a * i))
def mvpolyPolyAevalDef_20 (C0 : MvPolynomial (Fin 3) K) : K[X][X] := MvPolynomial.aeval ![C (X : K[X]), (X : K[X][X]), 1] C0
def lead (p n : ℕ) (v : Fin 3) : aux_sym_1455 K :=
  MvPolynomial.X (2, 0) ^ p * MvPolynomial.X (v, 1) - (n : aux_sym_1455 K) * MvPolynomial.X (v, 0) ^ p * MvPolynomial.X (2, 1)
def aux_sym_3382 (p a N : ℕ) (q qs aux_sym_626 : K[X][X]) : aux_sym_1455 K :=
  hom a N (2 * N * aux_sym_6867 p a N) q + hom a N (2 * N * aux_sym_6867 p a N - p * (2 * N * a + 1)) qs * lead p (2 * N * a) 1 +
    hom a N (2 * N * aux_sym_6867 p a N - p * (2 * N + 1)) aux_sym_626 * lead p (2 * N) 0
def aux_sym_4170 (p a N : ℕ) (G : K[X][X]) (C0 : MvPolynomial (Fin 3) K) : aux_sym_1455 K :=
  ∑ j, mvpolyAlgHomDef_11 K (MvPolynomial.pderiv j (mvpolyPolySumDef_9 a N G) ^ p) * MvPolynomial.X (j, 1) + mvpolyAlgHomDef_11 K C0
structure MvpolyPolyStruct (p a N : ℕ) (G : K[X][X]) (C0 : MvPolynomial (Fin 3) K) : Prop where
  hom : C0.IsWeightedHomogeneous (auxDef_11965 a N) (p * (2 * N * (a * N)))
  aux_sym_9486 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (mvpolyPolySumDef_9 a N G) ^ p * MvPolynomial.X j ^ (p - 1) -
    mvpolyPolySumDef_9 a N G ^ (p - 1) * MvPolynomial.pderiv j (mvpolyPolySumDef_9 a N G)
end

def aux_sym_10461 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (a N : ℕ) (G : (WittVector p K)[X][X]) (i : ℕ) : aux_sym_1455 K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_10939 p K) (mvpolyPolySumDef_9 a N G)).coeff i
def wittMvpolyPrimeDef_32 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) :
    Fin 2 → WittVector p (AuxStruct4 K aux_decl_560) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (aux_sym_3790 p aux_decl_560 K) (aux_sym_7793 a N G m0 q)

def AuxNs339 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G : (WittVector p K)[X][X]),
  AuxNs38 a N G → ∃ C0, MvpolyPolyStruct p a N (G.map (mapRingHom aux_decl_983)) C0 ∧
    aux_sym_10461 p K a N G 0 = mvpolyAlgHomDef_11 K (mvpolyPolySumDef_9 a N (G.map (mapRingHom aux_decl_983))) ∧ aux_sym_10461 p K a N G 1 = aux_sym_4170 p a N (G.map (mapRingHom aux_decl_983)) C0

def AuxNs3426 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N l : ℕ) (G : K[X][X])
  (C0 : MvPolynomial (Fin 3) K), AuxStruct29 a N l G → Irreducible G → MvpolyPolyStruct p a N G C0 →
  ∃ b, AuxNs838 p a N G b (mvpolyPolyAevalDef_20 C0) (aux_sym_2804 G (derivative G))

def AuxNs1244 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G b : K[X][X]) (Δ : K[X])
  (C0 : MvPolynomial (Fin 3) K), AuxNs838 p a N G b (mvpolyPolyAevalDef_20 C0) Δ → MvpolyPolyStruct p a N G C0 →
  derivationMvpolyDef_4 p K (aux_sym_4170 p a N G C0) = -(mvpolyAlgHomDef_11 K (mvpolyPolySumDef_9 a N G) ^ (p - 1) * derivationMvpolyDef_4 p K (mvpolyAlgHomDef_11 K (mvpolyPolySumDef_9 a N G))) ∧
  (derivationMvpolyDef_4 p K (mvpolyAlgHomDef_11 K (mvpolyPolySumDef_9 a N G))).IsWeightedHomogeneous (aux_sym_5807 (auxDef_11965 a N) p) (2 * N * (a * (N - 1))) ∧
  (mvpolyAlgHomDef_11 K (mvpolyPolySumDef_9 a N G)).IsWeightedHomogeneous (aux_sym_5807 (auxDef_11965 a N) p) (2 * N * (a * N)) ∧
  (aux_sym_4170 p a N G C0).IsWeightedHomogeneous (aux_sym_5807 (auxDef_11965 a N) p) (p * (2 * N * (a * N))) ∧
  ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (mvpolyAlgHomDef_11 K (mvpolyPolySumDef_9 a N G)) = 0 → ξ (2, 0) ≠ 0 →
    Δ.eval (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) ≠ 0 →
    aux_sym_7609 G (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) = 0 ∧
      MvPolynomial.eval ξ (derivationMvpolyDef_4 p K (mvpolyAlgHomDef_11 K (mvpolyPolySumDef_9 a N G))) ≠ 0

def AuxNs5737 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (a N : ℕ) (G b : K[X][X]) (Δ : K[X])
  (C0 : MvPolynomial (Fin 3) K), AuxNs838 p a N G b (mvpolyPolyAevalDef_20 C0) Δ → MvpolyPolyStruct p a N G C0 → 30 * a * N ^ 2 < p →
  ∀ q qs aux_sym_626 ρ R R' : K[X][X], aux_sym_10453 p a N Δ (aux_sym_5336 p N : ℤ) R R' → aux_sym_7418 a (D.aux_sym_6867 p a N : ℕ) q →
    aux_sym_7418 a ((D.aux_sym_6867 p a N : ℤ) - (a + 1) * p) qs → aux_sym_7418 a ((D.aux_sym_6867 p a N : ℤ) - 2 * p) aux_sym_626 →
    aux_sym_7418 a (((p * Δ.natDegree : ℕ) : ℤ) + a * ((N : ℤ) - 1)) ρ → G ∣ C (Δ ^ p) * q - (R + mvpolyPolyAevalDef_20 C0 * ρ) →
    G ∣ C (Δ ^ p) * qs - derivative G ^ p * ρ → G ∣ C (Δ ^ p) * aux_sym_626 - (R' + D.aux_decl_179 G ^ p * ρ) →
    (aux_sym_3382 p a N q qs aux_sym_626).IsWeightedHomogeneous (aux_sym_5807 (auxDef_11965 a N) p) (2 * N * aux_sym_6867 p a N) ∧
    hom a N (2 * N * Δ.natDegree) (C Δ) ^ p * aux_sym_3382 p a N q qs aux_sym_626 ∈
      Ideal.span {MvPolynomial.X (2, 0) ^ (2 * N * aux_sym_6867 p a N + 2 * N * aux_sym_5336 p N), mvpolyAlgHomDef_11 K (mvpolyPolySumDef_9 a N G), aux_sym_4170 p a N G C0} ∧
    ∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ (mvpolyAlgHomDef_11 K (mvpolyPolySumDef_9 a N G)) = 0 → MvPolynomial.eval ξ (aux_sym_4170 p a N G C0) = 0 →
      ξ (2, 0) ≠ 0 →
      aux_sym_7609 R (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) +
        aux_sym_7609 R' (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) *
          (MvPolynomial.eval ξ (lead p (2 * N) 0) / ξ (2, 0) ^ (p * (2 * N + 1))) ≠ 0 →
      MvPolynomial.eval ξ (aux_sym_3382 p a N q qs aux_sym_626) ≠ 0

def AuxNs5498 : Prop := ∀ (p : ℕ) (K : Type) [Field K] (a N T δ n : ℕ) (Δ : K[X]), Δ ≠ 0 → Δ.natDegree ≤ δ →
  (hom a N (2 * N * Δ.natDegree) (C Δ)).IsWeightedHomogeneous (aux_sym_5807 (auxDef_11965 a N) p) (2 * N * Δ.natDegree) ∧
  ∃ α β : aux_sym_1455 K, MvPolynomial.X (0, 0) ^ (T * δ + n) =
      α * hom a N (2 * N * Δ.natDegree) (C Δ) ^ T + β * MvPolynomial.X (2, 0) ^ (2 * N * n) ∧
    α.IsWeightedHomogeneous (aux_sym_5807 (auxDef_11965 a N) p) (2 * N * (T * δ + n - T * Δ.natDegree)) ∧
    β.IsWeightedHomogeneous (aux_sym_5807 (auxDef_11965 a N) p) (2 * N * (T * δ))

def AuxNs2666 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ω : Fin 3 → ℕ) (eg D κ δ T e : ℕ)
  (aux_sym_6643 aux_sym_3055 Q aux_sym_4818 : aux_sym_1455 K), ω 2 = 1 → derivationMvpolyDef_4 p K aux_sym_6643 ≠ 0 → derivationMvpolyDef_4 p K aux_sym_3055 = -(aux_sym_6643 ^ (p - 1) * derivationMvpolyDef_4 p K aux_sym_6643) →
  (derivationMvpolyDef_4 p K aux_sym_6643).IsWeightedHomogeneous (aux_sym_5807 ω p) eg → aux_sym_6643.IsWeightedHomogeneous (aux_sym_5807 ω p) (eg + ω 1) →
  aux_sym_3055.IsWeightedHomogeneous (aux_sym_5807 ω p) (p * (eg + ω 1)) → Q.IsWeightedHomogeneous (aux_sym_5807 ω p) D →
  aux_sym_4818.IsWeightedHomogeneous (aux_sym_5807 ω p) δ → aux_sym_4818 ^ p * Q ∈ Ideal.span {MvPolynomial.X (2, 0) ^ (D + κ), aux_sym_6643, aux_sym_3055} →
  e ≤ T * (D + κ) →
  ∃ P A aux_sym_5432 aux_sym_10280 : aux_sym_1455 K, P.IsWeightedHomogeneous (aux_sym_5807 ω p) (T * D + 2 * p * eg) ∧
    (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ aux_sym_6643 = 0 →
      MvPolynomial.eval ξ P = MvPolynomial.eval ξ (derivationMvpolyDef_4 p K aux_sym_6643) ^ (2 * p) * MvPolynomial.eval ξ Q ^ T) ∧
    aux_sym_4818 ^ (p * T) * P = A * MvPolynomial.X (2, 0) ^ e + aux_sym_5432 * aux_sym_6643 ^ p + aux_sym_10280 * aux_sym_3055 ∧
    A.IsWeightedHomogeneous (aux_sym_5807 ω p) (p * T * δ + (T * D + 2 * p * eg) - e) ∧
    aux_sym_5432.IsWeightedHomogeneous (aux_sym_5807 ω p) (p * T * δ + (T * D + 2 * p * eg) - p * (eg + ω 1)) ∧
    aux_sym_10280.IsWeightedHomogeneous (aux_sym_5807 ω p) (p * T * δ + (T * D + 2 * p * eg) - p * (eg + ω 1))

def AuxNs69 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
  (r : Fin 2 → WittVector p (AuxStruct4 K aux_decl_560)) (m : K) (P A aux_sym_5432 aux_sym_10280 : AuxStruct4 K aux_decl_560) (e n c k : ℕ), m ≠ 0 →
  (r 1).coeff 0 = MvPolynomial.C m -
    (MvPolynomial.X (aux_sym_1184 3 0) * MvPolynomial.X (aux_sym_1184 0 0) + MvPolynomial.X (aux_sym_1184 4 0) * MvPolynomial.X (aux_sym_1184 2 0)) →
  P ∈ submoduleDef_45 p aux_decl_560 K 1 c → A ∈ submoduleDef_45 p aux_decl_560 K 1 c → aux_sym_5432 ∈ submoduleDef_45 p aux_decl_560 K 1 c → aux_sym_10280 ∈ submoduleDef_45 p aux_decl_560 K 1 c →
  MvPolynomial.X (aux_sym_1184 2 0) ^ (p * e) * P =
    A * aux_sym_2528 p aux_decl_560 K (MvPolynomial.X 0) ^ (n + 1) + aux_sym_5432 * (r 0).coeff 0 ^ p + aux_sym_10280 * (r 0).coeff 1 →
  1 ≤ k → 2 * (n + 1 + e) + c ≤ k →
  P ∈ (Submodule.span K {aux_sym_2528 p aux_decl_560 K (MvPolynomial.X 0) ^ (n + 1)} ⊔ aux_sym_8787 p K 2 k r) * submoduleDef_45 p aux_decl_560 K 1 k

def AuxNs2275 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a N : ℕ) (G : (WittVector p K)[X][X])
  (m0 : WittVector p K) (ζ : Fin 5 → WittVector p K),
  (∀ i < 2, mvpolyAlgHomDef_21 K (aux_sym_10461 p K a N G i) = (wittMvpolyPrimeDef_32 p K a N G m0 0).coeff i) ∧
  (wittMvpolyPrimeDef_32 p K a N G m0 1).coeff 0 = MvPolynomial.C (aux_decl_983 m0) -
    (MvPolynomial.X (aux_sym_1184 3 0) * MvPolynomial.X (aux_sym_1184 0 0) + MvPolynomial.X (aux_sym_1184 4 0) * MvPolynomial.X (aux_sym_1184 2 0)) ∧
  (∀ P : aux_sym_1455 K, ev K aux_decl_560 ζ (mvpolyAlgHomDef_21 K P) = MvPolynomial.eval (wittCoeffDef_4 ζ) P) ∧
  (MvPolynomial.eval ζ (aux_sym_7793 a N G m0 0) = 0 → ∀ i < 2, MvPolynomial.eval (wittCoeffDef_4 ζ) (aux_sym_10461 p K a N G i) = 0) ∧
  (1 ≤ a → 1 ≤ N → ∀ (e : ℕ) (P : aux_sym_1455 K), P.IsWeightedHomogeneous (aux_sym_5807 (auxDef_11965 a N) p) e →
    mvpolyAlgHomDef_21 K P ∈ submoduleDef_45 p aux_decl_560 K (wt a N) ((e : ℝ) / (p * (2 * N))) ∧ mvpolyAlgHomDef_21 K P ∈ submoduleDef_45 p aux_decl_560 K 1 ((e : ℝ) / p)) ∧
  aux_sym_2528 p aux_decl_560 K (MvPolynomial.X 0) = mvpolyAlgHomDef_21 K (MvPolynomial.X (0, 0)) ^ p

def AuxNs5752 : Prop := polyPrimeEvalDef_2 → polyPrimeDef_5 → AuxNs339 → AuxNs3426 → AuxNs1244 → AuxNs5737 → AuxNs5498 → AuxNs2666 → AuxNs69 →
  AuxNs2275 → wittPrimeDef_9

end aux_sym_5167.AuxNs4750
