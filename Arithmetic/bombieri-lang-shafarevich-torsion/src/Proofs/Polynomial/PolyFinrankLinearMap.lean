import Proofs.Polynomial.PolyPrimeNorm

noncomputable section
namespace aux_sym_5167.D
open Polynomial

def aux_sym_7609 {K : Type} [Field K] (u : K[X][X]) (t0 s0 : K) : K := (u.eval (C s0)).eval t0

def aux_sym_6867 (p a N : ℕ) : ℕ := p * (a * N + 2)

def polyCoeffDef_57 : Prop := ∀ (K : Type) [Field K] (a N n : ℕ) (G u : K[X][X]) (hG : G.Monic), G.natDegree = N →
  aux_sym_7418 a (a * N : ℕ) G → aux_sym_7418 a (n : ℕ) u → ∀ i ≤ N,
    ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly.coeff (N - i)).natDegree ≤ i * n

def AuxNs506 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), AuxNs838 p a N G b c Δ → 12 * a * N ^ 2 < p →
  p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}) (AdjoinRoot.mk G (aux_decl_179 G ^ p)))))

def polyPrimeDef : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), AuxNs838 p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∃ q qs aux_sym_626 R R' : K[X][X], aux_sym_96 p G b c Δ q qs aux_sym_626 R R' ∧ aux_sym_10453 p a N ((aux_sym_5336 p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G ∣ R'

def polyPrimeEvalDef_2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), AuxNs838 p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ t0 s0 t1 : K, aux_sym_7609 G t0 s0 = 0 → Δ.eval t0 ≠ 0 →
    ∃ q qs aux_sym_626 R R' : K[X][X], aux_sym_96 p G b c Δ q qs aux_sym_626 R R' ∧ aux_sym_10453 p a N (aux_sym_5336 p N : ℤ) R R' ∧
      aux_sym_7609 R t0 s0 + aux_sym_7609 R' t0 s0 * t1 ≠ 0

def polyPrimeDef_2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), AuxNs838 p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ q qs aux_sym_626 R R' : K[X][X], aux_sym_96 p G b c Δ q qs aux_sym_626 R R' → aux_sym_10453 p a N 0 R R' →
    ∃ q' h_step_52909 h_step_31508 : K[X][X], aux_sym_96 p G b c Δ q' h_step_52909 h_step_31508 R R' ∧ aux_sym_7418 a (aux_sym_6867 p a N : ℕ) q' ∧
      aux_sym_7418 a ((aux_sym_6867 p a N : ℤ) - (a + 1) * p) h_step_52909 ∧ aux_sym_7418 a ((aux_sym_6867 p a N : ℤ) - 2 * p) h_step_31508

end aux_sym_5167.D
