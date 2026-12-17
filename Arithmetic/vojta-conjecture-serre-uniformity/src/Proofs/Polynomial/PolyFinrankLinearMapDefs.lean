import Proofs.Polynomial.PolyFinrankLinearMap

noncomputable section
namespace aux_sym_5167.AuxNs4750
open Polynomial D

section
variable {K : Type} [Field K]
structure AuxNs838 (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  monic : G.Monic
  deg : G.natDegree = N
  aux_sym_3521 : aux_sym_7418 a (a * N) G
  aux_sym_4779 : Irreducible G
  norm : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  ne : Δ ≠ 0
  aux_sym_3682 : Δ.natDegree ≤ a * N * (N - 1)
  aux_sym_9191 : aux_sym_7418 a (a * (N - 1) * (N - 1)) b
  hb : G ∣ C Δ - b * derivative G
  aux_sym_1733 : aux_sym_7418 a (p * a * N) c
  cs : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  aux_sym_1771 : aux_decl_179 c = aux_decl_179 G ^ p * aux_sym_5862 p - G ^ (p - 1) * aux_decl_179 G
  R : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ → h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * aux_decl_179 G)) →
    h.natDegree + N < Δ.natDegree

def aux_sym_165 (p N : ℕ) : ℕ := p + (p + 2 * N - 1) / (2 * N)
def aux_sym_10453 (p a N : ℕ) (Δ : K[X]) (k : ℤ) (R R' : K[X][X]) : Prop :=
  aux_sym_7418 a ((p * Δ.natDegree : ℕ) - k) R ∧ aux_sym_7418 a ((p * Δ.natDegree : ℕ) - k - aux_sym_165 p N) R'
end

def aux_sym_5336 (p N : ℕ) : ℕ := (p + 8 * N - 1) / (8 * N)
def aux_sym_6867 (p a N : ℕ) : ℕ := p * (a * N * (N - 1) + a + 2)

def polyPrimeDef_8 : Prop := ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ) (G b c : K[X][X])
  (Δ : K[X]), AuxNs838 p a N G b c Δ →
  (∀ q qs aux_sym_626 R R' : K[X][X], aux_sym_96 p G b c Δ q qs aux_sym_626 R R' →
    aux_sym_96 p G b c Δ (aux_decl_271 G q - derivative G * aux_sym_5862 p * aux_sym_626 + aux_decl_179 G * X ^ (p - 1) * qs) (aux_decl_271 G qs) (aux_decl_271 G aux_sym_626)
      (aux_decl_271 G R - derivative G * aux_sym_5862 p * R') (aux_decl_271 G R')) ∧
  (∀ w q qs aux_sym_626 R R' : K[X][X], aux_sym_96 p G b c Δ q qs aux_sym_626 R R' → aux_sym_96 p G b c Δ (w * q) (w * qs) (w * aux_sym_626) (w * R) (w * R')) ∧
  (∀ q qs aux_sym_626 R R' q₂ h_step_42025 h_step_31175 R₂ R₂' : K[X][X], aux_sym_96 p G b c Δ q qs aux_sym_626 R R' → aux_sym_96 p G b c Δ q₂ h_step_42025 h_step_31175 R₂ R₂' →
    aux_sym_96 p G b c Δ (q + q₂) (qs + h_step_42025) (aux_sym_626 + h_step_31175) (R + R₂) (R' + R₂')) ∧
  aux_sym_96 p G b c Δ 1 0 0 (C (Δ ^ p)) 0

def polyPrimeDef_11 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), AuxNs838 p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ R R' : K[X][X], ¬ G ∣ R' → ¬ G ∣ R' * aux_decl_271 G R - R * aux_decl_271 G R' - derivative G * aux_sym_5862 p * R' ^ 2

def AuxNs506 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), AuxNs838 p a N G b c Δ → 30 * a * N ^ 2 < p →
  p * (N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)}) (AdjoinRoot.mk G (aux_decl_179 G ^ p)))))

def polyPrimeDef : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), AuxNs838 p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∃ q qs aux_sym_626 R R' : K[X][X], aux_sym_96 p G b c Δ q qs aux_sym_626 R R' ∧ aux_sym_10453 p a N Δ ((aux_sym_5336 p N + 2 * a * N : ℕ) : ℤ) R R' ∧ ¬ G ∣ R'
def auxDef_10720 : Prop := AuxNs506 → polyPrimeDef

def polyPrimeEvalDef_2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), AuxNs838 p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ t0 s0 t1 : K, aux_sym_7609 G t0 s0 = 0 → Δ.eval t0 ≠ 0 →
    ∃ q qs aux_sym_626 R R' : K[X][X], aux_sym_96 p G b c Δ q qs aux_sym_626 R R' ∧ aux_sym_10453 p a N Δ (aux_sym_5336 p N : ℤ) R R' ∧
      aux_sym_7609 R t0 s0 + aux_sym_7609 R' t0 s0 * t1 ≠ 0
def auxDef_14095 : Prop := polyPrimeDef → polyPrimeDef_8 → polyPrimeDef_11 → polyPrimeEvalDef_2

def polyPrimeDef_2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), AuxNs838 p a N G b c Δ → 30 * a * N ^ 2 < p →
  ∀ q qs aux_sym_626 R R' : K[X][X], aux_sym_96 p G b c Δ q qs aux_sym_626 R R' → aux_sym_10453 p a N Δ 0 R R' →
    ∃ q' h_step_52909 h_step_31508 : K[X][X], aux_sym_96 p G b c Δ q' h_step_52909 h_step_31508 R R' ∧ aux_sym_7418 a (aux_sym_6867 p a N : ℕ) q' ∧
      aux_sym_7418 a ((p * Δ.natDegree + a * (N - 1) : ℕ) : ℤ) h_step_52909 ∧ aux_sym_7418 a ((aux_sym_6867 p a N : ℤ) - 2 * p) h_step_31508

end aux_sym_5167.AuxNs4750
