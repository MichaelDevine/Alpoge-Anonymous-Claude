import Proofs.WittVector.WittNumberFieldMvpoly19

noncomputable section
namespace aux_sym_5167.D
open Polynomial

section
variable {K : Type} [Field K]
def aux_sym_7418 (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop := ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n
def aux_decl_179 (u : K[X][X]) : K[X][X] := u.sum fun i c => monomial i (derivative c)
def aux_decl_271 (G u : K[X][X]) : K[X][X] := derivative G * aux_decl_179 u - aux_decl_179 G * derivative u
abbrev aux_sym_5862 (p : ℕ) : K[X][X] := C (X ^ (p - 1))

structure AuxNs838 (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  monic : G.Monic
  deg : G.natDegree = N
  aux_sym_3521 : aux_sym_7418 a (a * N) G
  aux_sym_4779 : Irreducible G
  norm : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  aux_sym_3682 : Δ.natDegree = a * N * (N - 1)
  aux_sym_9191 : aux_sym_7418 a (a * (N - 1) * (N - 1)) b
  hb : G ∣ C Δ - b * derivative G
  aux_sym_1733 : aux_sym_7418 a (p * a * N) c
  cs : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  aux_sym_1771 : aux_decl_179 c = aux_decl_179 G ^ p * aux_sym_5862 p - G ^ (p - 1) * aux_decl_179 G
  R : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ → h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * aux_decl_179 G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

def aux_sym_96 (p : ℕ) (G b c : K[X][X]) (Δ : K[X]) (q qs aux_sym_626 R R' : K[X][X]) : Prop :=
  G ∣ C (Δ ^ p) * q - b ^ p * c * qs - R ∧ G ∣ C (Δ ^ p) * aux_sym_626 - b ^ p * aux_decl_179 G ^ p * qs - R'

def aux_sym_10453 (p a N : ℕ) (k : ℤ) (R R' : K[X][X]) : Prop :=
  aux_sym_7418 a ((p * (a * N * (N - 1)) : ℕ) - k) R ∧ aux_sym_7418 a ((p * (a * N * (N - 1)) : ℕ) - k - 2 * p) R'
end

def aux_sym_5336 (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

def auxDef_5949 : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), aux_sym_7418 a n u → aux_sym_7418 a m v → aux_sym_7418 a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), aux_sym_7418 a n u → aux_sym_7418 a n v → aux_sym_7418 a n (u + v) ∧ aux_sym_7418 a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → aux_sym_7418 a n u → aux_sym_7418 a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), aux_sym_7418 a n u → aux_sym_7418 a (n - 1) (aux_decl_179 u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), aux_sym_7418 a n u → aux_sym_7418 a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → aux_sym_7418 a (a * N) G → aux_sym_7418 a n u →
    aux_sym_7418 a n (u %ₘ G) ∧ aux_sym_7418 a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 → (aux_sym_7418 a (n + h.natDegree) (C h * u) ↔ aux_sym_7418 a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), aux_sym_7418 a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

def polyPrimeDef_8 : Prop := ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ) (G b c : K[X][X]) (Δ : K[X]),
  AuxNs838 p a N G b c Δ →
  (∀ q qs aux_sym_626 R R' : K[X][X], aux_sym_96 p G b c Δ q qs aux_sym_626 R R' →
    aux_sym_96 p G b c Δ (aux_decl_271 G q - derivative G * aux_sym_5862 p * aux_sym_626 + aux_decl_179 G * X ^ (p - 1) * qs) (aux_decl_271 G qs) (aux_decl_271 G aux_sym_626)
      (aux_decl_271 G R - derivative G * aux_sym_5862 p * R') (aux_decl_271 G R')) ∧
  (∀ w q qs aux_sym_626 R R' : K[X][X], aux_sym_96 p G b c Δ q qs aux_sym_626 R R' → aux_sym_96 p G b c Δ (w * q) (w * qs) (w * aux_sym_626) (w * R) (w * R')) ∧
  (∀ q qs aux_sym_626 R R' q₂ h_step_42025 h_step_31175 R₂ R₂' : K[X][X], aux_sym_96 p G b c Δ q qs aux_sym_626 R R' → aux_sym_96 p G b c Δ q₂ h_step_42025 h_step_31175 R₂ R₂' →
    aux_sym_96 p G b c Δ (q + q₂) (qs + h_step_42025) (aux_sym_626 + h_step_31175) (R + R₂) (R' + R₂')) ∧
  aux_sym_96 p G b c Δ 1 0 0 (C (Δ ^ p)) 0

def polyPrimeDef_11 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), AuxNs838 p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ R R' : K[X][X], ¬ G ∣ R' → ¬ G ∣ R' * aux_decl_271 G R - R * aux_decl_271 G R' - derivative G * aux_sym_5862 p * R' ^ 2

def polyDef_215 : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ → G₁.Monic → G₂.Monic →
  G.natDegree = N → aux_sym_7418 a (a * N : ℕ) G → aux_sym_7418 a (a * G₁.natDegree : ℕ) G₁ ∧ aux_sym_7418 a (a * G₂.natDegree : ℕ) G₂

end aux_sym_5167.D
