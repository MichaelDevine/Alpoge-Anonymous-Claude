import Mathlib
import Proofs.Integration.IntegralMvpolyPoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566

open Metric Polynomial aux_sym_1422 aux_sym_1422.H

noncomputable section

def aux_sym_789 (z : ℂ) : Prop := 0 < z.im ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖
def aux_sym_5737 : Prop :=
  (∀ z : ℂ, 2 ≤ z.im → 2 * Real.pi * z.im - 10 ≤ Real.log ‖aux_sym_5590 z‖) ∧
  (∀ z : ℂ, 2 ≤ z.im → ‖aux_sym_5590 z‖ ≤ ‖deriv aux_sym_5590 z‖) ∧
  (∀ z ∈ AuxNs14, aux_sym_5590 z ≠ 0 → aux_sym_5590 z ≠ 1728 → deriv aux_sym_5590 z ≠ 0) ∧
  (∀ x : ℂ, ∃ z, aux_sym_789 z ∧ aux_sym_5590 z = x) ∧
  (∀ z ∈ AuxNs14, aux_sym_9486 z ≠ 0) ∧ DifferentiableOn ℂ aux_sym_9486 AuxNs14 ∧ ∀ z ∈ AuxNs14, ∀ e : ℤ, aux_sym_9486 (z + e) = aux_sym_9486 z
def aux_sym_8954 (G : ℂ[X][X]) (S : Finset ℂ) : Prop :=
  ∀ t, t ∉ S → (∀ l, G.coeff l ≠ 0 → (G.coeff l).eval t ≠ 0) ∧ evalEval t 0 G ≠ 0 ∧
    evalEval t 1728 G ≠ 0 ∧ ∀ y, evalEval t y G = 0 → evalEval t y (derivative G) ≠ 0
def mvpolyPolyEvalDef_2 {n : ℕ} (i k : Fin n) (G : ℂ[X][X]) : MvPolynomial (Fin n) ℂ :=
  G.eval₂ (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)).toRingHom (MvPolynomial.X k)
def aux_sym_4170 : Prop :=
  ∀ (n δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (i k : Fin n), p.IsPrime → AuxNs823 δ p → i ≠ k →
    (∀ a : ℂ, MvPolynomial.X i - MvPolynomial.C a ∉ p) →
    (∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ p) →
      ∃ (G : ℂ[X][X]) (S : Finset ℂ), polyComplexCoeffDef_2 δ G ∧ mvpolyPolyEvalDef_2 i k G ∈ p ∧ S.card ≤ 5 * (δ + 1) ^ 2 ∧
        aux_sym_8954 G S ∧ ∀ t : ℂ, G.map (evalRingHom t) ≠ 0
def aux_sym_10278 : Prop :=
  ∀ (Ω : Set ℂ) (Z : ℂ → ℂ → Prop), IsOpen Ω → Convex ℝ Ω →
    (∀ a ∈ Ω, ∃ r > 0, ball a r ⊆ Ω ∧ ∀ u ∈ ball a r, ∀ v, Z u v →
      ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball a r) ∧ s u = v ∧ ∀ w ∈ ball a r, Z w (s w)) →
    (∀ (O : Set ℂ) (s s' : ℂ → ℂ), IsOpen O → IsPreconnected O → O ⊆ Ω →
      DifferentiableOn ℂ s O → DifferentiableOn ℂ s' O → (∀ w ∈ O, Z w (s w)) →
      (∀ w ∈ O, Z w (s' w)) → (∃ u ∈ O, s u = s' u) → ∀ w ∈ O, s w = s' w) →
    ∀ u ∈ Ω, ∀ v, Z u v → ∃ s : ℂ → ℂ, DifferentiableOn ℂ s Ω ∧ s u = v ∧ ∀ w ∈ Ω, Z w (s w)
def polyMatrixComplexDef_3 : Prop :=
  ∀ (G : ℂ[X][X]) (S : Finset ℂ) (aux_sym_2464 : ℂ → ℂ) (Ω : Set ℂ) (β β' : ℂ → ℂ), aux_sym_8954 G S → IsOpen Ω →
    IsPreconnected Ω → DifferentiableOn ℂ aux_sym_2464 Ω → (∀ u ∈ Ω, aux_sym_2464 u ∉ S) → polyComplexDerivDef G aux_sym_2464 Ω β →
    polyComplexDerivDef G aux_sym_2464 Ω β' →
      ((∃ u ∈ Ω, β u = β' u) → ∀ u ∈ Ω, β u = β' u) ∧
      ((∃ u ∈ Ω, aux_sym_5590 (β u) = aux_sym_5590 (β' u)) →
        ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∀ u ∈ Ω, β' u = aux_sym_1354 γ (β u))
def convexPolyComplexDef_2 : Prop :=
  ∀ (G : ℂ[X][X]) (S : Finset ℂ) (aux_sym_2464 : ℂ → ℂ) (Ω : Set ℂ), aux_sym_8954 G S → IsOpen Ω → Convex ℝ Ω →
    DifferentiableOn ℂ aux_sym_2464 Ω → (∀ u ∈ Ω, aux_sym_2464 u ∉ S) → ∀ u ∈ Ω, ∀ z ∈ AuxNs14,
      evalEval (aux_sym_2464 u) (aux_sym_5590 z) G = 0 → ∃ β, polyComplexDerivDef G aux_sym_2464 Ω β ∧ β u = z
def aux_sym_7188 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (i : Fin n) (G : Fin n → ℂ[X][X]) (Ω : Set ℂ)
    (x : ℂ → Fin n → ℂ) (u₀ : ℂ), p.IsPrime → (∀ a : ℂ, MvPolynomial.X i - MvPolynomial.C a ∉ p) →
    (∀ k, k ≠ i → mvpolyPolyEvalDef_2 i k (G k) ∈ p) → IsOpen Ω → IsPreconnected Ω → u₀ ∈ Ω →
    (∀ k, DifferentiableOn ℂ (fun u => x u k) Ω) →
    (∀ k, k ≠ i → ∀ u ∈ Ω, evalEval (x u i) (x u k) (G k) = 0) →
    (∀ k, k ≠ i → evalEval (x u₀ i) (x u₀ k) (derivative (G k)) ≠ 0) → x u₀ ∈ mvpolyIdealComplexDef_50 p →
      ∀ u ∈ Ω, x u ∈ mvpolyIdealComplexDef_50 p
def matrixComplexDerivDef_18 : Prop :=
  (∀ (β : ℂ → ℂ) (c : ℂ) (R : ℝ), 0 < R → DifferentiableOn ℂ β (ball c R) →
    (∀ u ∈ ball c R, β u ∈ AuxNs14) → ‖deriv β c‖ ≤ 2 * (β c).im / R ∧
      ∀ u, ‖u - c‖ ≤ R / 2 → ‖β u - β c‖ ≤ 4 * (‖u - c‖ / R) * (β c).im) ∧
  (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ), aux_sym_789 z → ‖aux_sym_1354 γ z - z‖ ≤ z.im / 100 →
    ∃ e : ℤ, ∀ w ∈ AuxNs14, aux_sym_1354 (γ ^ 12) w = w + e) ∧
  ∀ (m : ℕ) (s u₀ : ℂ), 1 ≤ m → ∃ L : ℂ → ℂ,
    DifferentiableOn ℂ L (ball (s + aux_sym_2758 (m * u₀)) (‖aux_sym_2758 (m * u₀)‖ / 2)) ∧
    (∀ t ∈ ball (s + aux_sym_2758 (m * u₀)) (‖aux_sym_2758 (m * u₀)‖ / 2), s + aux_sym_2758 (m * L t) = t ∧
      ‖L t - u₀‖ ≤ ‖t - (s + aux_sym_2758 (m * u₀))‖ / ‖aux_sym_2758 (m * u₀)‖ / (4 * m)) ∧
    ∀ u, ‖u - u₀‖ ≤ 1 / (64 * m) → L (s + aux_sym_2758 (m * u)) = u ∧
      ‖aux_sym_2758 (m * u) - aux_sym_2758 (m * u₀)‖ ≤ ‖aux_sym_2758 (m * u₀)‖ / 4
def complexDef_165 (M : ℕ) (z : ℂ) : Prop := 1 / 2 ≤ z.im ∧ |z.re| ≤ T 3 M
def polyComplexDistDef_3 : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (c : ℂ) (ρ : ℝ) (β : ℂ → ℂ), aux_sym_6058 M → polyComplexCoeffDef_2 M G → aux_sym_8954 G S →
    0 < ρ → (∀ t ∈ ball c ρ, t ∉ S) → polyComplexDerivDef G id (ball c ρ) β →
    (∃ t ∈ ball c (ρ / T 3 M), aux_sym_789 (β t)) → ∀ t ∈ ball c (ρ / T 3 M), complexDef_165 M (β t)
def auxDef_7023 (M : ℕ) (s : ℂ) (u : ℂ) : ℂ := s + aux_sym_2758 (((12 * M.factorial : ℕ) : ℂ) * u)
def polyComplexFinsetDef : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (s : ℂ) (a b : ℝ) (β : ℂ → ℂ), aux_sym_6058 M → polyComplexCoeffDef_2 M G → aux_sym_8954 G S →
    (∀ u ∈ AuxStruct23 a b, auxDef_7023 M s u ∉ S) → polyComplexDerivDef G (auxDef_7023 M s) (AuxStruct23 a b) β →
    (∃ u ∈ aux_decl_607 a b 100, aux_sym_789 (β u)) → ∃ e : ℤ, ∀ u ∈ AuxStruct23 a b, β (u + 1) = β u + e
def polyComplexFinsetDef_4 : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (s : ℂ) (a b : ℝ) (β : ℂ → ℂ) (e : ℤ), aux_sym_6058 M → polyComplexCoeffDef_2 M G →
    aux_sym_8954 G S → (∀ u ∈ AuxStruct23 a b, auxDef_7023 M s u ∉ S) → polyComplexDerivDef G (auxDef_7023 M s) (AuxStruct23 a b) β →
    (∀ u ∈ AuxStruct23 a b, β (u + 1) = β u + e) → (∃ u ∈ aux_decl_607 a b ((M : ℝ) ^ 4), aux_sym_789 (β u)) →
      ∀ u ∈ aux_decl_607 a b ((M : ℝ) ^ 4), complexDef_165 M (β u)
def aux_sym_5247 : Prop :=
  ∀ (M : ℕ) (S aux_sym_4990 : Finset ℂ), aux_sym_6058 M → S.Nonempty → S.card ≤ M → (∀ t ∈ aux_sym_4990, t ∉ S) →
    ∃ (D : Finset (ℂ × ℝ)) (A : Finset (ℂ × ℝ × ℝ)), D.card ≤ M ^ 7 ∧ A.card ≤ M ^ 7 ∧
      (∀ d ∈ D, 0 < d.2 ∧ ∀ t ∈ ball d.1 d.2, t ∉ S) ∧
      (∀ a ∈ A, 0 < a.2.1 ∧ ∀ t, a.2.1 < ‖t - a.1‖ → ‖t - a.1‖ < a.2.2 → t ∉ S) ∧
      ∀ t ∈ aux_sym_4990, (∃ d ∈ D, t ∈ ball d.1 (d.2 / M)) ∨
        ∃ a ∈ A, a.2.1 * Real.exp M ≤ ‖t - a.1‖ ∧ ‖t - a.1‖ * Real.exp M ≤ a.2.2
def mvpolyComplexLogDef (M : ℕ) {n : ℕ} (S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (U : Set ℂ) : Prop :=
  ∀ (M' : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
    (Q : ∀ a, J a → MvPolynomial S₀ ℂ) (r η : ℝ), M ≤ M' → Fintype.card ι ≤ M' →
    (∀ a, Fintype.card (J a) ≤ M') → (∀ a α s, (Q a α).degreeOf s ≤ M') → (∀ a, ∃ α, Q a α ≠ 0) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      AuxNs2555 (fun a u α => MvPolynomial.eval (fun s : S₀ => β u s) (Q a α)) r η U
        (T 22 M' * r⁻¹ ^ 2 * Real.log (1 / η) ^ 2)
def AuxNs5022 {n : ℕ} (S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (Ω : Set ℂ) : Prop :=
  ∀ Q : MvPolynomial S₀ ℂ, Q ≠ 0 → ∃ u ∈ Ω, MvPolynomial.eval (fun s : S₀ => β u s) Q ≠ 0
def polyComplexDistDef_2 : Prop :=
  ∀ (M n : ℕ) (S₀ : Finset (Fin n)) (G : Fin n → ℂ[X][X]) (β : ℂ → Fin n → ℂ) (c : ℂ) (ρ : ℝ),
    aux_sym_6058 M → S₀.card ≤ 4 → 0 < ρ → (∀ k ∈ S₀, polyComplexCoeffDef_2 M (G k)) →
    (∀ k ∈ S₀, polyComplexDerivDef (G k) id (ball c ρ) (fun u => β u k)) →
    (∀ k ∈ S₀, ∀ u ∈ ball c ρ, aux_sym_5590 (β u k) ≠ 0 ∧ aux_sym_5590 (β u k) ≠ 1728) → AuxNs5022 S₀ β (ball c ρ) →
      mvpolyComplexLogDef M S₀ β (ball c (ρ / 16))
def polyComplexFinsetDef_2 : Prop :=
  ∀ (M n : ℕ) (S₀ : Finset (Fin n)) (G : Fin n → ℂ[X][X]) (β : ℂ → Fin n → ℂ) (s : ℂ) (a b : ℝ)
    (e : Fin n → ℤ), aux_sym_6058 M → S₀.card ≤ 4 → (∀ k ∈ S₀, polyComplexCoeffDef_2 M (G k)) →
    (∀ k ∈ S₀, polyComplexDerivDef (G k) (auxDef_7023 M s) (AuxStruct23 a b) (fun u => β u k)) →
    (∀ k ∈ S₀, ∀ u ∈ AuxStruct23 a b, β (u + 1) k = β u k + e k) →
    (∀ k ∈ S₀, ∀ u ∈ AuxStruct23 a b, aux_sym_5590 (β u k) ≠ 0 ∧ aux_sym_5590 (β u k) ≠ 1728) → AuxNs5022 S₀ β (AuxStruct23 a b) →
      mvpolyComplexLogDef M S₀ β (aux_decl_607 a b 2)
def AuxNs5389 : Prop :=
  ∀ (n : ℕ) (C : AuxStruct209 n) (S₀ : Finset (Fin n)) (Ω : Set ℂ) (β : ℂ → Fin n → ℂ) (i : Fin n),
    (∀ P : AuxStruct203 n, Over P C → Indep P S₀) → IsOpen Ω → IsPreconnected Ω →
    (∀ k, DifferentiableOn ℂ (fun u => β u k) Ω) → (∀ u ∈ Ω, ∀ k, β u k ∈ AuxNs14) →
    (∀ u ∈ Ω, aux_sym_3524 (β u) ∈ C.V) → (∀ k, k ∉ C.S → ∃ w, ∀ u ∈ Ω, β u k = w) →
    (∃ u ∈ Ω, ∃ u' ∈ Ω, aux_sym_5590 (β u i) ≠ aux_sym_5590 (β u' i)) → AuxNs5022 S₀ β Ω
structure AuxNs400 (M : ℕ) {n : ℕ} (C : AuxStruct209 n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) :
    Prop where
  mem : i ∈ C.S
  aux_sym_5294 : G i = X - Polynomial.C X
  fld_2530 : ∀ k ∈ C.S, polyComplexCoeffDef_2 M (G k)
  reg : ∀ k ∈ C.S, aux_sym_8954 (G k) S
  zero : ∀ k ∈ C.S, ∀ x ∈ C.V, evalEval (x i) (x k) (G k) = 0
  fib : ∀ k ∈ C.S, ∀ t : ℂ, (G k).map (evalRingHom t) ≠ 0
  ne : S.Nonempty
  card : S.card ≤ M ^ 4
  complex_fld_11 : ∀ (Ω : Set ℂ) (x : ℂ → Fin n → ℂ) (u₀ : ℂ), IsOpen Ω → IsPreconnected Ω → u₀ ∈ Ω →
    (∀ k, DifferentiableOn ℂ (fun u => x u k) Ω) →
    (∀ k ∈ C.S, ∀ u ∈ Ω, evalEval (x u i) (x u k) (G k) = 0) →
    (∀ k, k ∉ C.S → ∀ u ∈ Ω, x u k = C.c k) → x u₀ i ∉ S → x u₀ ∈ C.V → ∀ u ∈ Ω, x u ∈ C.V
def mvpolyIdealComplexDef_37 : Prop :=
  ∀ (M n δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (C : AuxStruct209 n) (i : Fin n), aux_sym_6058 M → n ≤ M →
    δ ≤ M → p.IsPrime → AuxNs823 δ p → C.V = mvpolyIdealComplexDef_50 p →
    (∀ k, k ∈ C.S ↔ ∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ p) → i ∈ C.S →
      ∃ G S, AuxNs400 M C i G S
def convexPolyComplexDef : Prop :=
  ∀ (M n : ℕ) (C : AuxStruct209 n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) (aux_sym_2464 : ℂ → ℂ)
    (Ω U : Set ℂ), aux_sym_6058 M → n ≤ M → AuxNs400 M C i G S → IsOpen Ω → Convex ℝ Ω → U ⊆ Ω →
    DifferentiableOn ℂ aux_sym_2464 Ω → (∀ u ∈ Ω, aux_sym_2464 u ∉ S) →
      ∃ AuxStruct50 : Finset (ℂ → Fin n → ℂ), AuxStruct50.card ≤ M ^ M ∧
        (∀ β ∈ AuxStruct50, (∀ k ∈ C.S, polyComplexDerivDef (G k) aux_sym_2464 Ω (fun u => β u k)) ∧
          (∀ k, k ∉ C.S → ∃ w, ∀ u, β u k = w) ∧ (∀ u ∈ Ω, aux_sym_3524 (β u) ∈ C.V) ∧
          ∃ u ∈ U, ∀ k, aux_sym_789 (β u k)) ∧
        ∀ x ∈ C.V, ∀ u ∈ U, x i = aux_sym_2464 u → ∃ β ∈ AuxStruct50, x = aux_sym_3524 (β u)
def complexFinsetDef (M : ℕ) {n : ℕ} (S S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (U : Set ℂ) : Prop :=
  (∀ u ∈ U, ∀ k, complexDef_165 M (β u k)) ∧ (∀ k, k ∉ S → ∃ w, ∀ u ∈ U, β u k = w) ∧ mvpolyComplexLogDef M S₀ β U
def AuxNs6006 : Prop :=
  ∀ (M n : ℕ) (C : AuxStruct209 n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) (S₀ : Finset (Fin n))
    (aux_sym_4990 : Finset (Fin n → ℂ)), aux_sym_6058 M → n ≤ M → AuxNs400 M C i G S → S₀ ⊆ C.S → S₀.card ≤ 4 →
    (∀ P : AuxStruct203 n, Over P C → Indep P S₀) → (∀ x ∈ aux_sym_4990, x ∈ C.V) →
      ∃ (aux_sym_1489 : Finset (Fin n → ℂ)) (Ps : Finset ((ℂ → Fin n → ℂ) × Set ℂ)),
        aux_sym_1489.card ≤ aux_sym_8248 5 M ∧ Ps.card ≤ aux_sym_8248 5 M ∧ (∀ P ∈ Ps, complexFinsetDef M C.S S₀ P.1 P.2) ∧
        ∀ x ∈ aux_sym_4990, x ∈ aux_sym_1489 ∨ ∃ P ∈ Ps, ∃ u ∈ P.2, x = aux_sym_3524 (P.1 u)

def mvpolyComplexFinsetDef_17 : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) (aux_sym_4990 : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (z δ : ℕ),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ aux_sym_4990, τ u k₀ = w) →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    (∀ u ∈ aux_sym_4990, ∀ k₀, 0 < (τ u k₀).im) →
    (∀ u ∈ aux_sym_4990, matrixDetComplexDef_46 (matrixDef_264 0 (x u)) (τ u i) (τ u k)) →
    (∀ u ∈ aux_sym_4990, matrixDetComplexDef_46 (matrixDef_264 1 (x u)) (τ u i') (τ u k')) →
    (i = k → ∀ u ∈ aux_sym_4990, matrixDef_149 (matrixDef_264 0 (x u))) → (i' = k' → ∀ u ∈ aux_sym_4990, matrixDef_149 (matrixDef_264 1 (x u))) →
    2 ≤ z → z ≤ 8 → 1 ≤ δ → AuxNs343 z δ (aux_sym_4990 : Set ℂ) x →
    ∀ J' : Finset (Fin 8), J'.card = z - 1 →
      ∃ Q : (Fin 8 → ℕ) → MvPolynomial (AuxNs78 S i k i' k') ℂ,
        (∃ α ∈ finsetDef_62 J' (8 * (2 ^ 39 * δ ^ 8)), Q α ≠ 0) ∧
        (∀ α s, (Q α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
        ∀ u ∈ aux_sym_4990, ∑ α ∈ finsetDef_62 J' (8 * (2 ^ 39 * δ ^ 8)),
          MvPolynomial.eval (fun s : AuxNs78 S i k i' k' => τ u s) (Q α) * aux_decl_790 (x u) α = 0
def complexCardDef_5 : Prop :=
  ∀ (M δ' m : ℕ) (ε : ℝ), aux_sym_6058 M → 1 ≤ δ' → δ' ≤ M → m ≤ M → 1 / (M : ℝ) ≤ ε →
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T₀ : ℕ) (U : Set ℂ)
      (c : (J' : finsetCardDef_90 (z - 1)) → ℂ → finsetDef_436 J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : finsetCardDef_90 (z - 1), Fintype.card (finsetDef_436 J'.1 δ') ≤ m) → aux_sym_8248 4 M ≤ T₀ →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ (T₀ : ℝ)) → auxDef_7513 z δ' c x U →
      aux_sym_371 c ((T₀ : ℝ) ^ (-ε) / T 3 M) ((T₀ : ℝ) ^ (-(2 * (auxDef_8821 δ' ε : ℝ) + 2))) U →
        AuxNs343 (z - 1) (auxDef_8821 δ' ε) U x
def AuxNs1124 : Prop :=
  ∀ (B X : ℝ) (z w : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ), 1 ≤ B → 1 ≤ X → 1 / 2 ≤ z.im → |z.re| ≤ B →
    1 / 2 ≤ w.im → |w.re| ≤ B → matrixDetComplexDef_46 g z w → (g.det : ℝ) ≤ X →
      ∀ a b, |(g a b : ℝ)| ≤ 100 * B ^ 2 * X ^ 2
def matrixDetComplexDef_33 : Prop :=
  ∀ (M n h : ℕ) (β : ℂ → Fin n → ℂ) (U : Set ℂ) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n),
    aux_sym_6058 M → 1 ≤ h → h ≤ M → complexFinsetDef M S (AuxNs78 S i k i' k') β U →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    ∀ X : ℝ, 1 ≤ X → ∀ aux_sym_4990 : Finset ℂ, (∀ u ∈ aux_sym_4990, u ∈ U ∧
      ∃ g g' : Matrix (Fin 2) (Fin 2) ℤ, (g.det : ℝ) ≤ X ∧ (g'.det : ℝ) ≤ X ∧
        matrixDetComplexDef_46 g (β u i) (β u k) ∧ matrixDetComplexDef_46 g' (β u i') (β u k') ∧
        (i = k → matrixDef_149 g) ∧ (i' = k' → matrixDef_149 g')) →
      (aux_sym_4990.card : ℝ) ≤ T 30 M * X ^ ((1 : ℝ) / h)
def auxDef_844 : Prop := mvpolyIdealComplexDef_37 → AuxNs6006 → matrixDetComplexDef_33 → mvpolyIdealComplexDef_27

def AuxNs4084 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B →
    ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
      (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (aux_sym_1422.C.aux_sym_3604 t) x → IsAlgebraic (aux_sym_1422.C.aux_sym_3604 t) y →
          (minpoly (aux_sym_1422.C.aux_sym_3604 t) x).natDegree ≤ m → (minpoly (aux_sym_1422.C.aux_sym_3604 t) y).natDegree ≤ m →
            ¬ complexDef_637 x → complexDef_349 N x y → (N : ℝ) ≤ (2 * A * m) ^ aux_sym_10288 B) ∧
        ∀ x : ℂ, IsAlgebraic (aux_sym_1422.C.aux_sym_3604 t) x → (minpoly (aux_sym_1422.C.aux_sym_3604 t) x).natDegree ≤ m → complexDef_637 x →
          AuxNs5915 ((2 * A * m) ^ aux_sym_10288 B) x ∧
            ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ (2 * A * m) ^ aux_sym_10288 B ∧ complexDef_349 N x x
def aux_sym_10149 : Prop := mvpolyIdealComplexDef_27 → AuxNs4084 → auxDef_2178 ∧ intermediateFieldMvpolyFinrankDef_2

end

end AuxNs1566
