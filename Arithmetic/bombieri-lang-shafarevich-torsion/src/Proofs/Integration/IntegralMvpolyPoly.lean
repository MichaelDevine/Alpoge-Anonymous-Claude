import Mathlib
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank4
import Proofs.Calculus.LinIndepComplexDeriv
import Proofs.MvPolynomial.MvpolyMatrixDet119
import Proofs.MvPolynomial.MvpolyIdealAlgHom4
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly52

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566

open Metric Polynomial aux_sym_1422

noncomputable section

def aux_sym_6058 (M : ℕ) : Prop := 65536 ≤ M
def T (k M : ℕ) : ℝ := (aux_sym_8248 k M : ℝ)

def polyComplexCoeffDef_2 (e : ℕ) (P : ℂ[X][X]) : Prop :=
  P ≠ 0 ∧ P.natDegree ≤ e ∧ ∀ l, (P.coeff l).natDegree ≤ e
def aux_sym_9507 (e : ℕ) (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (ball 0 1) ∧
    ∃ P, polyComplexCoeffDef_2 e P ∧ ∀ t ∈ ball (0 : ℂ) 1, evalEval t (g t) P = 0
def auxDef_4146 (e : ℕ) : ℝ := 2 ^ (10 * (e + 1) ^ 3)
def AuxNs3832 (S : Finset ℂ) (d : ℝ) (t : ℂ) : Prop := ∀ s ∈ S, d ≤ ‖t - s‖

def auxDef_7184 : Prop :=
  (∀ e e' g, e ≤ e' → aux_sym_9507 e g → aux_sym_9507 e' g) ∧
  (∀ e g g', (∀ t ∈ ball (0 : ℂ) 1, g' t = g t) → aux_sym_9507 e g → aux_sym_9507 e g') ∧
  (∀ c : ℂ, aux_sym_9507 1 (fun _ => c)) ∧
  (∀ e g (c : ℂ), 1 ≤ e → aux_sym_9507 e g → aux_sym_9507 e (fun t => c * g t)) ∧
  (∀ e g, aux_sym_9507 e g → (∀ t ∈ ball (0 : ℂ) 1, g t ≠ 0) → aux_sym_9507 e (fun t => (g t)⁻¹)) ∧
  ∀ e (P : ℂ[X][X]) (g : ℂ → ℂ) (c : ℂ) (ρ : ℝ), 0 < ρ → polyComplexCoeffDef_2 e P →
    DifferentiableOn ℂ g (ball c ρ) → (∀ t ∈ ball c ρ, evalEval t (g t) P = 0) →
      aux_sym_9507 e (fun t => g (c + ρ * t))
def auxDef_10614 : Prop :=
  ∀ e f g, 2 ≤ e → aux_sym_9507 e f → aux_sym_9507 e g →
    aux_sym_9507 (e ^ 7) (fun t => f t + g t) ∧ aux_sym_9507 (e ^ 7) (fun t => f t - g t) ∧
      aux_sym_9507 (e ^ 7) (fun t => f t * g t) ∧ aux_sym_9507 (e ^ 7) (deriv f)
def polyComplexDerivDef_4 : Prop :=
  ∀ e (P : ℂ[X][X]) (g : ℂ → ℂ) (t : ℂ) (d : ℝ), 0 < d → polyComplexCoeffDef_2 e P →
    DifferentiableOn ℂ g (ball t d) → (∀ w ∈ ball t d, evalEval w (g w) P = 0) →
    (∀ l, P.coeff l ≠ 0 → ∀ w ∈ ball t d, (P.coeff l).eval w ≠ 0) →
      ‖deriv g t‖ ≤ auxDef_4146 e / d * ‖g t‖
def complexDerivNormDef_15 : Prop :=
  ∀ e g, aux_sym_9507 e g → ∃ S : Finset ℂ, S.card ≤ e * (e + 1) ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → AuxNs3832 S d t → ‖deriv g t‖ ≤ auxDef_4146 e / d * ‖g t‖

def auxDef_13863 {ι κ : Type} (U : ι → κ → ℂ → ℂ) (i : ι) (j : κ) : ι → κ → ℂ → ℂ :=
  fun a b t => U a b t * U i j t - U a j t * U i b t
def AuxNs6688 {ι κ : Type} (C : ℝ) (t : ℂ) : ℕ → (ι → κ → ℂ → ℂ) → Prop
  | 0, U => ∀ a b, DifferentiableAt ℂ (U a b) t ∧ ‖deriv (U a b) t‖ ≤ C * ‖U a b t‖
  | k + 1, U => (∀ a b, DifferentiableAt ℂ (U a b) t ∧ ‖deriv (U a b) t‖ ≤ C * ‖U a b t‖) ∧
      ∀ i j, AuxNs6688 C t k (auxDef_13863 U i j)
def aux_sym_8725 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n k : ℕ) (C : ℝ) (t : ℂ) (U : ι → κ → ℂ → ℂ) (d : ι → ℂ),
    0 ≤ C → Fintype.card ι ≤ k → Fintype.card κ ≤ n → AuxNs6688 C t k U →
      ∃ (B₁ : ι → ι → ℂ) (B₂ : κ → κ → ℂ),
        (∀ a, ∑ a', ‖B₁ a a'‖ ≤ ((n : ℝ) + 2) ^ (k + 1) * C) ∧
        (∀ b, ∑ b', ‖B₂ b b'‖ ≤ ((n : ℝ) + 2) ^ (k + 1) * C) ∧
        ∀ a b, d a * deriv (U a b) t =
          ∑ a', B₁ a a' * (d a' * U a' b t) + ∑ b', d a * U a b' t * B₂ b' b
def aux_sym_7910 : Prop :=
  ∀ (κ : Type) [Fintype κ] (n r : ℕ) (v : ℕ → κ → ℂ → ℂ) (N : κ → κ → ℂ) (t : ℂ) (C : ℝ)
    (h : Fin r → ℂ), Fintype.card κ ≤ n → r ≤ n → 1 ≤ C → (∀ a b, ‖N a b‖ ≤ C) →
    (∀ i < r, ∀ b, v (i + 1) b t = deriv (v i b) t + ∑ a, v i a t * N a b) →
    AuxNs6688 C t r (fun i : Fin r => v i) →
    LinearIndependent ℂ (fun i : Fin r => fun b => v i b t) →
    (∀ b, v r b t = ∑ i, h i * v i b t) →
      ∀ i, ‖h i‖ ≤ (2 ^ (10 * (n + 1) ^ 2) * C) ^ n
def complexNormFinsetDef_13 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n k e : ℕ) (U : ι → κ → ℂ → ℂ), 2 ≤ e →
    Fintype.card ι ≤ n → Fintype.card κ ≤ n → (∀ a b, aux_sym_9507 e (U a b)) →
      ∃ S : Finset ℂ, S.card ≤ (n ^ 2 + 1) ^ (k + 1) * (e ^ 49 ^ k + 1) ^ 2 ∧
        ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → AuxNs3832 S d t →
          AuxNs6688 (auxDef_4146 (e ^ 49 ^ k) / d) t k U
def aux_sym_9970 {κ : Type} [Fintype κ] (N : κ → κ → ℂ → ℂ) (Y : κ → ℂ → ℂ) : Prop :=
  ∀ a, DifferentiableOn ℂ (Y a) (ball 0 1) ∧
    ∀ t ∈ ball (0 : ℂ) 1, deriv (Y a) t = ∑ b, N a b t * Y b t
def complexDerivNormDef_8 (M r : ℕ) (S : Finset ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 3 / 4 → AuxNs3832 S d t →
    ‖iteratedDeriv r f t‖ ≤ ((M : ℝ) / d) ^ M * ∑ i ∈ Finset.range r, ‖iteratedDeriv i f t‖
def complexNormFinsetDef_8 {κ : Type} [Fintype κ] (M : ℕ) (N : κ → κ → ℂ → ℂ) : Prop :=
  Fintype.card κ ≤ M ∧ (∀ a b, aux_sym_9507 M (N a b)) ∧ ∃ S : Finset ℂ, S.card ≤ M ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → AuxNs3832 S d t → ∀ a b, ‖N a b t‖ ≤ M / d
def AuxNs2366 : Prop :=
  ∀ (M : ℕ) (κ : Type) [Fintype κ] (N : κ → κ → ℂ → ℂ) (a₀ : κ), aux_sym_6058 M → complexNormFinsetDef_8 M N →
    ∃ (r : ℕ) (S : Finset ℂ), 1 ≤ r ∧ r ≤ M ∧ S.card ≤ aux_sym_8248 6 M ∧
      ∀ Y, aux_sym_9970 N Y → complexDerivNormDef_8 (aux_sym_8248 6 M) r S (Y a₀)
def auxDef_9118 (K q : ℝ) (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ) : Prop :=
  ∀ m : ℝ, (∀ t ∈ closedBall c (ρ / q), ‖f t‖ ≤ m) → ∀ t ∈ closedBall c ρ, ‖f t‖ ≤ K * m
def AuxNs2307 : Prop :=
  ∀ (M r : ℕ) (S : Finset ℂ) (f : ℂ → ℂ), aux_sym_6058 M → 1 ≤ r → r ≤ M → S.card ≤ M →
    DifferentiableOn ℂ f (ball 0 1) → complexDerivNormDef_8 M r S f → auxDef_9118 (T 3 M) 32 f 0 (1 / 2)
def aux_sym_9486 (z : ℂ) : ℂ := ModularForm.discriminant (UpperHalfPlane.ofComplex z)
def AuxNs197 (a b : ℂ) : Fin 2 → Fin 2 → ℂ := ![![0, a], ![-b / 144, a / 3 - b / 2]]
def complexDerivDistDef_6 : Prop :=
  ∀ β : ℂ → ℂ, DifferentiableOn ℂ β (ball 0 1) → (∀ t ∈ ball (0 : ℂ) 1, β t ∈ AuxNs14) →
    (∀ t ∈ ball (0 : ℂ) 1, aux_sym_5590 (β t) ≠ 0 ∧ aux_sym_5590 (β t) ≠ 1728) →
      ∃ Y Y' : Fin 2 → ℂ → ℂ,
        aux_sym_9970 (fun a b t => AuxNs197 (deriv (fun s => aux_sym_5590 (β s)) t / aux_sym_5590 (β t))
          (deriv (fun s => aux_sym_5590 (β s)) t / (aux_sym_5590 (β t) - 1728)) a b) Y ∧
        aux_sym_9970 (fun a b t => AuxNs197 (deriv (fun s => aux_sym_5590 (β s)) t / aux_sym_5590 (β t))
          (deriv (fun s => aux_sym_5590 (β s)) t / (aux_sym_5590 (β t) - 1728)) a b) Y' ∧
        ∀ t ∈ ball (0 : ℂ) 1, Y 0 t ^ 12 = aux_sym_9486 (β t) ∧ Y' 0 t = β t * Y 0 t
def complexCardProdDef : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (N : ι → Fin 2 → Fin 2 → ℂ → ℂ), aux_sym_6058 M →
    Fintype.card ι ≤ M → (∀ j, complexNormFinsetDef_8 M (N j)) →
      ∃ N' : (ι → Fin 2) → (ι → Fin 2) → ℂ → ℂ, complexNormFinsetDef_8 (aux_sym_8248 3 M) N' ∧
        ∀ Y : ι → Fin 2 → ℂ → ℂ, (∀ j, aux_sym_9970 (N j) (Y j)) → aux_sym_9970 N' (fun a t => ∏ j, Y j (a j) t)
def polyComplexDerivDef (G : ℂ[X][X]) (aux_sym_2464 : ℂ → ℂ) (Ω : Set ℂ) (β : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ β Ω ∧ (∀ u ∈ Ω, β u ∈ AuxNs14) ∧ ∀ u ∈ Ω, evalEval (aux_sym_2464 u) (aux_sym_5590 (β u)) G = 0
def aux_sym_3294 {ι : Type} [Fintype ι] (E : ℕ) (Q : MvPolynomial ι ℂ) (β : ι → ℂ → ℂ) (u : ℂ) : ℂ :=
  MvPolynomial.eval (fun k => β k u) Q * ∏ k, aux_sym_9486 (β k u) ^ E
def AuxNs674 : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (G : ι → ℂ[X][X]) (β : ι → ℂ → ℂ) (c : ℂ) (ρ : ℝ)
    (Q : MvPolynomial ι ℂ), aux_sym_6058 M → Fintype.card ι ≤ 4 → 0 < ρ → (∀ k, polyComplexCoeffDef_2 M (G k)) →
    (∀ k, polyComplexDerivDef (G k) id (ball c ρ) (β k)) →
    (∀ k, ∀ t ∈ ball c ρ, aux_sym_5590 (β k t) ≠ 0 ∧ aux_sym_5590 (β k t) ≠ 1728) → (∀ k, Q.degreeOf k ≤ M) →
      auxDef_9118 (T 14 M) 32 (aux_sym_3294 M Q β) c (ρ / 2)
def AuxNs760 : Prop :=
  ∀ (M : ℕ) (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ), aux_sym_6058 M → 0 < ρ → DifferentiableOn ℂ f (ball c (2 * ρ)) →
    (∃ t ∈ closedBall c ρ, f t ≠ 0) → auxDef_9118 M 4 f c ρ → aux_sym_1422.A.aux_sym_2685 M ((M : ℝ) ^ 3) ρ f c

def aux_sym_9435 : Prop :=
  ∀ (M μ : ℕ) (κ : ℝ), aux_sym_6058 M → μ ≤ M → 1 ≤ κ → κ ≤ M →
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (h_step_3633 : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball h_step_3633 (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball h_step_3633 (aux_sym_1422.A.aux_sym_153 μ κ * ρ), aux_sym_1422.A.aux_sym_2685 μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball h_step_3633 (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      AuxNs2555 c r η (ball h_step_3633 (aux_sym_1422.A.aux_sym_153 μ κ * ρ / 2)) (T 3 M * r⁻¹ ^ 2 * Real.log (1 / η))
def aux_sym_5670 : Prop :=
  (∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (P : ∀ a, J a → ℂ[X])
      (R r η : ℝ), aux_sym_6058 M → Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) →
      (∀ a α, (P a α).natDegree ≤ M) → (∀ a, ∃ α, P a α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      AuxNs2555 (fun a u α => (P a α).eval u) r η (ball 0 R) (T 4 M * r⁻¹ ^ 2 * Real.log (1 / η))) ∧
  (∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
      (r η N : ℝ) (U : Set ℂ), r ≤ 1 / 4 → 0 ≤ η → η ≤ 1 / 4 →
      (∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - F a u‖ ≤ η / 8 * ‖F a u‖) →
      AuxNs2555 F r (η / 2) U N → AuxNs2555 c r η U N) ∧
  ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
      (r η N : ℝ) (U : Set ℂ), (∀ u ∈ U, ∀ a, ∃ l : ℂ, F a u = l • c a u) →
      AuxNs2555 F r η U N → AuxNs2555 c r η U N
def AuxStruct23 (α β : ℝ) : Set ℂ := {u | α < u.im ∧ u.im < β}
def aux_decl_607 (α β L : ℝ) : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ α + L ≤ u.im ∧ u.im ≤ β - L}
def AuxStruct325 (α β : ℝ) (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (AuxStruct23 α β) ∧ ∀ u ∈ AuxStruct23 α β, φ (u + 1) = φ u
def aux_sym_3081 (φ : ℂ → ℂ) (y : ℝ) (k : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, φ (x + y * Complex.I) * aux_sym_2758 (-(k : ℂ) * (x + y * Complex.I))
def aux_sym_1518 : Prop :=
  ∀ (α β : ℝ) (φ : ℂ → ℂ), AuxStruct325 α β φ → ∀ y, α < y → y < β →
    (∀ y', α < y' → y' < β → ∀ k, aux_sym_3081 φ y' k = aux_sym_3081 φ y k) ∧
    (∀ u ∈ AuxStruct23 α β, HasSum (fun k : ℤ => aux_sym_3081 φ y k * aux_sym_2758 ((k : ℂ) * u)) (φ u)) ∧
    ∀ (k : ℤ) (w : ℂ) (m : ℝ), (k ≠ 0 ∨ w = 0) →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ‖φ (x + y * Complex.I) - w‖ ≤ m) →
        ‖aux_sym_3081 φ y k‖ * Real.exp (-2 * Real.pi * k * y) ≤ m
def aux_sym_10925 (d : ℕ) (α β : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ φ : Fin (d + 1) → ℂ → ℂ, (∀ i, AuxStruct325 α β (φ i)) ∧ ∀ u ∈ AuxStruct23 α β, f u = ∑ i : Fin (d + 1), u ^ (i : ℕ) * φ i u
def complexDef_521 (M : ℕ) (α β ρ : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ u : ℂ, α + 1 ≤ u.im → u.im ≤ β - 1 → auxDef_9118 M 4 f u ρ
def finsetDef_324 (M : ℕ) : Finset ℤ := Finset.Icc (-((M : ℤ) ^ 3)) ((M : ℤ) ^ 3)
def polyComplexEvalDef_3 (M : ℕ) (P : ℤ → ℂ[X]) (u : ℂ) : ℂ := ∑ k ∈ finsetDef_324 M, (P k).eval u * aux_sym_2758 ((k : ℂ) * u)
def polyComplexDistDef_4 : Prop :=
  ∀ (M : ℕ) (α β ρ : ℝ) (f : ℂ → ℂ), aux_sym_6058 M → 1 / (M : ℝ) ≤ ρ → ρ ≤ 1 / 4 → aux_sym_10925 M α β f →
    complexDef_521 M α β ρ f → ∃ P : ℤ → ℂ[X], (∀ k, (P k).natDegree ≤ M) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ u ∈ aux_decl_607 α β ((M : ℝ) ^ 5 + Real.log (1 / η)), ∀ m : ℝ,
        (∀ w ∈ closedBall u (ρ / 4), ‖f w‖ ≤ m) →
          ∀ w ∈ closedBall u (ρ / 4), ‖f w - polyComplexEvalDef_3 M P w‖ ≤ η * m
def polyComplexDistDef : Prop :=
  ∀ (M : ℕ) (J : Type) [Fintype J] (P : J → ℤ → ℂ[X]) (η : ℝ), aux_sym_6058 M → Fintype.card J ≤ M →
    (∀ α k, (P α k).natDegree ≤ M) → (∃ α, ∃ k ∈ finsetDef_324 M, P α k ≠ 0) → 0 < η → η ≤ 1 →
      ∃ Y : Finset ℝ, Y.card ≤ M ^ 8 ∧ ∀ u : ℂ, 0 ≤ u.re → u.re ≤ 1 →
        (∀ y ∈ Y, (M : ℝ) ^ 5 + Real.log (1 / η) ≤ |u.im - y|) →
          ∃ k ∈ finsetDef_324 M, (fun α => (P α k).eval u) ≠ 0 ∧
            (∀ α, ‖polyComplexEvalDef_3 M (P α) u - (P α k).eval u * aux_sym_2758 ((k : ℂ) * u)‖ ≤
              η * (‖fun α => (P α k).eval u‖ * ‖aux_sym_2758 ((k : ℂ) * u)‖)) ∧
            ∀ α, ∀ w ∈ closedBall u 1, ‖polyComplexEvalDef_3 M (P α) w‖ ≤
              Real.exp ((M : ℝ) ^ 4) * (‖fun α => (P α k).eval u‖ * ‖aux_sym_2758 ((k : ℂ) * u)‖)
def aux_sym_3077 : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
    (Ω U : Set ℂ) (z : ℂ) (R ρ r η : ℝ), aux_sym_6058 M → Fintype.card ι ≤ M →
    (∀ a, Fintype.card (J a) ≤ M) → IsOpen Ω → IsPreconnected Ω → 0 < ρ → 0 ≤ R →
    (∀ a α, DifferentiableOn ℂ (fun u => c a u α) Ω) → (∀ a, ∃ α, ∃ u ∈ Ω, c a u α ≠ 0) →
    U ⊆ closedBall z R → (∀ u ∈ U, ball u (3 * ρ) ⊆ Ω) →
    (∀ u ∈ U, ∀ ζ ∈ ball u ρ, ∀ a α, auxDef_9118 M 4 (fun w => c a w α) ζ ρ) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      AuxNs2555 c r η U ((R / ρ + 1) ^ 2 * T 5 M * r⁻¹ ^ 2 * Real.log (1 / η))
def aux_sym_8336 : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
    (α β ρ r η : ℝ), aux_sym_6058 M → Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) →
    1 / (M : ℝ) ≤ ρ → ρ ≤ 1 / 4 → (∀ a i, aux_sym_10925 M α β (fun u => c a u i)) →
    (∀ a i, complexDef_521 M α β ρ (fun u => c a u i)) → (∀ a, ∃ i, ∃ u ∈ AuxStruct23 α β, c a u i ≠ 0) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      AuxNs2555 c r η (aux_decl_607 α β 2) (T 7 M * r⁻¹ ^ 2 * Real.log (1 / η) ^ 2)

end

end AuxNs1566
