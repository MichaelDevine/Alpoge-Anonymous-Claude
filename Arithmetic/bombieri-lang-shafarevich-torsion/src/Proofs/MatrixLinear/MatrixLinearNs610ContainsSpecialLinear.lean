import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs610Abs436
import Proofs.MatrixLinear.ADiffOnDiff
import Proofs.MatrixLinear.HProd94
import Proofs.PolynomialRings.EMvpolyPoly906
import Proofs.ArtinGalois.CNatDegAbs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610

open Metric Polynomial PolynomialRingsNs360

noncomputable section

def ContainsSpecialLinear (M : ℕ) : Prop := 65536 ≤ M
def T (k M : ℕ) : ℝ := (absDef_436 k M : ℝ)

def IsCoeffNatDegNeZeroPred (e : ℕ) (P : ℂ[X][X]) : Prop :=
  P ≠ 0 ∧ P.natDegree ≤ e ∧ ∀ l, (P.coeff l).natDegree ≤ e
def WittSubspaceNs1056 (e : ℕ) (g : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ g (ball 0 1) ∧
    ∃ P, IsCoeffNatDegNeZeroPred e P ∧ ∀ t ∈ ball (0 : ℂ) 1, evalEval t (g t) P = 0
def matrixLinearDef_460 (e : ℕ) : ℝ := 2 ^ (10 * (e + 1) ^ 3)
def CoreArithmeticNs2236 (S : Finset ℂ) (d : ℝ) (t : ℂ) : Prop := ∀ s ∈ S, d ≤ ‖t - s‖

def IsMatrixLinearNeZeroPred36 : Prop :=
  (∀ e e' g, e ≤ e' → WittSubspaceNs1056 e g → WittSubspaceNs1056 e' g) ∧
  (∀ e g g', (∀ t ∈ ball (0 : ℂ) 1, g' t = g t) → WittSubspaceNs1056 e g → WittSubspaceNs1056 e g') ∧
  (∀ c : ℂ, WittSubspaceNs1056 1 (fun _ => c)) ∧
  (∀ e g (c : ℂ), 1 ≤ e → WittSubspaceNs1056 e g → WittSubspaceNs1056 e (fun t => c * g t)) ∧
  (∀ e g, WittSubspaceNs1056 e g → (∀ t ∈ ball (0 : ℂ) 1, g t ≠ 0) → WittSubspaceNs1056 e (fun t => (g t)⁻¹)) ∧
  ∀ e (P : ℂ[X][X]) (g : ℂ → ℂ) (c : ℂ) (ρ : ℝ), 0 < ρ → IsCoeffNatDegNeZeroPred e P →
    DifferentiableOn ℂ g (ball c ρ) → (∀ t ∈ ball c ρ, evalEval t (g t) P = 0) →
      WittSubspaceNs1056 e (fun t => g (c + ρ * t))
def IsDerivLePred2 : Prop :=
  ∀ e f g, 2 ≤ e → WittSubspaceNs1056 e f → WittSubspaceNs1056 e g →
    WittSubspaceNs1056 (e ^ 7) (fun t => f t + g t) ∧ WittSubspaceNs1056 (e ^ 7) (fun t => f t - g t) ∧
      WittSubspaceNs1056 (e ^ 7) (fun t => f t * g t) ∧ WittSubspaceNs1056 (e ^ 7) (deriv f)
def IsDiffOnDiffDerivNeZeroPred2 : Prop :=
  ∀ e (P : ℂ[X][X]) (g : ℂ → ℂ) (t : ℂ) (d : ℝ), 0 < d → IsCoeffNatDegNeZeroPred e P →
    DifferentiableOn ℂ g (ball t d) → (∀ w ∈ ball t d, evalEval w (g w) P = 0) →
    (∀ l, P.coeff l ≠ 0 → ∀ w ∈ ball t d, (P.coeff l).eval w ≠ 0) →
      ‖deriv g t‖ ≤ matrixLinearDef_460 e / d * ‖g t‖
def IsDerivCardNormExistsPred2 : Prop :=
  ∀ e g, WittSubspaceNs1056 e g → ∃ S : Finset ℂ, S.card ≤ e * (e + 1) ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → CoreArithmeticNs2236 S d t → ‖deriv g t‖ ≤ matrixLinearDef_460 e / d * ‖g t‖

def IsDiffDerivNormLePred {ι κ : Type} (U : ι → κ → ℂ → ℂ) (i : ι) (j : κ) : ι → κ → ℂ → ℂ :=
  fun a b t => U a b t * U i j t - U a j t * U i b t
def ArtinGaloisNs3078 {ι κ : Type} (C : ℝ) (t : ℂ) : ℕ → (ι → κ → ℂ → ℂ) → Prop
  | 0, U => ∀ a b, DifferentiableAt ℂ (U a b) t ∧ ‖deriv (U a b) t‖ ≤ C * ‖U a b t‖
  | k + 1, U => (∀ a b, DifferentiableAt ℂ (U a b) t ∧ ‖deriv (U a b) t‖ ≤ C * ‖U a b t‖) ∧
      ∀ i j, ArtinGaloisNs3078 C t k (IsDiffDerivNormLePred U i j)
def TensorLiouvilleNs172 : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n k : ℕ) (C : ℝ) (t : ℂ) (U : ι → κ → ℂ → ℂ) (d : ι → ℂ),
    0 ≤ C → Fintype.card ι ≤ k → Fintype.card κ ≤ n → ArtinGaloisNs3078 C t k U →
      ∃ (B₁ : ι → ι → ℂ) (B₂ : κ → κ → ℂ),
        (∀ a, ∑ a', ‖B₁ a a'‖ ≤ ((n : ℝ) + 2) ^ (k + 1) * C) ∧
        (∀ b, ∑ b', ‖B₂ b b'‖ ≤ ((n : ℝ) + 2) ^ (k + 1) * C) ∧
        ∀ a b, d a * deriv (U a b) t =
          ∑ a', B₁ a a' * (d a' * U a' b t) + ∑ b', d a * U a b' t * B₂ b' b
def CoreArithmeticNs2932 : Prop :=
  ∀ (κ : Type) [Fintype κ] (n r : ℕ) (v : ℕ → κ → ℂ → ℂ) (N : κ → κ → ℂ) (t : ℂ) (C : ℝ)
    (h : Fin r → ℂ), Fintype.card κ ≤ n → r ≤ n → 1 ≤ C → (∀ a b, ‖N a b‖ ≤ C) →
    (∀ i < r, ∀ b, v (i + 1) b t = deriv (v i b) t + ∑ a, v i a t * N a b) →
    ArtinGaloisNs3078 C t r (fun i : Fin r => v i) →
    LinearIndependent ℂ (fun i : Fin r => fun b => v i b t) →
    (∀ b, v r b t = ∑ i, h i * v i b t) →
      ∀ i, ‖h i‖ ≤ (2 ^ (10 * (n + 1) ^ 2) * C) ^ n
def CardNormStruct : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n k e : ℕ) (U : ι → κ → ℂ → ℂ), 2 ≤ e →
    Fintype.card ι ≤ n → Fintype.card κ ≤ n → (∀ a b, WittSubspaceNs1056 e (U a b)) →
      ∃ S : Finset ℂ, S.card ≤ (n ^ 2 + 1) ^ (k + 1) * (e ^ 49 ^ k + 1) ^ 2 ∧
        ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → CoreArithmeticNs2236 S d t →
          ArtinGaloisNs3078 (matrixLinearDef_460 (e ^ 49 ^ k) / d) t k U
def CoreArithmeticOneNs {κ : Type} [Fintype κ] (N : κ → κ → ℂ → ℂ) (Y : κ → ℂ → ℂ) : Prop :=
  ∀ a, DifferentiableOn ℂ (Y a) (ball 0 1) ∧
    ∀ t ∈ ball (0 : ℂ) 1, deriv (Y a) t = ∑ b, N a b t * Y b t
def IsNormSumLePred12 (M r : ℕ) (S : Finset ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 3 / 4 → CoreArithmeticNs2236 S d t →
    ‖iteratedDeriv r f t‖ ≤ ((M : ℝ) / d) ^ M * ∑ i ∈ Finset.range r, ‖iteratedDeriv i f t‖
def IsCardNormExistsPred2 {κ : Type} [Fintype κ] (M : ℕ) (N : κ → κ → ℂ → ℂ) : Prop :=
  Fintype.card κ ≤ M ∧ (∀ a b, WittSubspaceNs1056 M (N a b)) ∧ ∃ S : Finset ℂ, S.card ≤ M ∧
    ∀ d : ℝ, 0 < d → d ≤ 1 / 8 → ∀ t : ℂ, ‖t‖ ≤ 7 / 8 → CoreArithmeticNs2236 S d t → ∀ a b, ‖N a b t‖ ≤ M / d
def ArtinGaloisNs1022 : Prop :=
  ∀ (M : ℕ) (κ : Type) [Fintype κ] (N : κ → κ → ℂ → ℂ) (a₀ : κ), ContainsSpecialLinear M → IsCardNormExistsPred2 M N →
    ∃ (r : ℕ) (S : Finset ℂ), 1 ≤ r ∧ r ≤ M ∧ S.card ≤ absDef_436 6 M ∧
      ∀ Y, CoreArithmeticOneNs N Y → IsNormSumLePred12 (absDef_436 6 M) r S (Y a₀)
def IsDerivEqZeroPred10 (K q : ℝ) (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ) : Prop :=
  ∀ m : ℝ, (∀ t ∈ closedBall c (ρ / q), ‖f t‖ ≤ m) → ∀ t ∈ closedBall c ρ, ‖f t‖ ≤ K * m
def ArtinGaloisNs990 : Prop :=
  ∀ (M r : ℕ) (S : Finset ℂ) (f : ℂ → ℂ), ContainsSpecialLinear M → 1 ≤ r → r ≤ M → S.card ≤ M →
    DifferentiableOn ℂ f (ball 0 1) → IsNormSumLePred12 M r S f → IsDerivEqZeroPred10 (T 3 M) 32 f 0 (1 / 2)
def discrDef_14 (z : ℂ) : ℂ := ModularForm.discriminant (UpperHalfPlane.ofComplex z)
def ArtinGaloisNs32 (a b : ℂ) : Fin 2 → Fin 2 → ℂ := ![![0, a], ![-b / 144, a / 3 - b / 2]]
def IsDiffOnDiffDerivExistsPred2 : Prop :=
  ∀ β : ℂ → ℂ, DifferentiableOn ℂ β (ball 0 1) → (∀ t ∈ ball (0 : ℂ) 1, β t ∈ MatrixLinearNs4) →
    (∀ t ∈ ball (0 : ℂ) 1, artinGaloisDef_834 (β t) ≠ 0 ∧ artinGaloisDef_834 (β t) ≠ 1728) →
      ∃ Y Y' : Fin 2 → ℂ → ℂ,
        CoreArithmeticOneNs (fun a b t => ArtinGaloisNs32 (deriv (fun s => artinGaloisDef_834 (β s)) t / artinGaloisDef_834 (β t))
          (deriv (fun s => artinGaloisDef_834 (β s)) t / (artinGaloisDef_834 (β t) - 1728)) a b) Y ∧
        CoreArithmeticOneNs (fun a b t => ArtinGaloisNs32 (deriv (fun s => artinGaloisDef_834 (β s)) t / artinGaloisDef_834 (β t))
          (deriv (fun s => artinGaloisDef_834 (β s)) t / (artinGaloisDef_834 (β t) - 1728)) a b) Y' ∧
        ∀ t ∈ ball (0 : ℂ) 1, Y 0 t ^ 12 = discrDef_14 (β t) ∧ Y' 0 t = β t * Y 0 t
def IsCardProdExistsPred6 : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (N : ι → Fin 2 → Fin 2 → ℂ → ℂ), ContainsSpecialLinear M →
    Fintype.card ι ≤ M → (∀ j, IsCardNormExistsPred2 M (N j)) →
      ∃ N' : (ι → Fin 2) → (ι → Fin 2) → ℂ → ℂ, IsCardNormExistsPred2 (absDef_436 3 M) N' ∧
        ∀ Y : ι → Fin 2 → ℂ → ℂ, (∀ j, CoreArithmeticOneNs (N j) (Y j)) → CoreArithmeticOneNs N' (fun a t => ∏ j, Y j (a j) t)
def IsMvpolyPolyDiffOnEqZeroPred (G : ℂ[X][X]) (WittSubspaceNs282 : ℂ → ℂ) (Ω : Set ℂ) (β : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ β Ω ∧ (∀ u ∈ Ω, β u ∈ MatrixLinearNs4) ∧ ∀ u ∈ Ω, evalEval (WittSubspaceNs282 u) (artinGaloisDef_834 (β u)) G = 0
def mvpolyPolyProdDef_12 {ι : Type} [Fintype ι] (E : ℕ) (Q : MvPolynomial ι ℂ) (β : ι → ℂ → ℂ) (u : ℂ) : ℂ :=
  MvPolynomial.eval (fun k => β k u) Q * ∏ k, discrDef_14 (β k u) ^ E
def ArtinGaloisNs188 : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (G : ι → ℂ[X][X]) (β : ι → ℂ → ℂ) (c : ℂ) (ρ : ℝ)
    (Q : MvPolynomial ι ℂ), ContainsSpecialLinear M → Fintype.card ι ≤ 4 → 0 < ρ → (∀ k, IsCoeffNatDegNeZeroPred M (G k)) →
    (∀ k, IsMvpolyPolyDiffOnEqZeroPred (G k) id (ball c ρ) (β k)) →
    (∀ k, ∀ t ∈ ball c ρ, artinGaloisDef_834 (β k t) ≠ 0 ∧ artinGaloisDef_834 (β k t) ≠ 1728) → (∀ k, Q.degreeOf k ≤ M) →
      IsDerivEqZeroPred10 (T 14 M) 32 (mvpolyPolyProdDef_12 M Q β) c (ρ / 2)
def PolynomialRingsNs226 : Prop :=
  ∀ (M : ℕ) (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ), ContainsSpecialLinear M → 0 < ρ → DifferentiableOn ℂ f (ball c (2 * ρ)) →
    (∃ t ∈ closedBall c ρ, f t ≠ 0) → IsDerivEqZeroPred10 M 4 f c ρ → PolynomialRingsNs360.A.IsDiffOnDiffNormExistsPred M ((M : ℝ) ^ 3) ρ f c

def PolynomialRingsNs1990 : Prop :=
  ∀ (M μ : ℕ) (κ : ℝ), ContainsSpecialLinear M → μ ≤ M → 1 ≤ κ → κ ≤ M →
    ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
      (h_step_hyp_4124 : ℂ) (ρ r η : ℝ), Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) → 0 < ρ →
      (∀ a α, (∀ z ∈ ball h_step_hyp_4124 (3 * ρ), c a z α = 0) ∨
        ∀ ζ ∈ ball h_step_hyp_4124 (PolynomialRingsNs360.A.matrixLinearDef_20 μ κ * ρ), PolynomialRingsNs360.A.IsDiffOnDiffNormExistsPred μ κ ρ (fun z => c a z α) ζ) →
      (∀ a, ∃ α, ∃ z ∈ ball h_step_hyp_4124 (3 * ρ), c a z α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      CoreArithmeticNs1474 c r η (ball h_step_hyp_4124 (PolynomialRingsNs360.A.matrixLinearDef_20 μ κ * ρ / 2)) (T 3 M * r⁻¹ ^ 2 * Real.log (1 / η))
def MatrixLinearNs1474 : Prop :=
  (∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (P : ∀ a, J a → ℂ[X])
      (R r η : ℝ), ContainsSpecialLinear M → Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) →
      (∀ a α, (P a α).natDegree ≤ M) → (∀ a, ∃ α, P a α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      CoreArithmeticNs1474 (fun a u α => (P a α).eval u) r η (ball 0 R) (T 4 M * r⁻¹ ^ 2 * Real.log (1 / η))) ∧
  (∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
      (r η N : ℝ) (U : Set ℂ), r ≤ 1 / 4 → 0 ≤ η → η ≤ 1 / 4 →
      (∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - F a u‖ ≤ η / 8 * ‖F a u‖) →
      CoreArithmeticNs1474 F r (η / 2) U N → CoreArithmeticNs1474 c r η U N) ∧
  ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c F : ∀ a, ℂ → J a → ℂ)
      (r η N : ℝ) (U : Set ℂ), (∀ u ∈ U, ∀ a, ∃ l : ℂ, F a u = l • c a u) →
      CoreArithmeticNs1474 F r η U N → CoreArithmeticNs1474 c r η U N
def AbelianHeightsNs16 (α β : ℝ) : Set ℂ := {u | α < u.im ∧ u.im < β}
def IsMatrixLinearPropPred40 (α β L : ℝ) : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ α + L ≤ u.im ∧ u.im ≤ β - L}
def ConvexMeasureNs2114 (α β : ℝ) (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (AbelianHeightsNs16 α β) ∧ ∀ u ∈ AbelianHeightsNs16 α β, φ (u + 1) = φ u
def linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (φ : ℂ → ℂ) (y : ℝ) (k : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, φ (x + y * Complex.I) * complexAnalyticDef_42 (-(k : ℂ) * (x + y * Complex.I))
def AbelianHeightsNs94 : Prop :=
  ∀ (α β : ℝ) (φ : ℂ → ℂ), ConvexMeasureNs2114 α β φ → ∀ y, α < y → y < β →
    (∀ y', α < y' → y' < β → ∀ k, linear_recurrence_eq_zero_of_submodule_matrix_lem_4 φ y' k = linear_recurrence_eq_zero_of_submodule_matrix_lem_4 φ y k) ∧
    (∀ u ∈ AbelianHeightsNs16 α β, HasSum (fun k : ℤ => linear_recurrence_eq_zero_of_submodule_matrix_lem_4 φ y k * complexAnalyticDef_42 ((k : ℂ) * u)) (φ u)) ∧
    ∀ (k : ℤ) (w : ℂ) (m : ℝ), (k ≠ 0 ∨ w = 0) →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ‖φ (x + y * Complex.I) - w‖ ≤ m) →
        ‖linear_recurrence_eq_zero_of_submodule_matrix_lem_4 φ y k‖ * Real.exp (-2 * Real.pi * k * y) ≤ m
def IsSumExistsPred156 (d : ℕ) (α β : ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ φ : Fin (d + 1) → ℂ → ℂ, (∀ i, ConvexMeasureNs2114 α β (φ i)) ∧ ∀ u ∈ AbelianHeightsNs16 α β, f u = ∑ i : Fin (d + 1), u ^ (i : ℕ) * φ i u
def IsMatrixLinearLePred130 (M : ℕ) (α β ρ : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ u : ℂ, α + 1 ≤ u.im → u.im ≤ β - 1 → IsDerivEqZeroPred10 M 4 f u ρ
def matrixLinearDef_1158 (M : ℕ) : Finset ℤ := Finset.Icc (-((M : ℤ) ^ 3)) ((M : ℤ) ^ 3)
def sumDef_230 (M : ℕ) (P : ℤ → ℂ[X]) (u : ℂ) : ℂ := ∑ k ∈ matrixLinearDef_1158 M, (P k).eval u * complexAnalyticDef_42 ((k : ℂ) * u)
def IsLogNatDegNormExistsPred : Prop :=
  ∀ (M : ℕ) (α β ρ : ℝ) (f : ℂ → ℂ), ContainsSpecialLinear M → 1 / (M : ℝ) ≤ ρ → ρ ≤ 1 / 4 → IsSumExistsPred156 M α β f →
    IsMatrixLinearLePred130 M α β ρ f → ∃ P : ℤ → ℂ[X], (∀ k, (P k).natDegree ≤ M) ∧
      ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ u ∈ IsMatrixLinearPropPred40 α β ((M : ℝ) ^ 5 + Real.log (1 / η)), ∀ m : ℝ,
        (∀ w ∈ closedBall u (ρ / 4), ‖f w‖ ≤ m) →
          ∀ w ∈ closedBall u (ρ / 4), ‖f w - sumDef_230 M P w‖ ≤ η * m
def IsLogCardNatDegExistsPred : Prop :=
  ∀ (M : ℕ) (J : Type) [Fintype J] (P : J → ℤ → ℂ[X]) (η : ℝ), ContainsSpecialLinear M → Fintype.card J ≤ M →
    (∀ α k, (P α k).natDegree ≤ M) → (∃ α, ∃ k ∈ matrixLinearDef_1158 M, P α k ≠ 0) → 0 < η → η ≤ 1 →
      ∃ Y : Finset ℝ, Y.card ≤ M ^ 8 ∧ ∀ u : ℂ, 0 ≤ u.re → u.re ≤ 1 →
        (∀ y ∈ Y, (M : ℝ) ^ 5 + Real.log (1 / η) ≤ |u.im - y|) →
          ∃ k ∈ matrixLinearDef_1158 M, (fun α => (P α k).eval u) ≠ 0 ∧
            (∀ α, ‖sumDef_230 M (P α) u - (P α k).eval u * complexAnalyticDef_42 ((k : ℂ) * u)‖ ≤
              η * (‖fun α => (P α k).eval u‖ * ‖complexAnalyticDef_42 ((k : ℂ) * u)‖)) ∧
            ∀ α, ∀ w ∈ closedBall u 1, ‖sumDef_230 M (P α) w‖ ≤
              Real.exp ((M : ℝ) ^ 4) * (‖fun α => (P α k).eval u‖ * ‖complexAnalyticDef_42 ((k : ℂ) * u)‖)
def MatrixLinearNs848 : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
    (Ω U : Set ℂ) (z : ℂ) (R ρ r η : ℝ), ContainsSpecialLinear M → Fintype.card ι ≤ M →
    (∀ a, Fintype.card (J a) ≤ M) → IsOpen Ω → IsPreconnected Ω → 0 < ρ → 0 ≤ R →
    (∀ a α, DifferentiableOn ℂ (fun u => c a u α) Ω) → (∀ a, ∃ α, ∃ u ∈ Ω, c a u α ≠ 0) →
    U ⊆ closedBall z R → (∀ u ∈ U, ball u (3 * ρ) ⊆ Ω) →
    (∀ u ∈ U, ∀ ζ ∈ ball u ρ, ∀ a α, IsDerivEqZeroPred10 M 4 (fun w => c a w α) ζ ρ) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      CoreArithmeticNs1474 c r η U ((R / ρ + 1) ^ 2 * T 5 M * r⁻¹ ^ 2 * Real.log (1 / η))
def CoreArithmeticNs3086 : Prop :=
  ∀ (M : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)] (c : ∀ a, ℂ → J a → ℂ)
    (α β ρ r η : ℝ), ContainsSpecialLinear M → Fintype.card ι ≤ M → (∀ a, Fintype.card (J a) ≤ M) →
    1 / (M : ℝ) ≤ ρ → ρ ≤ 1 / 4 → (∀ a i, IsSumExistsPred156 M α β (fun u => c a u i)) →
    (∀ a i, IsMatrixLinearLePred130 M α β ρ (fun u => c a u i)) → (∀ a, ∃ i, ∃ u ∈ AbelianHeightsNs16 α β, c a u i ≠ 0) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      CoreArithmeticNs1474 c r η (IsMatrixLinearPropPred40 α β 2) (T 7 M * r⁻¹ ^ 2 * Real.log (1 / η) ^ 2)

end

end MatrixLinearNs610
