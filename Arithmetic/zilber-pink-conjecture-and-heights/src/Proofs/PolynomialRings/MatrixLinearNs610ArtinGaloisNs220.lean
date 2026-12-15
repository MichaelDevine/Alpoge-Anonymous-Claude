import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs610ContainsSpecialLinear

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610

open Metric Polynomial PolynomialRingsNs360 PolynomialRingsNs360.H

noncomputable section

def ArtinGaloisNs220 (z : ℂ) : Prop := 0 < z.im ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖
def CoreArithmeticNs2152 : Prop :=
  (∀ z : ℂ, 2 ≤ z.im → 2 * Real.pi * z.im - 10 ≤ Real.log ‖artinGaloisDef_834 z‖) ∧
  (∀ z : ℂ, 2 ≤ z.im → ‖artinGaloisDef_834 z‖ ≤ ‖deriv artinGaloisDef_834 z‖) ∧
  (∀ z ∈ MatrixLinearNs4, artinGaloisDef_834 z ≠ 0 → artinGaloisDef_834 z ≠ 1728 → deriv artinGaloisDef_834 z ≠ 0) ∧
  (∀ x : ℂ, ∃ z, ArtinGaloisNs220 z ∧ artinGaloisDef_834 z = x) ∧
  (∀ z ∈ MatrixLinearNs4, discrDef_14 z ≠ 0) ∧ DifferentiableOn ℂ discrDef_14 MatrixLinearNs4 ∧ ∀ z ∈ MatrixLinearNs4, ∀ e : ℤ, discrDef_14 (z + e) = discrDef_14 z
def MatrixLinearNs2330 (G : ℂ[X][X]) (S : Finset ℂ) : Prop :=
  ∀ t, t ∉ S → (∀ l, G.coeff l ≠ 0 → (G.coeff l).eval t ≠ 0) ∧ evalEval t 0 G ≠ 0 ∧
    evalEval t 1728 G ≠ 0 ∧ ∀ y, evalEval t y G = 0 → evalEval t y (derivative G) ≠ 0
def mvpolyPolyDef_430 {n : ℕ} (i k : Fin n) (G : ℂ[X][X]) : MvPolynomial (Fin n) ℂ :=
  G.eval₂ (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)).toRingHom (MvPolynomial.X k)
def CoreArithmeticNs1616 : Prop :=
  ∀ (n δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (i k : Fin n), p.IsPrime → PolynomialRingsDegreesNs δ p → i ≠ k →
    (∀ a : ℂ, MvPolynomial.X i - MvPolynomial.C a ∉ p) →
    (∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ p) →
      ∃ (G : ℂ[X][X]) (S : Finset ℂ), IsCoeffNatDegNeZeroPred δ G ∧ mvpolyPolyDef_430 i k G ∈ p ∧ S.card ≤ 5 * (δ + 1) ^ 2 ∧
        MatrixLinearNs2330 G S ∧ ∀ t : ℂ, G.map (evalRingHom t) ≠ 0
def CoreArithmeticNs3740 : Prop :=
  ∀ (Ω : Set ℂ) (Z : ℂ → ℂ → Prop), IsOpen Ω → Convex ℝ Ω →
    (∀ a ∈ Ω, ∃ r > 0, ball a r ⊆ Ω ∧ ∀ u ∈ ball a r, ∀ v, Z u v →
      ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball a r) ∧ s u = v ∧ ∀ w ∈ ball a r, Z w (s w)) →
    (∀ (O : Set ℂ) (s s' : ℂ → ℂ), IsOpen O → IsPreconnected O → O ⊆ Ω →
      DifferentiableOn ℂ s O → DifferentiableOn ℂ s' O → (∀ w ∈ O, Z w (s w)) →
      (∀ w ∈ O, Z w (s' w)) → (∃ u ∈ O, s u = s' u) → ∀ w ∈ O, s w = s' w) →
    ∀ u ∈ Ω, ∀ v, Z u v → ∃ s : ℂ → ℂ, DifferentiableOn ℂ s Ω ∧ s u = v ∧ ∀ w ∈ Ω, Z w (s w)
def IsDiffOnDiffMatrixExistsPred2 : Prop :=
  ∀ (G : ℂ[X][X]) (S : Finset ℂ) (WittSubspaceNs282 : ℂ → ℂ) (Ω : Set ℂ) (β β' : ℂ → ℂ), MatrixLinearNs2330 G S → IsOpen Ω →
    IsPreconnected Ω → DifferentiableOn ℂ WittSubspaceNs282 Ω → (∀ u ∈ Ω, WittSubspaceNs282 u ∉ S) → IsMvpolyPolyDiffOnEqZeroPred G WittSubspaceNs282 Ω β →
    IsMvpolyPolyDiffOnEqZeroPred G WittSubspaceNs282 Ω β' →
      ((∃ u ∈ Ω, β u = β' u) → ∀ u ∈ Ω, β u = β' u) ∧
      ((∃ u ∈ Ω, artinGaloisDef_834 (β u) = artinGaloisDef_834 (β' u)) →
        ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ, ∀ u ∈ Ω, β' u = artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ (β u))
def IsDiffOnDiffConvexExistsPred2 : Prop :=
  ∀ (G : ℂ[X][X]) (S : Finset ℂ) (WittSubspaceNs282 : ℂ → ℂ) (Ω : Set ℂ), MatrixLinearNs2330 G S → IsOpen Ω → Convex ℝ Ω →
    DifferentiableOn ℂ WittSubspaceNs282 Ω → (∀ u ∈ Ω, WittSubspaceNs282 u ∉ S) → ∀ u ∈ Ω, ∀ z ∈ MatrixLinearNs4,
      evalEval (WittSubspaceNs282 u) (artinGaloisDef_834 z) G = 0 → ∃ β, IsMvpolyPolyDiffOnEqZeroPred G WittSubspaceNs282 Ω β ∧ β u = z
def PolynomialRingsNs1568 : Prop :=
  ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (i : Fin n) (G : Fin n → ℂ[X][X]) (Ω : Set ℂ)
    (x : ℂ → Fin n → ℂ) (u₀ : ℂ), p.IsPrime → (∀ a : ℂ, MvPolynomial.X i - MvPolynomial.C a ∉ p) →
    (∀ k, k ≠ i → mvpolyPolyDef_430 i k (G k) ∈ p) → IsOpen Ω → IsPreconnected Ω → u₀ ∈ Ω →
    (∀ k, DifferentiableOn ℂ (fun u => x u k) Ω) →
    (∀ k, k ≠ i → ∀ u ∈ Ω, evalEval (x u i) (x u k) (G k) = 0) →
    (∀ k, k ≠ i → evalEval (x u₀ i) (x u₀ k) (derivative (G k)) ≠ 0) → x u₀ ∈ mvpolyPolyDef_1024 p →
      ∀ u ∈ Ω, x u ∈ mvpolyPolyDef_1024 p
def IsDiffOnDiffMatrixExistsPred : Prop :=
  (∀ (β : ℂ → ℂ) (c : ℂ) (R : ℝ), 0 < R → DifferentiableOn ℂ β (ball c R) →
    (∀ u ∈ ball c R, β u ∈ MatrixLinearNs4) → ‖deriv β c‖ ≤ 2 * (β c).im / R ∧
      ∀ u, ‖u - c‖ ≤ R / 2 → ‖β u - β c‖ ≤ 4 * (‖u - c‖ / R) * (β c).im) ∧
  (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ), ArtinGaloisNs220 z → ‖artin_galois_eq_zero_of_mvpoly_poly_lem_20 γ z - z‖ ≤ z.im / 100 →
    ∃ e : ℤ, ∀ w ∈ MatrixLinearNs4, artin_galois_eq_zero_of_mvpoly_poly_lem_20 (γ ^ 12) w = w + e) ∧
  ∀ (m : ℕ) (s u₀ : ℂ), 1 ≤ m → ∃ L : ℂ → ℂ,
    DifferentiableOn ℂ L (ball (s + complexAnalyticDef_42 (m * u₀)) (‖complexAnalyticDef_42 (m * u₀)‖ / 2)) ∧
    (∀ t ∈ ball (s + complexAnalyticDef_42 (m * u₀)) (‖complexAnalyticDef_42 (m * u₀)‖ / 2), s + complexAnalyticDef_42 (m * L t) = t ∧
      ‖L t - u₀‖ ≤ ‖t - (s + complexAnalyticDef_42 (m * u₀))‖ / ‖complexAnalyticDef_42 (m * u₀)‖ / (4 * m)) ∧
    ∀ u, ‖u - u₀‖ ≤ 1 / (64 * m) → L (s + complexAnalyticDef_42 (m * u)) = u ∧
      ‖complexAnalyticDef_42 (m * u) - complexAnalyticDef_42 (m * u₀)‖ ≤ ‖complexAnalyticDef_42 (m * u₀)‖ / 4
def IsAbsLePred56 (M : ℕ) (z : ℂ) : Prop := 1 / 2 ≤ z.im ∧ |z.re| ≤ T 3 M
def IsPolynomialRingsExistsPred368 : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (c : ℂ) (ρ : ℝ) (β : ℂ → ℂ), ContainsSpecialLinear M → IsCoeffNatDegNeZeroPred M G → MatrixLinearNs2330 G S →
    0 < ρ → (∀ t ∈ ball c ρ, t ∉ S) → IsMvpolyPolyDiffOnEqZeroPred G id (ball c ρ) β →
    (∃ t ∈ ball c (ρ / T 3 M), ArtinGaloisNs220 (β t)) → ∀ t ∈ ball c (ρ / T 3 M), IsAbsLePred56 M (β t)
def polynomialRingsDef_620 (M : ℕ) (s : ℂ) (u : ℂ) : ℂ := s + complexAnalyticDef_42 (((12 * M.factorial : ℕ) : ℂ) * u)
def IsPolynomialRingsExistsPred28 : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (s : ℂ) (a b : ℝ) (β : ℂ → ℂ), ContainsSpecialLinear M → IsCoeffNatDegNeZeroPred M G → MatrixLinearNs2330 G S →
    (∀ u ∈ AbelianHeightsNs16 a b, polynomialRingsDef_620 M s u ∉ S) → IsMvpolyPolyDiffOnEqZeroPred G (polynomialRingsDef_620 M s) (AbelianHeightsNs16 a b) β →
    (∃ u ∈ IsMatrixLinearPropPred40 a b 100, ArtinGaloisNs220 (β u)) → ∃ e : ℤ, ∀ u ∈ AbelianHeightsNs16 a b, β (u + 1) = β u + e
def IsPolynomialRingsExistsPred290 : Prop :=
  ∀ (M : ℕ) (G : ℂ[X][X]) (S : Finset ℂ) (s : ℂ) (a b : ℝ) (β : ℂ → ℂ) (e : ℤ), ContainsSpecialLinear M → IsCoeffNatDegNeZeroPred M G →
    MatrixLinearNs2330 G S → (∀ u ∈ AbelianHeightsNs16 a b, polynomialRingsDef_620 M s u ∉ S) → IsMvpolyPolyDiffOnEqZeroPred G (polynomialRingsDef_620 M s) (AbelianHeightsNs16 a b) β →
    (∀ u ∈ AbelianHeightsNs16 a b, β (u + 1) = β u + e) → (∃ u ∈ IsMatrixLinearPropPred40 a b ((M : ℝ) ^ 4), ArtinGaloisNs220 (β u)) →
      ∀ u ∈ IsMatrixLinearPropPred40 a b ((M : ℝ) ^ 4), IsAbsLePred56 M (β u)
def MatrixLinearNs1368 : Prop :=
  ∀ (M : ℕ) (S MatrixLinearNs1282 : Finset ℂ), ContainsSpecialLinear M → S.Nonempty → S.card ≤ M → (∀ t ∈ MatrixLinearNs1282, t ∉ S) →
    ∃ (D : Finset (ℂ × ℝ)) (A : Finset (ℂ × ℝ × ℝ)), D.card ≤ M ^ 7 ∧ A.card ≤ M ^ 7 ∧
      (∀ d ∈ D, 0 < d.2 ∧ ∀ t ∈ ball d.1 d.2, t ∉ S) ∧
      (∀ a ∈ A, 0 < a.2.1 ∧ ∀ t, a.2.1 < ‖t - a.1‖ → ‖t - a.1‖ < a.2.2 → t ∉ S) ∧
      ∀ t ∈ MatrixLinearNs1282, (∃ d ∈ D, t ∈ ball d.1 (d.2 / M)) ∨
        ∃ a ∈ A, a.2.1 * Real.exp M ≤ ‖t - a.1‖ ∧ ‖t - a.1‖ * Real.exp M ≤ a.2.2
def IsMvpolyPolyLogExistsPred2 (M : ℕ) {n : ℕ} (S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (U : Set ℂ) : Prop :=
  ∀ (M' : ℕ) (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
    (Q : ∀ a, J a → MvPolynomial S₀ ℂ) (r η : ℝ), M ≤ M' → Fintype.card ι ≤ M' →
    (∀ a, Fintype.card (J a) ≤ M') → (∀ a α s, (Q a α).degreeOf s ≤ M') → (∀ a, ∃ α, Q a α ≠ 0) →
    0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 →
      CoreArithmeticNs1474 (fun a u α => MvPolynomial.eval (fun s : S₀ => β u s) (Q a α)) r η U
        (T 22 M' * r⁻¹ ^ 2 * Real.log (1 / η) ^ 2)
def MatrixLinearNs2034 {n : ℕ} (S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (Ω : Set ℂ) : Prop :=
  ∀ Q : MvPolynomial S₀ ℂ, Q ≠ 0 → ∃ u ∈ Ω, MvPolynomial.eval (fun s : S₀ => β u s) Q ≠ 0
def IsCardNeZeroPred14 : Prop :=
  ∀ (M n : ℕ) (S₀ : Finset (Fin n)) (G : Fin n → ℂ[X][X]) (β : ℂ → Fin n → ℂ) (c : ℂ) (ρ : ℝ),
    ContainsSpecialLinear M → S₀.card ≤ 4 → 0 < ρ → (∀ k ∈ S₀, IsCoeffNatDegNeZeroPred M (G k)) →
    (∀ k ∈ S₀, IsMvpolyPolyDiffOnEqZeroPred (G k) id (ball c ρ) (fun u => β u k)) →
    (∀ k ∈ S₀, ∀ u ∈ ball c ρ, artinGaloisDef_834 (β u k) ≠ 0 ∧ artinGaloisDef_834 (β u k) ≠ 1728) → MatrixLinearNs2034 S₀ β (ball c ρ) →
      IsMvpolyPolyLogExistsPred2 M S₀ β (ball c (ρ / 16))
def IsCardNeZeroPred4 : Prop :=
  ∀ (M n : ℕ) (S₀ : Finset (Fin n)) (G : Fin n → ℂ[X][X]) (β : ℂ → Fin n → ℂ) (s : ℂ) (a b : ℝ)
    (e : Fin n → ℤ), ContainsSpecialLinear M → S₀.card ≤ 4 → (∀ k ∈ S₀, IsCoeffNatDegNeZeroPred M (G k)) →
    (∀ k ∈ S₀, IsMvpolyPolyDiffOnEqZeroPred (G k) (polynomialRingsDef_620 M s) (AbelianHeightsNs16 a b) (fun u => β u k)) →
    (∀ k ∈ S₀, ∀ u ∈ AbelianHeightsNs16 a b, β (u + 1) k = β u k + e k) →
    (∀ k ∈ S₀, ∀ u ∈ AbelianHeightsNs16 a b, artinGaloisDef_834 (β u k) ≠ 0 ∧ artinGaloisDef_834 (β u k) ≠ 1728) → MatrixLinearNs2034 S₀ β (AbelianHeightsNs16 a b) →
      IsMvpolyPolyLogExistsPred2 M S₀ β (IsMatrixLinearPropPred40 a b 2)
def CoreArithmeticNs3146 : Prop :=
  ∀ (n : ℕ) (C : CoreArithmeticNs2430 n) (S₀ : Finset (Fin n)) (Ω : Set ℂ) (β : ℂ → Fin n → ℂ) (i : Fin n),
    (∀ P : ArtinGaloisNs1844 n, Over P C → Indep P S₀) → IsOpen Ω → IsPreconnected Ω →
    (∀ k, DifferentiableOn ℂ (fun u => β u k) Ω) → (∀ u ∈ Ω, ∀ k, β u k ∈ MatrixLinearNs4) →
    (∀ u ∈ Ω, artinGaloisDef_534 (β u) ∈ C.V) → (∀ k, k ∉ C.S → ∃ w, ∀ u ∈ Ω, β u k = w) →
    (∃ u ∈ Ω, ∃ u' ∈ Ω, artinGaloisDef_834 (β u i) ≠ artinGaloisDef_834 (β u' i)) → MatrixLinearNs2034 S₀ β Ω
structure ArtinGaloisNs80 (M : ℕ) {n : ℕ} (C : CoreArithmeticNs2430 n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) :
    Prop where
  mem : i ∈ C.S
  ArtinGaloisNs1534 : G i = X - Polynomial.C X
  h_mem_hyp_3718 : ∀ k ∈ C.S, IsCoeffNatDegNeZeroPred M (G k)
  reg : ∀ k ∈ C.S, MatrixLinearNs2330 (G k) S
  zero : ∀ k ∈ C.S, ∀ x ∈ C.V, evalEval (x i) (x k) (G k) = 0
  fib : ∀ k ∈ C.S, ∀ t : ℂ, (G k).map (evalRingHom t) ≠ 0
  ne : S.Nonempty
  card : S.card ≤ M ^ 4
  h_step_hyp_39944 : ∀ (Ω : Set ℂ) (x : ℂ → Fin n → ℂ) (u₀ : ℂ), IsOpen Ω → IsPreconnected Ω → u₀ ∈ Ω →
    (∀ k, DifferentiableOn ℂ (fun u => x u k) Ω) →
    (∀ k ∈ C.S, ∀ u ∈ Ω, evalEval (x u i) (x u k) (G k) = 0) →
    (∀ k, k ∉ C.S → ∀ u ∈ Ω, x u k = C.c k) → x u₀ i ∉ S → x u₀ ∈ C.V → ∀ u ∈ Ω, x u ∈ C.V
def IsMvpolyPolyIdealIffPred14 : Prop :=
  ∀ (M n δ : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)) (C : CoreArithmeticNs2430 n) (i : Fin n), ContainsSpecialLinear M → n ≤ M →
    δ ≤ M → p.IsPrime → PolynomialRingsDegreesNs δ p → C.V = mvpolyPolyDef_1024 p →
    (∀ k, k ∈ C.S ↔ ∀ a : ℂ, MvPolynomial.X k - MvPolynomial.C a ∉ p) → i ∈ C.S →
      ∃ G S, ArtinGaloisNs80 M C i G S
def IsDiffOnDiffConvexExistsPred : Prop :=
  ∀ (M n : ℕ) (C : CoreArithmeticNs2430 n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) (WittSubspaceNs282 : ℂ → ℂ)
    (Ω U : Set ℂ), ContainsSpecialLinear M → n ≤ M → ArtinGaloisNs80 M C i G S → IsOpen Ω → Convex ℝ Ω → U ⊆ Ω →
    DifferentiableOn ℂ WittSubspaceNs282 Ω → (∀ u ∈ Ω, WittSubspaceNs282 u ∉ S) →
      ∃ ComplexAnalyticNs18 : Finset (ℂ → Fin n → ℂ), ComplexAnalyticNs18.card ≤ M ^ M ∧
        (∀ β ∈ ComplexAnalyticNs18, (∀ k ∈ C.S, IsMvpolyPolyDiffOnEqZeroPred (G k) WittSubspaceNs282 Ω (fun u => β u k)) ∧
          (∀ k, k ∉ C.S → ∃ w, ∀ u, β u k = w) ∧ (∀ u ∈ Ω, artinGaloisDef_534 (β u) ∈ C.V) ∧
          ∃ u ∈ U, ∀ k, ArtinGaloisNs220 (β u k)) ∧
        ∀ x ∈ C.V, ∀ u ∈ U, x i = WittSubspaceNs282 u → ∃ β ∈ ComplexAnalyticNs18, x = artinGaloisDef_534 (β u)
def IsPolynomialRingsExistsPred94 (M : ℕ) {n : ℕ} (S S₀ : Finset (Fin n)) (β : ℂ → Fin n → ℂ) (U : Set ℂ) : Prop :=
  (∀ u ∈ U, ∀ k, IsAbsLePred56 M (β u k)) ∧ (∀ k, k ∉ S → ∃ w, ∀ u ∈ U, β u k = w) ∧ IsMvpolyPolyLogExistsPred2 M S₀ β U
def PolynomialRingsNs2008 : Prop :=
  ∀ (M n : ℕ) (C : CoreArithmeticNs2430 n) (i : Fin n) (G : Fin n → ℂ[X][X]) (S : Finset ℂ) (S₀ : Finset (Fin n))
    (MatrixLinearNs1282 : Finset (Fin n → ℂ)), ContainsSpecialLinear M → n ≤ M → ArtinGaloisNs80 M C i G S → S₀ ⊆ C.S → S₀.card ≤ 4 →
    (∀ P : ArtinGaloisNs1844 n, Over P C → Indep P S₀) → (∀ x ∈ MatrixLinearNs1282, x ∈ C.V) →
      ∃ (matrix_linear_eq_zero_lem_172 : Finset (Fin n → ℂ)) (Ps : Finset ((ℂ → Fin n → ℂ) × Set ℂ)),
        matrix_linear_eq_zero_lem_172.card ≤ absDef_436 5 M ∧ Ps.card ≤ absDef_436 5 M ∧ (∀ P ∈ Ps, IsPolynomialRingsExistsPred94 M C.S S₀ P.1 P.2) ∧
        ∀ x ∈ MatrixLinearNs1282, x ∈ matrix_linear_eq_zero_lem_172 ∨ ∃ P ∈ Ps, ∃ u ∈ P.2, x = artinGaloisDef_534 (P.1 u)

def IsPolynomialRingsExistsPred396 : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) (MatrixLinearNs1282 : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (z δ : ℕ),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ MatrixLinearNs1282, τ u k₀ = w) →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    (∀ u ∈ MatrixLinearNs1282, ∀ k₀, 0 < (τ u k₀).im) →
    (∀ u ∈ MatrixLinearNs1282, IsDetMatrixLtPred (matrixDef_700 0 (x u)) (τ u i) (τ u k)) →
    (∀ u ∈ MatrixLinearNs1282, IsDetMatrixLtPred (matrixDef_700 1 (x u)) (τ u i') (τ u k')) →
    (i = k → ∀ u ∈ MatrixLinearNs1282, IsMatrixMatrixExistsPred10 (matrixDef_700 0 (x u))) → (i' = k' → ∀ u ∈ MatrixLinearNs1282, IsMatrixMatrixExistsPred10 (matrixDef_700 1 (x u))) →
    2 ≤ z → z ≤ 8 → 1 ≤ δ → MatrixLinearStateNs z δ (MatrixLinearNs1282 : Set ℂ) x →
    ∀ J' : Finset (Fin 8), J'.card = z - 1 →
      ∃ Q : (Fin 8 → ℕ) → MvPolynomial (CoreArithmeticNs38 S i k i' k') ℂ,
        (∃ α ∈ IsMatrixLinearEqZeroPred6 J' (8 * (2 ^ 39 * δ ^ 8)), Q α ≠ 0) ∧
        (∀ α s, (Q α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
        ∀ u ∈ MatrixLinearNs1282, ∑ α ∈ IsMatrixLinearEqZeroPred6 J' (8 * (2 ^ 39 * δ ^ 8)),
          MvPolynomial.eval (fun s : CoreArithmeticNs38 S i k i' k' => τ u s) (Q α) * prodDef_94 (x u) α = 0
def IsCardAbsLePred14 : Prop :=
  ∀ (M δ' m : ℕ) (ε : ℝ), ContainsSpecialLinear M → 1 ≤ δ' → δ' ≤ M → m ≤ M → 1 / (M : ℝ) ≤ ε →
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T₀ : ℕ) (U : Set ℂ)
      (c : (J' : CardStruct152 (z - 1)) → ℂ → MatrixLinearStruct356 J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : CardStruct152 (z - 1), Fintype.card (MatrixLinearStruct356 J'.1 δ') ≤ m) → absDef_436 4 M ≤ T₀ →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ (T₀ : ℝ)) → IsMvpolyPolyTotDegExistsPred24 z δ' c x U →
      WittSubspaceNs76 c ((T₀ : ℝ) ^ (-ε) / T 3 M) ((T₀ : ℝ) ^ (-(2 * (matrixLinearDef_982 δ' ε : ℝ) + 2))) U →
        MatrixLinearStateNs (z - 1) (matrixLinearDef_982 δ' ε) U x
def MatrixLinearNs392 : Prop :=
  ∀ (B X : ℝ) (z w : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ), 1 ≤ B → 1 ≤ X → 1 / 2 ≤ z.im → |z.re| ≤ B →
    1 / 2 ≤ w.im → |w.re| ≤ B → IsDetMatrixLtPred g z w → (g.det : ℝ) ≤ X →
      ∀ a b, |(g a b : ℝ)| ≤ 100 * B ^ 2 * X ^ 2
def IsMatrixDetExistsPred32 : Prop :=
  ∀ (M n h : ℕ) (β : ℂ → Fin n → ℂ) (U : Set ℂ) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n),
    ContainsSpecialLinear M → 1 ≤ h → h ≤ M → IsPolynomialRingsExistsPred94 M S (CoreArithmeticNs38 S i k i' k') β U →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    ∀ X : ℝ, 1 ≤ X → ∀ MatrixLinearNs1282 : Finset ℂ, (∀ u ∈ MatrixLinearNs1282, u ∈ U ∧
      ∃ g g' : Matrix (Fin 2) (Fin 2) ℤ, (g.det : ℝ) ≤ X ∧ (g'.det : ℝ) ≤ X ∧
        IsDetMatrixLtPred g (β u i) (β u k) ∧ IsDetMatrixLtPred g' (β u i') (β u k') ∧
        (i = k → IsMatrixMatrixExistsPred10 g) ∧ (i' = k' → IsMatrixMatrixExistsPred10 g')) →
      (MatrixLinearNs1282.card : ℝ) ≤ T 30 M * X ^ ((1 : ℝ) / h)
def MatrixCardAbsStruct : Prop := IsMvpolyPolyIdealIffPred14 → PolynomialRingsNs2008 → IsMatrixDetExistsPred32 → IsMvpolyPolyIdealNePred6

def ArtinGaloisNs1842 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbelianHeightsNs446.FinrankStruct54 A B →
    ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
      (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (PolynomialRingsNs360.C.MatrixLinearNs972 t) x → IsAlgebraic (PolynomialRingsNs360.C.MatrixLinearNs972 t) y →
          (minpoly (PolynomialRingsNs360.C.MatrixLinearNs972 t) x).natDegree ≤ m → (minpoly (PolynomialRingsNs360.C.MatrixLinearNs972 t) y).natDegree ≤ m →
            ¬ IsCM x → IsPolynomialRingsExistsPred266 N x y → (N : ℝ) ≤ (2 * A * m) ^ ackermannBound B) ∧
        ∀ x : ℂ, IsAlgebraic (PolynomialRingsNs360.C.MatrixLinearNs972 t) x → (minpoly (PolynomialRingsNs360.C.MatrixLinearNs972 t) x).natDegree ≤ m → IsCM x →
          ArtinGaloisNs2718 ((2 * A * m) ^ ackermannBound B) x ∧
            ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ (2 * A * m) ^ ackermannBound B ∧ IsPolynomialRingsExistsPred266 N x x
def ArtinGaloisNs2926 : Prop := IsMvpolyPolyIdealNePred6 → ArtinGaloisNs1842 → IsWittSubspaceEqPred242 ∧ IsMvpolyPolyIdealLePred10

end

end MatrixLinearNs610
