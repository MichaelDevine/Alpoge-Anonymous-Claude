import Proofs.ArtinGalois.ArtinGaloisNs1064LinearRecurrenceNat

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs880
open Matrix Filter Topology
open PolynomialRingsNs1684 (ArtinGaloisNs2550)

abbrev LinearRecurrenceNs94 := ℂ ≃+* ℂ
structure CoreArithmeticNs3786 (p : ℕ) [Fact p.Prime] where
  v : ArtinGaloisNs2550 p
  K : Subfield ℂ
  W : Subring ℂ
  j : ℚ_[p] →+* ℂ
  hW : ∀ a, a ∈ W ↔ a ∈ K ∧ v.ν a ≤ 1
  hj : ∀ a, j a ∈ K ∧ v.ν (j a) = ‖a‖
  tendsto_eq_lem_400 : ∀ x : ℕ → ℂ, Tendsto (fun i => v.ν (x (i + 1) - x i)) atTop (𝓝 0) →
    ∃ a, Tendsto (fun i => v.ν (x i - a)) atTop (𝓝 0) ∧ ((∀ i, x i ∈ K) → a ∈ K)
  polynomial_rings_eq_zero_of_inj_lem_4 : (∀ a ∈ K, v.ν a < 1 → v.ν a ≤ (p : ℝ)⁻¹) ∧ ∀ a, v.ν a ≤ 1 → ∃ b ∈ K, v.ν (a - b) < 1
  den : ∀ a (ε : ℝ), 0 < ε → ∃ b, IsAlgebraic K b ∧ v.ν (a - b) < ε
  core_arithmetic_eq_lem_482 : ∀ a, v.σ a ∈ K ↔ a ∈ K
variable {p n : ℕ} [Fact p.Prime] (u : CoreArithmeticNs3786 p)
def CoreArithmeticNs3786.G (b : Finset ℂ) : Set LinearRecurrenceNs94 := {σ | (∀ a, u.v.ν (σ a) = u.v.ν a) ∧ (∀ a ∈ u.K, σ a = a) ∧ ∀ a ∈ b, σ a = a}
def CoreArithmeticNs3786.PolynomialRingsNs410 (b : Finset ℂ) : Prop := ∀ a ∈ b, IsAlgebraic u.K a
def CoreArithmeticNs3162 (G : Set LinearRecurrenceNs94) (PolynomialRingsNs410 : Finset ℂ → Prop) (ρ : LinearRecurrenceNs94 → CoreArithmeticNs1920 n ℤ_[p]) : Prop := ρ 1 = 1 ∧ (∀ σ ∈ G, ∀ τ ∈ G, ρ (σ * τ) = ρ σ * ρ τ) ∧
  ∀ ε : ℝ, 0 < ε → ∃ b, PolynomialRingsNs410 b ∧ ∀ σ ∈ G, (∀ a ∈ b, σ a = a) → ∀ i i', ‖(ρ σ - 1) i i'‖ < ε
def CoreArithmeticNs3786.CoreArithmeticNs42 (b : Finset ℂ) (ρ : LinearRecurrenceNs94 → CoreArithmeticNs1920 n ℤ_[p]) : Prop := u.PolynomialRingsNs410 b ∧ CoreArithmeticNs3162 (u.G b) u.PolynomialRingsNs410 ρ
def matrix_linear_prop_lem_28 (A : CoreArithmeticNs1920 n ℤ_[p]) : CoreArithmeticNs1920 n ℚ_[p] := A.map (↑)
abbrev MatrixLinearNs2040 (n : ℕ) (R : Type) [CommRing R] := MvPolynomial (Fin n × Fin n) R
def ev {R : Type} [CommRing R] (j : ℚ_[p] →+* R) (Q : MatrixLinearNs2040 n ℚ_[p]) (A : CoreArithmeticNs1920 n R) : R := MvPolynomial.eval₂ j (fun i => A i.1 i.2) Q
def polynomialRingsDef_620 (j : ℚ_[p] →+* ℂ) (Q : MatrixLinearNs2040 n ℚ_[p]) (Θ : CoreArithmeticNs1920 n ℂ) : Prop := ∀ N, Polynomial.X ^ N ∣ ev (Polynomial.C.comp j) Q
  (∑ i ∈ Finset.range N, (Polynomial.X : Polynomial ℂ) ^ i • (((i.factorial : ℂ)⁻¹ • Θ ^ i).map Polynomial.C))
def IsPolynomialRingsEqPred1472 (σ : LinearRecurrenceNs94) (z : ℤ_[p]ˣ) : Prop := ∀ (i : ℕ) (ζ : ℂ), ζ ^ p ^ i = 1 → σ ζ = ζ ^ z.1.appr i
def IsIdealPrimeValExistsPred2 (O : Subring ℂ) (s : O →+* ℂ) (G G' : Set LinearRecurrenceNs94) (ρ ρ' : LinearRecurrenceNs94 → CoreArithmeticNs1920 n ℤ_[p]) : Prop := ∀ σ ∈ G, ∀ σ' ∈ G',
  (∀ a a' : O, σ a = a' → σ' (s a) = s a') → ρ' σ' = ρ σ
structure ArtinGaloisNs2220 (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) : Prop where
  inj : Function.Injective e
  alg : ∀ a : ℂ, IsAlgebraic e.range a
  int : ∀ a, a ∈ O ↔ IsIntegral e.range a
def matrix_linear_eq_of_sum_lem_48 {A : Type} [CommRing A] (e : A →+* ℂ) : Set LinearRecurrenceNs94 := {σ | ∀ f, σ (e f) = e f}
def PolynomialRingsNs234 (e : PowerSeries u.W →+* ℂ) (u' : CoreArithmeticNs3786 p) (s : ℂ →+* ℂ) : Prop :=
  ∀ f, s (e f) ∈ u'.W ∧ (u'.v.ν (s (e f)) < 1 ↔ (p : PowerSeries u.W) ∣ f)
structure MatrixLinearNs1454 (S : CoreArithmeticNs3786 p → (LinearRecurrenceNs94 → CoreArithmeticNs1920 n ℤ_[p]) → CoreArithmeticNs1920 n ℂ) : Prop where
  val_exists_lem_92 : ∀ (u : CoreArithmeticNs3786 p) b ρ ρ' (h : CoreArithmeticNs1920 n ℚ_[p]), u.CoreArithmeticNs42 b ρ → u.CoreArithmeticNs42 b ρ' → (∀ σ ∈ u.G b, h * matrix_linear_prop_lem_28 (ρ σ) = matrix_linear_prop_lem_28 (ρ' σ) * h) →
    h.map u.j * S u ρ = S u ρ' * h.map u.j
  nat : ∀ (u u' : CoreArithmeticNs3786 p) (s : ℂ →+* ℂ) b b' ρ ρ', (∀ a, u'.v.ν (s a) = u.v.ν a) → (∀ a ∈ u.K, s a ∈ u'.K) → u.CoreArithmeticNs42 b ρ →
    u'.CoreArithmeticNs42 b' ρ' → IsIdealPrimeValExistsPred2 ⊤ (s.comp (Subring.subtype ⊤)) (u.G b) (u'.G b') ρ ρ' → S u' ρ' = (S u ρ).map s
  cont_deriv_eq_lem_4 : ∀ (u : CoreArithmeticNs3786 p) b ρ, u.CoreArithmeticNs42 b ρ → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ ρ', u.CoreArithmeticNs42 b ρ' →
    (∀ σ ∈ u.G b, ∀ i i', ‖(ρ' σ - ρ σ) i i'‖ < η) → ∀ i i', u.v.ν ((S u ρ' - S u ρ) i i') < ε
  loc : ∀ (u : CoreArithmeticNs3786 p) b ρ Q, u.CoreArithmeticNs42 b ρ → (∀ σ ∈ u.G b, ev (RingHom.id _) Q (matrix_linear_prop_lem_28 (ρ σ)) = 0) → polynomialRingsDef_620 u.j Q (S u ρ)
  cyc : ∀ (u : CoreArithmeticNs3786 p) b ρ (w : Fin n → ℤ), u.CoreArithmeticNs42 b ρ → (∀ σ ∈ u.G b, ∀ z : ℤ_[p]ˣ, IsPolynomialRingsEqPred1472 σ z → ρ σ = diagonal fun i => (z ^ w i).1) →
    S u ρ = diagonal fun i => (w i : ℂ)
  abs_ne_zero_of_mvpoly_poly_lem_22 : ∀ (u : CoreArithmeticNs3786 p) (e : PowerSeries u.W →+* ℂ) (O : Subring ℂ) (s₀ : O →+* ℂ) ρ ρ₀ (Q : MatrixLinearNs2040 n ℚ_[p]), ArtinGaloisNs2220 u e O → CoreArithmeticNs3162 (matrix_linear_eq_of_sum_lem_48 e) (fun _ => True) ρ →
    (∀ V : ValuationSubring ℂ, (∀ f, e f ∈ V) → (p : ℂ)⁻¹ ∈ V → ∀ σ ∈ matrix_linear_eq_of_sum_lem_48 e, (∀ a ∈ V, V.valuation (σ a - a) < 1) → ρ σ = 1) →
    (∀ f (a : O), a.1 = e f → s₀ a = (PowerSeries.constantCoeff f : u.W).1) → u.CoreArithmeticNs42 ∅ ρ₀ → IsIdealPrimeValExistsPred2 O s₀ (matrix_linear_eq_of_sum_lem_48 e) (u.G ∅) ρ ρ₀ →
    (∀ (u' : CoreArithmeticNs3786 p) (s : ℂ →+* ℂ) ρ', PolynomialRingsNs234 u e u' s → u'.CoreArithmeticNs42 ∅ ρ' → IsIdealPrimeValExistsPred2 ⊤ (s.comp (Subring.subtype ⊤)) (matrix_linear_eq_of_sum_lem_48 e) (u'.G ∅) ρ ρ' → ev u'.j Q (S u' ρ') = 0) →
    ev u.j Q (S u ρ₀) = 0
def IsPrimeExistsPred76 : Prop := ∀ (p n : ℕ) [Fact p.Prime], 2 < p → ∃ S, MatrixLinearNs1454 (p := p) (n := n) S
def IsMvpolyPolyPrimeLtPred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : CoreArithmeticNs3786 p) (a : ℂ), 2 < p → ((∀ σ ∈ u.G ∅, σ a = a) → a ∈ u.K) ∧
  (a ∈ u.K → u.v.σ a = a → a ∈ u.j.range)

def MatrixLinearNs92 (D : PolynomialRingsNs280) (Q : MvPolynomial (Fin D.n) ℚ) : Prop := ∀ x : IsPolynomialRingsEqPred490 D.n ℚ,
  ∑ i, MvPolynomial.pderiv i Q * ((ad D.L ℚ x).map MvPolynomial.C *ᵥ MvPolynomial.X) i = 0
def MatrixLinearNs2044 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (σ : LinearRecurrenceNs94) (y y' : IsPolynomialRingsEqPred490 D.n ℝ) (a : CoreArithmeticNs1920 D.n ℤ_[p]) : Prop := ∃ w, C.SchemesCurvesNs244 σ y y' w ∧
  ∀ j i i', (p : ℤ_[p]) ^ j ∣ a i i' - (w (p ^ j) i i' : ℤ_[p])
def IsMvpolyPolySumEqPred2 (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ∀ y k, (S.C D).ArtinGaloisNs846 k y → ∀ r : ℕ, 0 < r → ∃ (p : ℕ) (_ : Fact p.Prime) (j : ℚ_[p] →+* ℂ)
  (θ : IsPolynomialRingsEqPred490 D.n ℂ) (ε : ℤˣ), ¬ p ∣ r ∧ (∀ Q, MatrixLinearNs92 D Q → MvPolynomial.aeval θ Q = MvPolynomial.aeval (ε • Complex.I • mvpoly_poly_eq_lem_10 D.y₀) Q) ∧
    ∀ (k' : Top.CoreArithmeticNs2402) (Q : MatrixLinearNs2040 D.n ℚ_[p]), FiniteDimensional ℚ k' →
      (∀ σ a, (∀ z ∈ k', σ z = z) → MatrixLinearNs2044 (S.C D) σ y y a → ev (RingHom.id _) Q (matrix_linear_prop_lem_28 a) = 0) → polynomialRingsDef_620 j Q (ad D.L ℂ θ)

end PureShimura.ArtinGaloisNs880
