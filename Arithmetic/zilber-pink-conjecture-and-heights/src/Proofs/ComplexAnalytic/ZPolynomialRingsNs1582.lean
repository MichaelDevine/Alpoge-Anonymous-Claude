import Proofs.PolynomialRings.KArtinGaloisNs2186
import Proofs.ComplexAnalytic.ZComplexAnalyticLt
import Proofs.MatrixLinear.PolynomialRingsNs856PolynomialRingsNs1660
import Proofs.WittSubspace.HPolynomialRingsNs1400

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z
open PureShimura PureShimura.Z PureShimura.H Matrix MvPolynomial Filter Topology Metric
open MatrixLinearNs2372.F (AlgebraicNumbers IsMvpolyPolyIdealEqZeroPred2 linear_recurrence_le_lem)
open MatrixLinearNs2372.CurveReduction (MatrixLinearNs1270 Indep)
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open OptimalSubvarieties.MatrixLinearNs1842 (absDef_560 discrFinrankLogDef_6)
open Module (finrank)
section
variable {s : ℕ} {κ K : Type} [Field K] (R : ℕ)
def PolynomialRingsNs1582 (w : Fin s → K) (z : K) : Prop := ∃ Q : MvPolynomial (Option (Fin s)) ℤ, MatrixLinearNs1270 Q R (2 ^ R) ∧
  aeval (fun o : Option _ => o.elim z w) Q = 0 ∧ aeval (fun o : Option _ => o.elim z w) (pderiv none Q) ≠ 0
variable (η : κ → ℂ) (I : Fin s → κ)
def CoreArithmeticNs228 : Prop := AlgebraicIndependent ℚ (η ∘ I) ∧ ∀ j, PolynomialRingsNs1582 R (η ∘ I) (η j)
def PolynomialRingsNs1006 (a b : MvPolynomial κ ℂ) (S : Set κ) (Q : Polynomial (MvPolynomial S ℂ)) : Prop := Q.Monic ∧
  ∀ y ∈ IsArtinGaloisLtPred22 η, eval y b ≠ 0 → Q.eval₂ (eval fun j : S => y j) (eval y a / eval y b) = 0
def IsMvpolyPolyDetExistsPred2 [Fintype κ] {ι : Type} (J : ι → κ) : Prop :=
  ∃ (h : MvPolynomial κ ℂ) (Ξ : (LinearRecurrenceNs138 s → κ → ℂ) → LinearRecurrenceNs138 s → ℂ) (m i e : ℕ) (C : ℝ), m + i + e ≤ R ∧ eval η h ≠ 0 ∧
    (∀ β w, CoreArithmeticStepNs2 η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → MatrixLinearNs84 A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e) ∧
    ∀ β, CoreArithmeticStepNs2 η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0
end
def IsMatrixLinearEqPred658 (P : ∀ {s : ℕ} {κ : Type} [Fintype κ], (κ → ℂ) → (Fin s → κ) → ℕ → Prop) : Prop :=
  ∀ (s : ℕ) (κ : Type) [Fintype κ] (η : κ → ℂ) (I : Fin s → κ) (R : ℕ), ContainsSpecialLinear R → Fintype.card κ ≤ R → CoreArithmeticNs228 R η I → P η I R

def IsArtinGaloisExistsPred554 : Prop := ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (f : ℕ → ℕ) (R : ℕ), ContainsSpecialLinear R → (∀ j, IsAlgebraic ℚ (x j)) → (∀ n, A 1 n ≤ f n) →
  ∃ i ≤ 2 ^ Fintype.card κ, ∃ (s : ℕ) (I : Fin s → κ) (η : κ → ℂ), CoreArithmeticNs228 (A 1 (f^[i] R)) η I ∧ x ∈ IsArtinGaloisLtPred22 η ∧ Indep (x ∘ I) (f^[i + 1] R)
def IsComplexAnalyticEqPred54 : Prop := IsMatrixLinearEqPred658 fun η I R => ∀ z : ℂ, ArtinGaloisNs2632 ℂ R η z → PolynomialRingsNs1582 (A 5 R) (η ∘ I) z
def IsCoreArithmeticExistsPred242 : Prop := IsMatrixLinearEqPred658 fun {s κ} _ η I R => ∀ (ι : Type) [Fintype ι] (π : ι → κ) (I' : Fin s → ι), π ∘ I' = I →
  ∀ x ∈ IsArtinGaloisLtPred22 (η ∘ π), Indep (x ∘ I') (A 1 R) → ∃ y ∈ IsArtinGaloisLtPred22 η, y ∘ π = x
def IsPolynomialRingsIffPred30 : Prop := IsMatrixLinearEqPred658 fun η I R => ∀ x ∈ IsArtinGaloisLtPred22 η, Indep (x ∘ I) (A 9 R) → Eqv artinGaloisDef_1422 R () x () η
def MvpolyPolyTotDegStruct32 : Prop := IsMatrixLinearEqPred658 fun η _ R => ∃ τ : ℂ ≃+* ℂ, (∀ a ∈ AlgebraicNumbers, τ a = a) ∧ ∀ j, ‖τ (η j)‖ ≤ A 1 R
def IsIdealAbsMemPred : Prop := IsMatrixLinearEqPred658 fun η _ R => IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η = Ideal.span {f ∈ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η | PolynomialRingsNs8 (A 11 R) f}

def IsFinrankExistsPred78 : Prop := IsMatrixLinearEqPred658 fun η _ R => ∀ a b (C : ℝ), b ∉ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η →
  (∀ y ∈ IsArtinGaloisLtPred22 η, eval y b ≠ 0 → ‖eval y a / eval y b‖ ≤ C * (1 + ‖y‖) ^ R) →
  ∃ a' b', a'.totalDegree ≤ A 2 R ∧ b'.totalDegree ≤ A 2 R ∧ b' ∉ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η ∧ a * b' - a' * b ∈ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η
def IsCoeffNatDegTotDegExistsPred : Prop := IsMatrixLinearEqPred658 fun η _ R => ∀ a b S Q, a.totalDegree ≤ R → b.totalDegree ≤ R → PolynomialRingsNs1006 η a b S Q →
  ∃ Q', PolynomialRingsNs1006 η a b S Q' ∧ Q'.natDegree ≤ A 20 R ∧ ∀ i, (Q'.coeff i).totalDegree ≤ A 20 R
def IsMvpolyPolyCardExistsPred22 : Prop := IsMatrixLinearEqPred658 fun {_ κ} _ η _ R => ∀ (τ : Type) [Fintype τ] a b (g : τ → MvPolynomial κ ℂ) (S : τ → Set κ),
  Fintype.card τ ≤ R → a.totalDegree ≤ R → b.totalDegree ≤ R → a * b ∉ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η →
  (∀ t, PolynomialRingsNs8 R (g t) ∧ ∃ Q, PolynomialRingsNs1006 η (a * g t) b (S t) Q) → ∃ a' b', PolynomialRingsNs8 (A 40 R) a' ∧ PolynomialRingsNs8 (A 40 R) b' ∧ a' * b' ∉ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers η ∧
    ∀ t, ∃ Q, PolynomialRingsNs1006 η (a' * g t) b' (S t) Q ∧ Q.natDegree ≤ A 40 R ∧ ∀ i, PolynomialRingsNs8 (A 40 R) (Q.coeff i)
def IsPolynomialRingsEqPred76 : Prop := ∀ (k : AlgClosureLoc10) (σ : Type) [Fintype σ] (R : ℕ) (Q : Polynomial (MvPolynomial σ ℂ)) (v : AbsoluteValue k ℝ) (s : ℝ)
  (y : σ → k) (ω : k), ContainsSpecialLinear R → Fintype.card σ ≤ R → (∀ z : ℂ, PolynomialRingsNs410 R z → z ∈ k) → Q.Monic → Q.natDegree ≤ R → (∀ i, PolynomialRingsNs8 R (Q.coeff i)) →
  0 ≤ s → (∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) → (∀ j, v (y j) ≤ 1) → Q.eval₂ (eval fun j => (y j : ℂ)) ω = 0 →
    v (R.factorial * ω) ≤ Real.exp (A 1 R * s)
def CardStruct134 : Prop := ∀ (K κ : Type) [Field K] [CharZero K] [Fintype κ] (s R : ℕ) (δ : Fin s → Derivation ℚ K K) (e : κ → K) (I : Fin s → κ),
  ContainsSpecialLinear R → Fintype.card κ ≤ R → PolynomialRingsNs856.AbelianHeightsNs16 δ (Set.range e ∪ Set.range e⁻¹) (e ∘ I) → (∀ j, PolynomialRingsNs1582 R (e ∘ I) (e j)) → ∀ n ≤ R,
  let L := PolynomialRingsNs856.CoreArithmeticNs428 δ (Set.range e ∪ Set.range e⁻¹) n
  L.ncard ≤ A 1 R ∧ ∀ q ∈ L, ∃ a b : MvPolynomial κ ℤ, PolynomialRingsNs8 (A 1 R) a ∧ PolynomialRingsNs8 (A 1 R) b ∧ aeval e b ≠ 0 ∧ q * aeval e b = aeval e a
def IsComplexAnalyticEventuallyPred10 : Prop := IsMatrixLinearEqPred658 fun {_ κ} _ η I R => ∀ (ι : Type) [Fintype ι] (J : ι → κ) (k : AlgClosureLoc10) [NumberField k] (y : κ → k),
  Fintype.card ι ≤ R → (∀ a, I a ∈ Set.range J) → (∃ c, η (J c) = 1) → IsMvpolyPolyDetExistsPred2 R η I J → (fun j => (y j : ℂ)) ∈ IsArtinGaloisLtPred22 η →
  Indep (y ∘ I) (A 70 R) → (∀ z : ℂ, PolynomialRingsNs410 (A 60 R) z → z ∈ k) → absDef_560 (fun c => (y (J c) : ℂ)) ≤ A 70 R * (discrFinrankLogDef_6 k + finrank ℚ k)
def IsComplexAnalyticEqPred124 : Prop := ArtinGaloisNs298.H.MvpolyPolyInfPlaceStruct4 (CoreArithmeticNs1418.absDef_436 20) → ArtinGaloisNs298.H.CardStruct66 → IsComplexAnalyticEqPred54 → IsCoreArithmeticExistsPred242 → IsFinrankExistsPred78 → IsMvpolyPolyCardExistsPred22 → IsPolynomialRingsEqPred76 → CardStruct134 → IsComplexAnalyticEventuallyPred10

def ArtinGaloisStruct596 : Prop := ∀ (ι : Type) (b : ι → ℂ) (i₀ : ι) (S : ℕ), Summable b → b i₀ ≠ 0 → ∑' i, ‖b i‖ ≤ S * ‖b i₀‖ →
  ∃ j, 0 < j ∧ j ≤ 8 * S ^ 2 ∧ ∑' i, b i ^ j ≠ 0
def IsMvpolyPolyDerivFrequentlyPred : Prop := ∀ s N ρ (e : Fin ρ → LinearRecurrenceNs138 s → ℂ) (z : LinearRecurrenceNs138 s → LinearRecurrenceNs138 N) p, (∀ a, AnalyticAt ℂ (e a) p) → AnalyticAt ℂ z p →
  Function.Injective (fderiv ℂ z p) → (∀ c : Fin ρ → ℂ, (∀ᶠ w in 𝓝 p, ∑ a, c a * e a w = 0) → c = 0) →
  ∃ᶠ q in 𝓝 p, ∃ (ρ' : ℕ) (σ : MatrixLinearNs36 s ρ ≃ Fin ρ ⊕ Fin ρ') (P : Fin ρ' → MvPolynomial (Fin N) ℂ),
    deriv_dvd_lem (submodule_eq_lem_354 s) (fun μ => Sum.elim e (fun b w => eval (z w) (P b)) (σ μ)) q ≠ 0
def IsDetCardExistsPred2 : Prop := ∀ s i, ∃ m ≤ A 1 (s + i), ∀ (A : LinearRecurrenceNs138 s → Fin s → LinearRecurrenceNs138 s) (h : LinearRecurrenceNs138 s → ℂ) (f : MatrixLinearNs36 s i → LinearRecurrenceNs138 s → ℂ) p, AnalyticAt ℂ A p →
  AnalyticAt ℂ h p → (∀ μ, AnalyticAt ℂ (f μ) p) →
    deriv_dvd_lem A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (MatrixLinearNs36 s i) * deriv_dvd_lem (submodule_eq_lem_354 s) f p
def IsSumEventuallyPred6 : Prop := ∀ (D : PolynomialRingsNs280) (c : ComplexAnalyticNs30 D) U y₁, D.ArtinGaloisNs1668 U y₁ → ∃ ρ ≤ A 1 D.n, ∃ g : Fin ρ → CoreArithmeticNs1920 D.n ℂ,
  (∀ b : Fin ρ → ℂ, (∀ x ∈ D.submoduleAbsDef U y₁, ∑ a, b a * D.detDef_26 (g a) x = 0) → b = 0) ∧ ∀ y₂ ∈ D.submoduleAbsDef U y₁,
    ∀ s i ρ' (σ : MatrixLinearNs36 s i ≃ Fin ρ ⊕ Fin ρ') P, ∃ C : ℝ, ∃ e ≤ A 2 (s + i + D.n), ∀ y ∈ D.submoduleAbsDef U y₁, ∃ t, CoreArithmeticNs1730 D t ∧ t * t = 1 ∧ t *ᵥ y₂ = y ∧
      ∀ z w A (x : ℝ), AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.submoduleAbsDef U y₁) → 1 ≤ x →
        (∀ j, MatrixLinearNs84 A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd y₂ j) w x) → ‖deriv_dvd_lem A (polynomial_rings_eq_lem_4394 c g P σ z) w‖ ^ 2 ≤ C * matrixMatrixDef_4 D y * x ^ e
section
variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6)
def matrixLinearDef_440 (M M' : ℕ) (α : CoreArithmeticNs1920 D.n ℚ) (u : (Fin (C.r M) → ℂ) × (Fin (C.r M') → ℂ)) : Prop :=
  ∃ x ∈ D.X, MatrixLinearNs2372.ConvexMeasureNs1122 (C.θ M x) u.1 ∧ MatrixLinearNs2372.ConvexMeasureNs1122 (C.θ M' (matrix_linear_eq_lem_120 D α x)) u.2
structure PolynomialRingsNs160 (b M : ℕ) {a : ℕ} (𝒜 : Fin (a + 1) → CoreArithmeticNs1920 D.n ℚ) : Prop where
  lv : ConvexMeasureCellNs8 M 𝒜 ∧ 𝒜 0 = 1
  sz : M + a + C.r M + C.r 3 + D.n ≤ b ∧ PolynomialRingsNs410 b (C.ζ M) ∧ PolynomialRingsNs410 b (C.ζ 3)
  polynomial_rings_prop_lem_664 : (∀ i, IsArtinGaloisEqPred1512 b (matrixLinearDef_440 C M 3 (𝒜 i))) ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, IsArtinGaloisEqPred1512 b (matrixLinearDef_440 C M M (submoduleDef_162 γ))
structure CoreArithmeticStruct168 (c : ComplexAnalyticNs30 D) (F : ℕ → ℕ) (R : ℕ) : Prop where
  sz : ContainsSpecialLinear R ∧ D.n + C.r 3 ≤ R ∧ ∃ k ≤ R, ∀ i, D.ArtinGaloisNs1316 3 k fun y => C.θ 3 y i
  con : ∀ y ∈ D.X, 1 ≤ R * (1 + ‖y‖) ^ R * matrixMatrixDef_4 D y ∧ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, normSumProdDef D (C.θ 3) (C.𝒯 3) y * ‖arithmeticAction γ y‖ ≤ R
  mul : ∃ e ≤ R, ∃ u : D.core_arithmetic_eq_of_matrix_lem_476 3 → ℝ, Summable u ∧ ∑' γ, u γ ≤ R ∧ ∀ y ∈ D.X, ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, matrixMatrixDef_4 D (arithmeticAction γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
  det_norm_eq_lem_14 : ∃ v₁ ∈ c.Ω, ∃ ε > (0 : ℝ), ∃ e ≤ R, ∀ t r, CoreArithmeticNs1730 D t → r = ε * normSumProdDef D (C.θ 3) (C.𝒯 3) (t *ᵥ c.pt v₁) ^ e →
    ∃ i₀, ∃ I : Fin c.N → _, r ≤ 1 ∧ (∀ i, ‖linear_recurrence_le_lem (C.θ 3) i₀ (t *ᵥ c.pt v₁) i‖ ≤ 1) ∧
      AnalyticOnNhd ℂ (fun v => linear_recurrence_le_lem (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, ‖linear_recurrence_le_lem (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      r ≤ ‖(fderiv ℂ (fun v => linear_recurrence_le_lem (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) v₁).det‖
  dep : ∀ m, ∃ q ≤ F (R + m), ∃ a > (0 : ℝ), 0 < q ∧ ∀ y ∈ D.X, ∃ α, MatrixLinearNs2350 D q α ∧
    a * normSumProdDef D (C.θ 3) (C.𝒯 3) y ≤ normSumProdDef D (C.θ 3) (C.𝒯 3) (matrix_linear_eq_lem_120 D α y) ^ m
  fin : ∀ q, 0 < q → ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → CoreArithmeticNs1920 D.n ℚ), PolynomialRingsNs160 C (F (R + q)) M 𝒜 ∧
    ∀ α, MatrixLinearNs2350 D q α → ∃ i, ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α = submoduleDef_162 δ * 𝒜 i
end
def IsComplexAnalyticEqPred104 (P : ∀ {D : PolynomialRingsNs280}, D.LinearRecurrenceNs6 → ComplexAnalyticNs30 D → (ℕ → ℕ) → ℕ → Prop) : Prop :=
  ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) c F R, PolynomialRingsNs712 F → CoreArithmeticStruct168 C c F R → P C c F R
def IsNormExistsPred82 : Prop := IsComplexAnalyticEqPred104 fun {D} C c F R => ∀ v₁ ∈ c.Ω, ∀ i m : ℕ, ∃ (q e : ℕ) (B : ℝ), 0 < q ∧ q + e ≤ F^[3] (R + i + m) ∧ ∀ t, CoreArithmeticNs1730 D t →
  ∃ (α : CoreArithmeticNs1920 D.n ℚ) (i₀ : _), MatrixLinearNs2350 D q α ∧ (∀ j, ‖linear_recurrence_le_lem (C.θ 3) i₀ (matrix_linear_eq_lem_120 D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
    ∀ s (A : LinearRecurrenceNs138 s → Fin s → LinearRecurrenceNs138 s) (v : LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
      (∀ j, MatrixLinearNs84 A i (fun w' => linear_recurrence_le_lem (C.θ 3) i₀ (matrix_linear_eq_lem_120 D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
        (∀ j, MatrixLinearNs84 A i (fun w' => v w' j - v₁ j) w x') ∧ normSumProdDef D (C.θ 3) (C.𝒯 3) (t *ᵥ c.pt v₁) * x' ^ m ≤ B * x ^ e
def IsNormExistsPred52 : Prop := IsComplexAnalyticEqPred104 fun {D} C _ F R => ∀ p₁ ∈ D.X, ∀ (c₁ : _) (s X : ℕ) (I : Fin s → _), C.θ 3 p₁ c₁ ≠ 0 → ‖p₁‖ ≤ X →
  PolynomialRingsNs852 (linear_recurrence_le_lem (C.θ 3) c₁ p₁) I → ∃ p ∈ D.X, C.θ 3 p c₁ ≠ 0 ∧ IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers (linear_recurrence_le_lem (C.θ 3) c₁ p) = IsMvpolyPolyIdealEqZeroPred2 AlgebraicNumbers (linear_recurrence_le_lem (C.θ 3) c₁ p₁) ∧
    ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → CoreArithmeticNs1920 D.n ℚ) (c₀ : _), PolynomialRingsNs160 C (F^[9] R) M 𝒜 ∧ C.θ M p c₀ ≠ 0 ∧
      IsMvpolyPolyDetExistsPred2 (F^[9] (R + X)) (IsConvexMeasureLePred C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun c => .inr (0, c₁, c)
def IsComplexAnalyticEqPred28 : Prop := ArtinGaloisStruct596 → IsMvpolyPolyDerivFrequentlyPred → IsDetCardExistsPred2 → IsSumEventuallyPred6 → IsNormExistsPred82 → IsNormExistsPred52

def IsConvexMeasureNeZeroPred (P : ∀ {D : PolynomialRingsNs280} (_ : D.LinearRecurrenceNs6) (_ _ : ℕ) {a : ℕ}, (Fin (a + 1) → CoreArithmeticNs1920 D.n ℚ) → Prop) : Prop :=
  ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) b M a (𝒜 : Fin (a + 1) → CoreArithmeticNs1920 D.n ℚ), ContainsSpecialLinear b → PolynomialRingsNs160 C b M 𝒜 → P C b M 𝒜
def IsMvpolyPolyTotDegExistsPred44 : Prop := IsConvexMeasureNeZeroPred fun {D} C b M _ 𝒜 => ∀ c₁, (IsArtinGaloisEqPred1512 (A 3 b) fun u => ∃ x ∈ D.X, C.θ 3 x c₁ ≠ 0 ∧ linear_recurrence_le_lem (C.θ 3) c₁ x = u) ∧
  ∀ p ∈ D.X, C.θ 3 p c₁ ≠ 0 → ∀ c₀ j, ArtinGaloisNs2632 ℂ (A 7 b) (linear_recurrence_le_lem (C.θ 3) c₁ p) (IsConvexMeasureLePred C M 𝒜 c₀ p j)
def IsValNeZeroPred6 : Prop := IsConvexMeasureNeZeroPred fun {D} C b M _ _ => Ab (A 30 b) fun _ O => ∀ x ∈ D.X, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ c₀, ¬ ArtinGaloisNs2700 C x O → C.θ M x c₀ ≠ 0 →
  C.θ M (arithmeticAction γ x) c₀ ≠ 0 → (∀ i, linear_recurrence_le_lem (C.θ M) c₀ x i ∈ O ∧ O.valuation (linear_recurrence_le_lem (C.θ M) c₀ (arithmeticAction γ x) i - linear_recurrence_le_lem (C.θ M) c₀ x i) < 1) → γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M
def IsFinrankExistsPred102 : Prop := IsConvexMeasureNeZeroPred fun {D} C b M _ 𝒜 => ∀ y (k : AlgClosureLoc10) [NumberField k] (r : ℝ), C.ArtinGaloisNs846 k y → CombinatoricsGraphNs72 C k y r → ∀ x ∈ D.X,
  MatrixLinearNs2372.ConvexMeasureNs1122 (C.θ 3 y) (C.θ 3 x) → ∀ c₀, ∃ (k' : AlgClosureLoc10) (_ : NumberField k'), (∀ j, IsConvexMeasureLePred C M 𝒜 c₀ x j ∈ k') ∧ (∀ z : ℂ, PolynomialRingsNs410 b z → z ∈ k') ∧
    discrFinrankLogDef_6 k' + finrank ℚ k' ≤ (finrank ℚ k + 2) ^ A 33 b * (r + 1)
def IsLogHeightDiscrFinrankExistsPred30 : Prop := IsComplexAnalyticEqPred104 fun C _ F R => ∃ c ≤ artinGaloisDef (IsCombinatoricsGraphLePred60 F) R, ∀ y (k : AlgClosureLoc10) [NumberField k] (r : ℝ), C.ArtinGaloisNs846 k y → CombinatoricsGraphNs72 C k y r →
  C.PolynomialRingsNs56 k y ((finrank ℚ k + 2) ^ c * (r + 1))
def IsArtinGaloisEqPred950 : Prop := IsArtinGaloisExistsPred554 → IsComplexAnalyticEqPred54 → IsCoreArithmeticExistsPred242 → IsPolynomialRingsIffPred30 → MvpolyPolyTotDegStruct32 → IsComplexAnalyticEventuallyPred10 → IsNormExistsPred52 → IsMvpolyPolyTotDegExistsPred44 → IsFinrankExistsPred102 → IsLogHeightDiscrFinrankExistsPred30
end PureShimuraBounds.Z
