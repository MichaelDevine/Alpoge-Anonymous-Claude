import Proofs.LinearRecurrence.CoreArithmeticNs2980LinearRecurrenceEqPart2
import Proofs.CoreArithmetic.BDetNeZero
import Proofs.CoreArithmetic.CoreArithmeticNs2564Rel
import Proofs.ArtinGalois.CoreArithmeticNs3352ArtinGaloisExists

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.LinearRecurrenceNs168
open Matrix PureShimura PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2980 PureShimura.PolynomialRingsNs280
open PureShimura.L (MatrixLinearNs2814)
open PureShimura.PolynomialRingsNs1684 (ConvexMeasureSitesNs matrixMatrixDef_106 CoreArithmeticNs3878)
def complexAnalyticDef_6 (n : ℕ) : ℕ := ((n + 1) ^ n).factorial * n.factorial
def IsPolyDetPrimeExistsPred : Prop := ∀ n (L : MatrixMatrixSumStruct n) (q : ℕ) [Fact q.Prime] (x : (CoreArithmeticNs1920 n ℚ_[q])ˣ), (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0 → MatrixLinearNs2814 L x.1 →
  (∃ f : Polynomial ℚ_[q], f.Separable ∧ Polynomial.aeval x.1 f = 0) → ∃ τ : (CoreArithmeticNs1920 n ℚ_[q])ˣ, τ.1 ∈ B.U L ℚ_[q] ∧
    (∀ η, Commute η x → Commute η τ) ∧ ∃ j : ℕ, ∀ (k : ℕ) a b, ‖((x ^ complexAnalyticDef_6 n * τ) ^ k).1 a b‖ ≤ q ^ j ∧ ‖((x ^ complexAnalyticDef_6 n * τ) ^ k)⁻¹.1 a b‖ ≤ q ^ j
section
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime]
def ArtinGaloisNs1958 {X : Prop} {Q : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime], ConvexMeasureNs1330 D C p → ℕ → Prop} (_ : X = IsPrimePrimeExistsPred Q) (e : ConvexMeasureNs1330 D C p)
    (c : ℕ) : Prop := Q e c
def ArtinGaloisNs2926 (e : ConvexMeasureNs1330 D C p) (c : ℕ) : Prop := ∀ P γ θ g N N₁ N₂ (T : Subgroup (U D.n p)), ArtinGaloisNs2300 e P γ θ g N N₁ → g.1 ∈ MatrixLinearNs806 D p →
  (∀ t ∈ T, LinearRecurrenceNs14 N₂ t ∧ ∀ η, η = θ ∨ PolynomialRingsNs988 e γ θ η → Commute η t) → ∀ (ι : Type) (s : Finset ι) (t : ι → U D.n p),
    (∀ i ∈ s, t i ∈ T ∧ (t i).1 ∈ MatrixLinearNs806 D p) → (N * p) ^ c < s.card → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ LinearRecurrenceNs14 1 (g⁻¹ * ((t i)⁻¹ * t j) * g)
end
def ArtinGaloisNs2186 (Q : ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime], ConvexMeasureNs1330 D C p → Prop) : Prop :=
  ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (p : ℕ) [Fact p.Prime] (e : ConvexMeasureNs1330 D C p), 3 < p → Q e
def TensorLiouvilleNs22 : Prop := ArtinGaloisNs2186 fun e => ∀ c₁ c₂ c₃ c₄ h_step_hyp_20200, ArtinGaloisNs1958 (rfl : IsMatrixLinearExistsPred648 = IsPrimePrimeExistsPred _) e c₁ → ArtinGaloisNs1958 (rfl : CoreArithmeticNs1734.IsArtinGaloisExistsPred504 = IsPrimePrimeExistsPred _) e c₂ → ArtinGaloisNs1958 (rfl : MvpolyPolyAnalyticStruct4 = IsPrimePrimeExistsPred _) e c₃ →
  ArtinGaloisNs1958 (rfl : IsCardNcardAbsExistsPred = IsPrimePrimeExistsPred _) e c₄ → ArtinGaloisNs1958 (rfl : IsPolynomialRingsEventuallyPred20 = IsPrimePrimeExistsPred _) e h_step_hyp_20200 → ArtinGaloisNs2926 e (2 * c₄ + h_step_hyp_20200 + 1)
def IsCoprimeEqZeroPred2 : Prop := ArtinGaloisNs2186 fun {D C p _} e => ∀ c c₁ c₂ c₃, E.ArtinGaloisNs452 D → ArtinGaloisNs2926 e c → ArtinGaloisNs1958 (rfl : IsMatrixLinearExistsPred648 = IsPrimePrimeExistsPred _) e c₁ → ArtinGaloisNs1958 (rfl : CoreArithmeticNs1734.IsArtinGaloisExistsPred504 = IsPrimePrimeExistsPred _) e c₂ →
  0 < c₃ → ArtinGaloisNs1958 (rfl : IsCoprimeMemPred4 = IsPrimePrimeExistsPred _) e c₃ → ∀ (P : ArtinGaloisNs1088 e) b γ u t θ N (w : ℕ → matrixLinearDef_768 D.n) w' 𝔱 U x, ComplexAnalyticNs18 P b γ → C.SchemesCurvesNs244 e.v.σ P.y P.y u → MatrixLinearNs2860 u γ →
    Nat.Coprime N p → CoreArithmeticNs1734.CoreArithmeticNs1748 D t θ N → ad D.L ℝ P.y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = 0 → MatrixLinearNs2860 (fun M => (w M).1) w' → coreArithmeticDef_830 e γ θ w'⁻¹ 𝔱 →
    x ∈ D.submoduleAbsDef U P.y → (∀ z ∈ 𝔱, w' *ᵥ coreArithmeticDef_2748 p z ∈ submoduleDef_112 p U) → (∀ M, ConvexMeasureSitesNs p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, matrixMatrixDef_106 (w M).1 *ᵥ a ∈ U) →
    ∀ c', c ≤ c' → CoreArithmeticNs3352.IsArtinGaloisLePred100 (complexAnalyticDef_6 D.n) p ((N * p) ^ c') U t P.y x u w 𝔱
def linearRecurrenceDef_38 (n : ℕ) : ℕ := (4 * CoreArithmeticNs2564.K n + 1) ^ n
def artinGaloisDef_34 (n k : ℕ) : ℕ := (n * (linearRecurrenceDef_38 n * (4 * CoreArithmeticNs2564.K n) + 1) ^ (4 * CoreArithmeticNs2564.K n) + 1 + 1) * (4 * CoreArithmeticNs2564.K n) * linearRecurrenceDef_38 n + n * (n * (k * (linearRecurrenceDef_38 n * (4 * CoreArithmeticNs2564.K n))))
def absDef_26 (n k : ℕ) : ℕ := ((2 * artinGaloisDef_34 n k + 3) * artinGaloisDef_34 n k * 2 * k + 1) * (n * n + 1)
def IsLinearRecurrenceLePred8 : Prop := ArtinGaloisNs2186 fun {D C p _} e => ∀ c c₂ c₃ r₀ c₁ c', E.ArtinGaloisNs452 D → ArtinGaloisNs2926 e c → ArtinGaloisNs1958 (rfl : CoreArithmeticNs1734.IsArtinGaloisExistsPred504 = IsPrimePrimeExistsPred _) e c₂ → ArtinGaloisNs1958 (rfl : IsCoprimeMemPred4 = IsPrimePrimeExistsPred _) e c₃ →
  0 < r₀ → c₁ + (1 + c + c₁) * (absDef_26 D.n (complexAnalyticDef_6 D.n) + (absDef_26 D.n (complexAnalyticDef_6 D.n) + 1) * absDef_26 D.n (complexAnalyticDef_6 D.n)) ≤ c' →
  ∀ (P : ArtinGaloisNs1088 e) b γ u E f x w 𝔱 δ₀ δ, ComplexAnalyticNs18 P b γ → C.SchemesCurvesNs244 e.v.σ P.y P.y u → MatrixLinearNs2860 u γ → CoreArithmeticNs1450.PolynomialRingsNs1332 C e.v r₀ P.y u c₁ E f x w 𝔱 δ₀ δ →
    CoreArithmeticNs3352.IsArtinGaloisExistsPred146 p (p ^ c') δ

end PureShimuraBounds.LinearRecurrenceNs168
