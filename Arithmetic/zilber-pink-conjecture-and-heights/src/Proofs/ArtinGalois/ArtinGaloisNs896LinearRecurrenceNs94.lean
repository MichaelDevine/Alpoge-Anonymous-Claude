import Proofs.LinearRecurrence.PolynomialRingsNs606CoreArithmeticNs2466
import Proofs.ArtinGalois.CoreArithmeticNs2568MatrixLinearNs932
import Proofs.ArtinGalois.ComplexAnalyticNs108ArtinGaloisNs950

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896
open Matrix NumberField Module
open L (MatrixLinearNs2814)
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs CoreArithmeticNs24)
open E (AlgClosureLoc10 MatrixLinearNs2246 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (Val MatrixLinearNs2280 CoreArithmeticNs226 CoreArithmeticNs3798 PolynomialRingsNs8 MatrixLinearNs932)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 ArtinGaloisNs72)
open PureShimura.Top (IsMvpolyPolyMvpolyExistsPred18 ArtinGaloisNs1640)
variable (S : WittSubspaceNs1120)

abbrev LinearRecurrenceNs94 := RingAut ℂ
abbrev IsPolynomialRingsEqPred380 (k : AlgClosureLoc10) : Subgroup LinearRecurrenceNs94 := fixingSubgroup LinearRecurrenceNs94 (k : Set ℂ)
def IsMatrixLinearExistsPred618 (N : Subgroup LinearRecurrenceNs94) : Prop := ∃ k : AlgClosureLoc10, FiniteDimensional ℚ k ∧ IsPolynomialRingsEqPred380 k ≤ N
def ArtinGaloisNs1938 (r : ℕ) (N : Subgroup LinearRecurrenceNs94) : Prop := ∀ (q : ℕ) (O : ValuationSubring ℂ) σ, q.Prime → ¬ q ∣ r → O.valuation (q : ℂ) < 1 →
  MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1728 O σ → σ ∈ N
def FinrankSubmoduleStruct2 : Prop := ∃ c : ℕ, ∀ (N : Subgroup LinearRecurrenceNs94) (τ : LinearRecurrenceNs94) (r : ℕ) (𝓑 : Finset ℕ), IsMatrixLinearExistsPred618 N → (∀ σ ∈ N, τ * σ * τ⁻¹ ∈ N) → 0 < r → ArtinGaloisNs1938 r N →
  ∃ (p : ℕ) (v : ArtinGaloisNs2550 p), ArtinGaloisNs1064.LinearRecurrenceNatNs8 v ∧ ¬ p ∣ r ∧ p ∉ 𝓑 ∧ τ⁻¹ * v.σ ∈ N ∧ (p : ℝ) ≤ (N.index + Real.log r + 𝓑.card + 2) ^ c
def IsDiscrFinrankEqPred : Prop := ∀ (k : AlgClosureLoc10) [NumberField k], (IsPolynomialRingsEqPred380 k).index = finrank ℚ k ∧ ArtinGaloisNs1938 (discr k).natAbs (IsPolynomialRingsEqPred380 k)
def IsDiscrPrimeExistsPred2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : ArtinGaloisNs2550 l) (F : AlgClosureLoc10) [NumberField F], ∃ v : CoreArithmeticNs226 l, (∃ τ, v.ArtinGaloisNs78 τ ∧ CoreArithmeticNs2568.CoreArithmeticNs3388 F τ w.σ) ∧
  (w.σ ∈ IsPolynomialRingsEqPred380 F → ¬ (l : ℤ) ∣ discr F → (∀ z ∈ F, z ∈ v.κ.range) ∧ ∀ (m : ℕ) (u : ℂ), ∀ ζ ∈ F, 0 < m → u ^ m = l → ζ ^ m = 1 →
    ∃ τ, v.ArtinGaloisNs78 τ ∧ τ u = ζ * u)
def IsFinrankLogAbsExistsPred : Prop := ∀ (p : ℕ) (z : ℂ), p.Prime → IsAlgebraic ℚ z → (∀ (l : ℕ) [Fact l.Prime] (v : CoreArithmeticNs226 l), l ≠ p → v.ν z ≤ 1) →
  ∃ j : ℕ, IsIntegral ℤ ((p : ℂ) ^ j * z)
def PolynomialRingsStruct214 {n : ℕ} (g : CoreArithmeticNs1920 n ℂ) : Prop := ∀ z ∈ Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ g}, IsOfFinOrder z → z = 1
def IsAbelianHeightsExistsPred2 : Prop := ∀ n, (∀ (l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : CoreArithmeticNs1920 n ℚ_[l]), ArtinGaloisNs2372 (‖(l : ℚ_[l])‖ ^ 2) (g - 1) → PolynomialRingsStruct214 (g.map i)) ∧
  (∀ (l : ℕ) [Fact l.Prime] (v : CoreArithmeticNs226 l) (g : CoreArithmeticNs1920 n ℂ), MatrixLinearNs2280 v.toVal (v.ν l ^ 2) (g - 1) → PolynomialRingsStruct214 g) ∧
  ∀ (g : CoreArithmeticNs1920 n ℂ) (m : ℕ), IsUnit g → PolynomialRingsStruct214 g → 0 < m → g ∈ Algebra.adjoin ℂ {g ^ m}
def MvpolyPolyMatrixStruct6 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ), ∃ c : ℕ, ∀ (G : Type) [Group G]
  (ϱ : G →* Matrix κ κ ℚ_[l]) (i : ℚ_[l] →+* ℂ) (Q : Fin s → MvPolynomial (κ × κ) ℂ) (G₂ : Subgroup G) (g₀ : G),
  (∀ g a b, ‖(ϱ g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → G₂.Normal → G₂.index ≠ 0 →
  (∀ j, (Q j).totalDegree ≤ d ∧ ∃ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0) →
  ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (ε : ℝ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧ 0 < ε ∧
    (∀ g ∈ G₂, (∀ a b, ‖(ϱ g - 1) a b‖ < ε) → g ∈ N) ∧ ∀ g ∈ N, ∀ j, MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (Q j) ≠ 0

structure ArtinGaloisNs2828 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (k : AlgClosureLoc10) (y : IsPolynomialRingsEqPred490 D.n ℝ) where
  ϱ : ∀ (l : ℕ) [Fact l.Prime], IsPolynomialRingsEqPred380 k →* CoreArithmeticNs1920 D.n ℚ_[l]
  ex : ∀ σ : IsPolynomialRingsEqPred380 k, ∃ u, C.SchemesCurvesNs244 σ.1 y y u
  lim : ∀ (σ : IsPolynomialRingsEqPred380 k) u, C.SchemesCurvesNs244 σ.1 y y u → ∀ (l : ℕ) [Fact l.Prime], matrixDef_514 D.L (ϱ l σ) ∧ ∀ N : ℕ, 0 < N →
    ArtinGaloisNs2372 ‖(N : ℚ_[l])‖ (ϱ l σ - core_arithmetic_eq_lem_218 (matrixMatrixDef_106 (u N)))
  val_lt_lem_294 : ∀ N : ℕ, 0 < N → ∃ k' : AlgClosureLoc10, FiniteDimensional ℚ k' ∧ ∀ σ ∈ IsPolynomialRingsEqPred380 k', ∃ u, C.SchemesCurvesNs244 σ y y u ∧ MatrixLinearNs774 N (u N) 1
def IsPrimeEqPred10 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) k y, C.ArtinGaloisNs846 k y → Nonempty (ArtinGaloisNs2828 C k y)
def matrixDef_726 {n l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (ε : CoreArithmeticNs1920 n ℂ) (g : CoreArithmeticNs1920 n ℚ_[l]) : ℕ := poly_exists_lem_4 (ε * g.map i + (1 - ε))
def mvpoly_poly_exists_of_ideal_prime_lem (D : PolynomialRingsNs280) (s : CoreArithmeticNs1920 D.n ℂ) : Subalgebra ℂ (CoreArithmeticNs1920 D.n ℂ) := Algebra.adjoin ℂ (insert s (polynomial_rings_eq_of_matrix_lem_166 '' W.IsMvpolyPolyExistsPred54 D))
def PolynomialRingsNs1660 (D : PolynomialRingsNs280) (V : MatrixLinearNs1520 D.n) (a : IsPolynomialRingsEqPred490 D.n ℂ) : Prop := a ∈ matrix_linear_prop_lem_2132 D.L (core_arithmetic_le_lem V) ∧ (minpoly ℂ (ad D.L ℂ a)).Separable ∧
  ∀ b ∈ core_arithmetic_le_lem V, ad D.L ℂ a *ᵥ b = 0 → ad D.L ℂ b ∈ mvpoly_poly_exists_of_ideal_prime_lem D (ad D.L ℂ a)
def IsArtinGaloisMemPred40 {n : ℕ} (v : Val ℂ) (d : ℕ) (𝒜 : Subalgebra ℂ (CoreArithmeticNs1920 n ℂ)) : Prop := ∀ π ∈ 𝒜, π * π = π → MatrixLinearNs2280 v 1 ((d : ℂ) • π)
section
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {k : AlgClosureLoc10} {y : IsPolynomialRingsEqPred490 D.n ℝ} (R : ArtinGaloisNs2828 C k y)
def ArtinGaloisNs2828.ArtinGaloisNs2926 (N : ℕ) (σ τ : IsPolynomialRingsEqPred380 k) : Prop := ∀ (l : ℕ) [Fact l.Prime], ArtinGaloisNs2372 ‖(N : ℚ_[l])‖ (R.ϱ l σ - R.ϱ l τ)
def ArtinGaloisNs2828.Top (i : ℚ_[3] →+* ℂ) (σ : IsPolynomialRingsEqPred380 k) : Prop := R.ArtinGaloisNs2926 9 σ 1 ∧ ∀ ε, MatrixLinearNs120 D ε → ∀ τ, R.ArtinGaloisNs2926 9 τ 1 → matrixDef_726 i ε (R.ϱ 3 τ) ≤ matrixDef_726 i ε (R.ϱ 3 σ)
def ArtinGaloisNs2828.MatrixLinearNs2216 (σ : IsPolynomialRingsEqPred380 k) (p d : ℕ) : Prop := 0 < d ∧ ∀ (l : ℕ) [Fact l.Prime] (v : CoreArithmeticNs226 l) a, l ≠ p → MatrixLinearNs1324 D.L (R.ϱ l σ) a →
  IsArtinGaloisMemPred40 v.toVal d (mvpoly_poly_exists_of_ideal_prime_lem D (ad D.L ℂ (v.κ ∘ a))) ∧ ∀ U, MatrixLinearNs2246 D U y → PolynomialRingsNs1660 D (coreArithmeticDef_62 D U) (v.κ ∘ a)
end
def IsFinrankLogPrimeExistsPred : Prop := ∀ D D', IsMvpolyPolyMvpolyExistsPred18 D → IsMvpolyPolyMvpolyExistsPred18 D' → ∃ c : ℕ, ∀ y y' k η (R : ArtinGaloisNs2828 (S.C D) k y) (R' : ArtinGaloisNs2828 (S.C D') k y') i (N r : ℕ) (s : IsPolynomialRingsEqPred380 k),
  (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → (S.C D').ArtinGaloisNs846 k y' → (S.C D').PolynomialRingsNs56 k y' η → 0 < N → 0 < r → ArtinGaloisNs1938 r (IsPolynomialRingsEqPred380 k) →
  R.ArtinGaloisNs2926 9 s 1 → R'.ArtinGaloisNs2926 9 s 1 → ∃ (p : ℕ) (v : ArtinGaloisNs2550 p) (σ : IsPolynomialRingsEqPred380 k), ArtinGaloisNs1064.LinearRecurrenceNatNs8 v ∧ v.σ = σ ∧ ¬ p ∣ r ∧ R.Top i σ ∧ R'.Top i σ ∧
    R.ArtinGaloisNs2926 N σ s ∧ R'.ArtinGaloisNs2926 N σ s ∧ (p : ℝ) ≤ (finrank ℚ k + η + N + Real.log r + 2) ^ c

def PolynomialRingsNs402 {n l : ℕ} [Fact l.Prime] (p : ℕ) (w : ℕ → matrixLinearDef_768 n) (W : CoreArithmeticNs1920 n ℚ_[l]) : Prop := ∀ M, ConvexMeasureSitesNs p M → ArtinGaloisNs2372 ‖(M : ℚ_[l])‖ (W - core_arithmetic_eq_lem_218 (matrixMatrixDef_106 (w M).1))
def IsPrimeExistsPred94 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) k y (R : ArtinGaloisNs2828 C k y) (σ : IsPolynomialRingsEqPred380 k) p (v : ArtinGaloisNs2550 p) r₀ γ c E e x w 𝔱 δ₀ δ, 3 < p →
  C.SchemesCurvesNs244 σ.1 y y γ → CoreArithmeticNs1450.PolynomialRingsNs1332 C v r₀ y γ c E e x w 𝔱 δ₀ δ → ∀ (l : ℕ) [Fact l.Prime], l ≠ p → ∃ W, PolynomialRingsNs402 p w W ∧ matrixDef_514 D.L W ∧ PolynomialRingsChainNs4 D W ∧
    W * core_arithmetic_eq_lem_218 δ ^ e = R.ϱ l σ ^ (c * e) * W ∧ ∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ matrix_linear_eq_lem_11738 a = W *ᵥ matrix_linear_eq_lem_11738 a
def IsSeparableExistsPred12 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ x ∈ D.X, ∀ (η : CoreArithmeticNs1920 D.n ℚ) (N N' q : ℕ), MatrixLinearNs2814 D.L η → submoduleMatrixMatrixDef_2 η * ad D.L ℝ x = ad D.L ℝ x * submoduleMatrixMatrixDef_2 η →
  (∀ ω ∈ W.IsMvpolyPolyExistsPred54 D, η * ω = ω * η) → CoreArithmeticNs3878 (N * q) η → 0 < N' → IsIntegral ℤ ((N' : ℚ) • η) → (minpoly ℚ η).Separable ∧ ∃ d, 0 < d ∧ d ≤ (N + N' + 2) ^ c ∧
    ∀ v : Val ℂ, v.ν q = 1 → IsArtinGaloisMemPred40 v d (mvpoly_poly_exists_of_ideal_prime_lem D (polynomial_rings_eq_of_matrix_lem_166 η))
def IsSubmoduleSumIffPred4 : Prop := ∀ D : PolynomialRingsNs280, (∀ 𝔱 δ, D.cen 𝔱 = 𝔱 → Lie.MatrixLinearNs34 D.L δ → (∀ a ∈ 𝔱, δ *ᵥ a = a) → ∀ ω ∈ W.IsMvpolyPolyExistsPred54 D, δ * ω = ω * δ) ∧
  ∃ s : Finset (CoreArithmeticNs1920 D.n ℂ), (∀ ε, ε ∈ s ↔ MatrixLinearNs120 D ε) ∧ ∑ ε ∈ s, ε = 1 ∧ Submodule.span ℂ s = Submodule.span ℂ (polynomial_rings_eq_of_matrix_lem_166 '' W.IsMvpolyPolyExistsPred54 D) ∧
    ∀ ε ∈ s, (∀ i j, IsAlgebraic ℚ (ε i j)) ∧ ∀ ε' ∈ s, ε ≠ ε' → ε * ε' = 0
def IsArtinGaloisEqZeroPred : Prop := ∀ n (L : MatrixMatrixSumStruct n) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (T : CoreArithmeticNs2466 n K), (matrix_linear_nonempty_lem_12 L).Nonempty →
  (∀ s ∈ T, ∀ s' ∈ T, ad L K s *ᵥ s' = 0) → matrix_linear_prop_lem_2132 L T ≤ T → Nonempty (MatrixLinearNs932 L T)
def IsSeparableLePred2 : Prop := ∀ (D : PolynomialRingsNs280) U y a, D.CoreArithmeticNs236 (coreArithmeticDef_62 D U) y → a ∈ matrix_linear_prop_lem_2132 D.L (core_arithmetic_le_lem (coreArithmeticDef_62 D U)) → (minpoly ℂ (ad D.L ℂ a)).Separable →
  (∀ ε, MatrixLinearNs120 D ε → ∀ b ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U), poly_exists_lem_4 (ε * ad D.L ℂ (a + b)) ≤ poly_exists_lem_4 (ε * ad D.L ℂ a)) → PolynomialRingsNs1660 D (coreArithmeticDef_62 D U) a
def IsAbsMemPred40 : Prop := ∀ (D : PolynomialRingsNs280) U y, D.CoreArithmeticNs236 U y → D.CoreArithmeticNs236 (coreArithmeticDef_62 D U) y ∧ D.cen (coreArithmeticDef_62 D U) = D.cen U ∧ ∀ e, CoreArithmeticNs638 D U e → CoreArithmeticNs3798 D.L e ∧
  (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ a ∈ matrix_linear_prop_lem_2132 D.L (core_arithmetic_le_lem (coreArithmeticDef_62 D U)), ad D.L ℂ a * e = e * ad D.L ℂ a) ∧
  (∀ ω ∈ W.IsMvpolyPolyExistsPred54 D, ∃ z : ℂ, e * polynomial_rings_eq_of_matrix_lem_166 ω = z • e) ∧ (core_arithmetic_le_lem U).map e.mulVecLin = LinearMap.range e.mulVecLin ∧
  ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, (∀ a ∈ coreArithmeticDef_62 D U, matrixMatrixDef_106 γ.1 *ᵥ a ∈ coreArithmeticDef_62 D U) → polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 γ.1) * e = e * polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 γ.1)
def IsPrimeLePred96 : Prop := ∀ D U₀, ArtinGaloisNs1640 D U₀ → ∀ y ∈ matrixLinearDef_666 U₀, ∀ k η (R : ArtinGaloisNs2828 (S.C D) k y) i σ, (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → R.Top i σ →
  ∀ (l : ℕ) [Fact l.Prime] (v : CoreArithmeticNs226 l) ε τ, MatrixLinearNs120 D ε → R.ArtinGaloisNs2926 (l ^ 2) τ 1 → matrixDef_726 v.κ ε (R.ϱ l τ) ≤ matrixDef_726 i ε (R.ϱ 3 σ)
def IsFinrankLogExistsPred : Prop := ∀ D U₀, ArtinGaloisNs1640 D U₀ → ∃ (c N₀ : ℕ) (ζ : ℂ), 0 < N₀ ∧ IsAlgebraic ℚ ζ ∧ ∀ y ∈ matrixLinearDef_666 U₀, ∀ k η (R : ArtinGaloisNs2828 (S.C D) k y),
  (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → ζ ∈ k → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ (finrank ℚ k + η + 2) ^ c ∧
    ∀ p (v : ArtinGaloisNs2550 p) (σ : IsPolynomialRingsEqPred380 k) i, ArtinGaloisNs1064.LinearRecurrenceNatNs8 v → v.σ = σ → ¬ p ∣ r → R.ArtinGaloisNs2926 N₀ σ 1 → R.Top i σ → ∃ d ≤ p ^ c, R.MatrixLinearNs2216 σ p d
def IsArtinGaloisEqPred928 : Prop := ∀ (D : PolynomialRingsNs280) U y a, D.CoreArithmeticNs236 (coreArithmeticDef_62 D U) y → IsMatrixLinearExistsPred124 D (coreArithmeticDef_62 D U) → PolynomialRingsNs1660 D (coreArithmeticDef_62 D U) a →
  let 𝔰 := core_arithmetic_le_lem (coreArithmeticDef_62 D U) ⊓ LinearMap.ker (ad D.L ℂ a).mulVecLin
  (∀ b, ad D.L ℂ a *ᵥ b = 0 → ∀ s ∈ 𝔰, ad D.L ℂ s *ᵥ b = 0) ∧ ∀ b, (∀ s ∈ 𝔰, ad D.L ℂ s *ᵥ b = 0) → b ∈ 𝔰 ⊔ core_arithmetic_le_lem (D.cen (coreArithmeticDef_62 D U))
def MatrixStruct20 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, 0 < c ∧ ∀ U y a (v : Val ℂ) (d N : ℕ) P, D.CoreArithmeticNs236 (coreArithmeticDef_62 D U) y → IsMatrixLinearExistsPred124 D (coreArithmeticDef_62 D U) → PolynomialRingsNs1660 D (coreArithmeticDef_62 D U) a →
  IsArtinGaloisMemPred40 v d (mvpoly_poly_exists_of_ideal_prime_lem D (ad D.L ℂ a)) → D.MatrixLinearNs80 (coreArithmeticDef_62 D U) N P → MatrixLinearNs2280 v (v.ν N) (((c * d ^ 2 : ℕ) : ℂ) • P.map (Int.cast : ℤ → ℂ))

def IsPrimeNormEqZeroPred : Prop := ∀ (D : PolynomialRingsNs280) (l : ℕ) [Fact l.Prime] (g : CoreArithmeticNs1920 D.n ℚ_[l]) γ (t : IsPolynomialRingsEqPred490 D.n ℤ), (∀ j : ℕ, ArtinGaloisNs2372 (‖(l : ℚ_[l])‖ ^ j) (g - core_arithmetic_eq_lem_218 (matrixMatrixDef_106 (γ (l ^ j))))) →
  (∀ a b, g *ᵥ a = a → g *ᵥ b = b → ad D.L ℚ_[l] (matrix_linear_eq_lem_11738 (submoduleDef_248 t)) *ᵥ a = 0 → ad D.L ℚ_[l] (matrix_linear_eq_lem_11738 (submoduleDef_248 t)) *ᵥ b = 0 → ad D.L ℚ_[l] a *ᵥ b = 0) →
  CoreArithmeticNs1450.MatrixLinearNs2330 l γ t
def PolynomialRingsNs1888 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ y U t B, CoreArithmeticNs4008 D y U t B → IsMatrixLinearExistsPred124 D (coreArithmeticDef_62 D U) → CoreArithmeticNs1734.GeneralPosition D (coreArithmeticDef_62 D U ⊔ prod_eq_of_matrix_sum_lem D U t) t y ∧
  (∃ N ≤ (B + 2) ^ c, D.SchemesCurvesNs30 (coreArithmeticDef_62 D U ⊔ prod_eq_of_matrix_sum_lem D U t) N) ∧ D.deriv_sum_eq_of_coeff_lem (coreArithmeticDef_62 D U ⊔ prod_eq_of_matrix_sum_lem D U t) = coreArithmeticDef_62 D U ∧
  ∀ x, D.ConvexMeasureNs1540 (coreArithmeticDef_62 D U ⊔ prod_eq_of_matrix_sum_lem D U t) x → x ∈ D.submoduleAbsDef (coreArithmeticDef_62 D U) y
def IsArtinGaloisPropPred68 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (y : IsPolynomialRingsEqPred490 D.n ℝ) (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) {p : ℕ} (v : ArtinGaloisNs2550 p) (E : ℕ) (x : IsPolynomialRingsEqPred490 D.n ℝ) (w : ℕ → matrixLinearDef_768 D.n)
    (𝔱 : MatrixLinearNs1520 D.n) (δ₀ : CoreArithmeticNs1920 D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.SchemesCurvesNs244 v.σ y y γ ∧ CoreArithmeticNs1450.PolynomialRingsNs1332 C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  PolynomialRingsNs1684.Sub p E (coreArithmeticDef_62 D U ⊔ prod_eq_of_matrix_sum_lem D U t) t y x γ w 𝔱
def IsPolynomialRingsEqPred850 : Prop := ∀ D U₀, ArtinGaloisNs1640 D U₀ → ArtinGaloisNs72 D → ∃ c N₀ : ℕ, 0 < N₀ ∧ ∀ y ∈ matrixLinearDef_666 U₀, ∀ k η U t (B : ℕ), (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η →
  CoreArithmeticNs4008 D y U t B → let X : ℝ := finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : AlgClosureLoc10), 0 < r ∧ Real.log r ≤ X ^ c ∧ FiniteDimensional ℚ k₁ ∧ finrank ℚ ↥(k ⊔ k₁) ≤ c * finrank ℚ k ∧ ArtinGaloisNs1938 r (IsPolynomialRingsEqPred380 k₁) ∧
    ∀ k' (R : ArtinGaloisNs2828 (S.C D) k' y) p (v : ArtinGaloisNs2550 p) (σ : IsPolynomialRingsEqPred380 k') d, k₁ ≤ k' → ArtinGaloisNs1064.LinearRecurrenceNatNs8 v → v.σ = σ → ¬ p ∣ r → R.ArtinGaloisNs2926 N₀ σ 1 → R.MatrixLinearNs2216 σ p d →
      ∃ E x w 𝔱 δ₀, IsArtinGaloisPropPred68 (S.C D) y U t v E x w 𝔱 δ₀ ∧ (E : ℝ) ≤ (X + p) ^ c
def ContClosedLogStruct : Prop := ∀ n n' (L : MatrixMatrixSumStruct n) (L' : MatrixMatrixSumStruct n') T (_ : MatrixLinearNs932 L T) (e : CoreArithmeticNs1920 n ℂ) e' ψ δ (𝒜 : Subalgebra ℂ (CoreArithmeticNs1920 n' ℂ)),
  (matrix_linear_mem_lem_2370 L ℂ).det ≠ 0 → PolynomialRingsNs8 L L' e e' ψ → (∀ s ∈ T, ad L ℂ s * e = e * ad L ℂ s ∧ δ *ᵥ s = s ∧ ad L' ℂ (ψ *ᵥ s) ∈ 𝒜) → MatrixLinearNs2814 L δ →
  ∀ π ∈ Algebra.adjoin ℂ {δ}, π * π = π → ∃ π' ∈ 𝒜, π' * π' = π' ∧ ψ * π = π' * ψ

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) (e : CoreArithmeticNs1920 n ℂ)
def IsArtinGaloisEqPred2136 (g : CoreArithmeticNs1920 n ℂ) : Prop := IsUnit g ∧ g * e = e * g ∧ ∀ x, g * ad L ℂ (e *ᵥ x) * e = ad L ℂ (g *ᵥ e *ᵥ x) * g * e
def MatrixLinearNs974 : Submonoid (CoreArithmeticNs1920 n ℂ) := .closure {g | IsArtinGaloisEqPred2136 L e g ∧ PolynomialRingsStruct214 g}
variable (𝔰 h_step_hyp_14738 : CoreArithmeticNs2466 n ℂ)
def CombinatoricsGraphAlgNs : Prop := (∀ b, b ∈ 𝔰 ↔ e *ᵥ b = b ∧ ∀ s ∈ 𝔰, ad L ℂ s *ᵥ b = 0) ∧ ∀ s ∈ 𝔰, (minpoly ℂ (ad L ℂ s * e)).Separable
def cont_measurable_norm_eq_lem : Set (IsPolynomialRingsEqPred490 n ℂ) := {ν ∈ 𝔰 | ∀ z ∈ spectrum ℂ (ad L ℂ ν * e), ∃ q : ℚ, z = q}
def CombinatoricsGraphNs300 : Set (CoreArithmeticNs1920 n ℂ) := {g ∈ MatrixLinearNs974 L e | 𝔰.map g.mulVecLin = 𝔰}
def IsArtinGaloisMemPred66 (τ : LinearRecurrenceNs94) (ω g : CoreArithmeticNs1920 n ℂ) : Prop := 𝔰.map g.mulVecLin = h_step_hyp_14738 ∧ ∀ ν ∈ cont_measurable_norm_eq_lem L e 𝔰, τ ∘ (g *ᵥ ν) = g *ᵥ ω *ᵥ ν
def SchemesCurvesStruct258 (K : AlgClosureLoc10) : Prop := ∀ ω ∈ CombinatoricsGraphNs300 L e 𝔰, ∃ τ ∈ IsPolynomialRingsEqPred380 K, IsArtinGaloisMemPred66 L e 𝔰 𝔰 τ ω 1
end
def IsMatrixLinearLePred62 (P : ℕ → ∀ {n : ℕ}, MatrixMatrixSumStruct n → CoreArithmeticNs1920 n ℂ → CoreArithmeticNs2466 n ℂ → Prop) : Prop := ∀ n, ∃ c, ∀ (L : MatrixMatrixSumStruct n) e 𝔰, (matrix_linear_mem_lem_2370 L ℂ).det ≠ 0 → CoreArithmeticNs3798 L e →
  CombinatoricsGraphAlgNs L e 𝔰 → P c L e 𝔰
def MatrixLinearNs126 : Prop := IsMatrixLinearLePred62 fun c _ L e 𝔰 => (∃ s : Finset _, s.card ≤ c ∧ ↑s ⊆ CombinatoricsGraphNs300 L e 𝔰 ∧ ∀ ω ∈ CombinatoricsGraphNs300 L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b) ∧
  (∀ ν ∈ 𝔰, ν ≠ 0 → 𝔰 ≤ Submodule.span ℂ ((· *ᵥ ν) '' CombinatoricsGraphNs300 L e 𝔰)) ∧ 𝔰 ≤ Submodule.span ℂ (cont_measurable_norm_eq_lem L e 𝔰)
def IsArtinGaloisExistsPred580 : Prop := IsMatrixLinearLePred62 fun _ _ L e 𝔰 => ∀ h_step_hyp_14738 K a a', IsArtinGaloisEqPred2136 L e a → IsArtinGaloisEqPred2136 L e a' →
  (∀ ω ∈ CombinatoricsGraphNs300 L e 𝔰, ∃ τ ∈ IsPolynomialRingsEqPred380 K, ∃ g ∈ MatrixLinearNs974 L e, IsArtinGaloisMemPred66 L e 𝔰 h_step_hyp_14738 τ ω (a' * g * a)) → SchemesCurvesStruct258 L e h_step_hyp_14738 K
def MatrixLinearNs310 : Prop := IsMatrixLinearLePred62 fun _ _ L e 𝔰 => ∀ ω ∈ CombinatoricsGraphNs300 L e 𝔰, ∃ (m : ℕ) (ζ : ℂ) (h : _), 0 < m ∧ ζ ^ m = 1 ∧ e *ᵥ h = h ∧ (∀ b, e *ᵥ b ∈ abs_exists_lem L h) ∧
  ∀ g : CoreArithmeticNs1920 _ ℂ, (∀ k, ∀ b ∈ wt L h k, e *ᵥ b = b → g *ᵥ b = ζ ^ k • b) → ∀ b ∈ 𝔰, g *ᵥ b = ω *ᵥ b
def IsPrimeExistsPred34 : Prop := IsMatrixLinearLePred62 fun _ n L e 𝔰 => ∀ ω ∈ CombinatoricsGraphNs300 L e 𝔰, ∀ (K : AlgClosureLoc10) (r : ℕ), FiniteDimensional ℚ K → 0 < r → (∀ i j, e i j ∈ K) →
  (∀ ν ∈ cont_measurable_norm_eq_lem L e 𝔰, ∀ i, ν i ∈ K) → ∃ (l : ℕ) (_ : Fact l.Prime) (v : CoreArithmeticNs226 l) (τ : LinearRecurrenceNs94) (a : IsPolynomialRingsEqPred490 n ℚ_[l]) (h_step_hyp_14738 : _), ¬ l ∣ r ∧
    (∀ z ∈ K, z ∈ v.κ.range) ∧ v.ArtinGaloisNs78 τ ∧ v.κ ∘ a ∈ h_step_hyp_14738 ∧ (∀ b, e *ᵥ b = b → ad L ℂ (v.κ ∘ a) *ᵥ b = 0 → b ∈ h_step_hyp_14738) ∧
    ∃ g ∈ MatrixLinearNs974 L e, IsArtinGaloisMemPred66 L e 𝔰 h_step_hyp_14738 τ ω g

section
variable {n l : ℕ} [Fact l.Prime] (L : MatrixMatrixSumStruct n)
def tensorKronecker (a : IsPolynomialRingsEqPred490 n ℚ_[l]) : CoreArithmeticNs2466 n ℚ_[l] := LinearMap.ker (ad L ℚ_[l] a).mulVecLin
def IsPolynomialRingsExistsPred208 (V : CoreArithmeticNs2466 n ℚ_[l]) (v : CoreArithmeticNs1920 n ℚ_[l]) : Prop := MatrixLinearNs2814 L v ∧ ArtinGaloisNs2372 (‖(l : ℚ_[l])‖ ^ 2) (v - 1) ∧
  v - 1 ∈ NonUnitalAlgebra.adjoin ℚ_[l] (ad L ℚ_[l] '' V)
def IsCoreArithmeticEqPred1610 (a : IsPolynomialRingsEqPred490 n ℚ_[l]) : Prop := ‖a‖ ≤ 1 ∧ (∀ b ∈ tensorKronecker L a, ad L ℚ_[l] b ∈ Algebra.adjoin ℚ_[l] {ad L ℚ_[l] a}) ∧ ∃ f : Polynomial ℤ,
  f.Monic ∧ Polynomial.aeval (ad L ℚ_[l] a) f = 0 ∧ (f.map (Int.castRingHom (ZMod l))).Separable
def MatrixLinearNs342 (π : CoreArithmeticNs1920 n ℚ_[l]) (V : CoreArithmeticNs2466 n ℚ_[l]) : Prop := ArtinGaloisNs2372 1 π ∧ π * π = π ∧ πᵀ * matrix_linear_mem_lem_2370 L ℚ_[l] = matrix_linear_mem_lem_2370 L ℚ_[l] * π ∧
  LinearMap.range π.mulVecLin = V ∧ Lie.Sub L V
def PolynomialRingsNs756 (c : ℕ) (V T : CoreArithmeticNs2466 n ℚ_[l]) (g : CoreArithmeticNs1920 n ℚ_[l]) : Prop := ∀ x ∈ V, ∃ x₀ ∈ V ⊓ T, ‖x - x₀‖ ≤ (l : ℝ) ^ c * ‖g *ᵥ x - x‖
def sumDef_80 (l : ℕ) [Fact l.Prime] (U : MatrixLinearNs1520 n) : CoreArithmeticNs2466 n ℚ_[l] := Submodule.span ℚ_[l] (matrix_linear_eq_lem_11738 '' (U : Set (IsPolynomialRingsEqPred490 n ℚ)))
end
def IsPolynomialRingsPropPred24 (P : ∀ {n : ℕ} (_ : MatrixMatrixSumStruct n) (l : ℕ) [Fact l.Prime], Prop) : Prop := ∀ n (L : MatrixMatrixSumStruct n) (l : ℕ) [Fact l.Prime],
  (matrix_linear_nonempty_lem_12 L).Nonempty → P L l
def IsNormExistsPred72 : Prop := IsPolynomialRingsPropPred24 fun L l _ => ∀ (V : CoreArithmeticNs2466 _ ℚ_[l]) (b : ℝ), ∀ a ∈ V, ∀ a' ∈ V, Lie.Sub L V → 1 ≤ b → ‖a‖ ≤ 1 →
  (∀ x ∈ V ⊓ tensorKronecker L a, V ⊓ tensorKronecker L a ≤ tensorKronecker L x) →
  (∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ x - ad L ℚ_[l] a *ᵥ z ∈ tensorKronecker L a) → b ^ 4 * ‖a' - a‖ ≤ ‖(l : ℚ_[l])‖ ^ 3 →
  ∃ v, IsPolynomialRingsExistsPred208 L V v ∧ (V ⊓ tensorKronecker L a).map v.mulVecLin = V ⊓ tensorKronecker L a'
def CoreArithmeticNs1770 : Prop := IsPolynomialRingsPropPred24 fun L l _ => ∀ (G : Type) [Group G] (ϱ : G →* CoreArithmeticNs1920 _ ℚ_[l]) (G₀ : Subgroup G), (∀ g, matrixDef_514 L (ϱ g)) → G₀.index ≠ 0 →
  ∀ x ∈ Submodule.span ℚ_[l] {a | ∃ g, MatrixLinearNs1324 L (ϱ g) a}, ∀ ε > 0, ∃ g₀ ∈ G₀, ∃ δ > 0, ∀ g, matrixDef_514 L g → ArtinGaloisNs2372 δ (g - ϱ g₀) →
    ∃ (a : _) (c : ℚ_[l]), MatrixLinearNs1324 L g (c • a) ∧ c ≠ 0 ∧ ‖a - x‖ < ε
def IsFinrankNormExistsPred : Prop := IsPolynomialRingsPropPred24 fun L l _ => ∀ (a : IsPolynomialRingsEqPred490 _ ℚ_[l]) π V T' g g' (c : ℕ), IsCoreArithmeticEqPred1610 L a → MatrixLinearNs342 L π V → a ∈ matrix_linear_prop_lem_2132 L V → PolynomialRingsNs756 c V (tensorKronecker L a) g →
  ArtinGaloisNs2372 (‖(l : ℚ_[l])‖ ^ (c + 3)) (g - g') → T' ≤ V → (∀ x ∈ T', g' *ᵥ x = x ∧ T' ≤ tensorKronecker L x) →
  finrank ℚ_[l] ↥(V ⊓ tensorKronecker L a) ≤ finrank ℚ_[l] T' → ∃ v, IsPolynomialRingsExistsPred208 L V v ∧ (V ⊓ tensorKronecker L a).map v.mulVecLin = T'
def IsDetNormExistsPred4 : Prop := IsPolynomialRingsPropPred24 fun {n} L l _ => n < l → ‖(matrix_linear_mem_lem_2370 L ℚ_[l]).det‖ = 1 → ∀ π (V : CoreArithmeticNs2466 _ ℚ_[l]), MatrixLinearNs342 L π V → (∃ x ∈ V, ¬ V ≤ tensorKronecker L x) →
  ∃ x ∈ V, ∃ z ∈ V, ad L ℚ_[l] x *ᵥ z ≠ 0 ∧ IsNilpotent (ad L ℚ_[l] (ad L ℚ_[l] x *ᵥ z))
def IsDetNormExistsPred : Prop := IsPolynomialRingsPropPred24 fun {n} L l _ => 2 * n < l → ‖(matrix_linear_mem_lem_2370 L ℚ_[l]).det‖ = 1 → ∀ (a : IsPolynomialRingsEqPred490 _ ℚ_[l]) π V g s, IsCoreArithmeticEqPred1610 L a → MatrixLinearNs342 L π V →
  a ∈ matrix_linear_prop_lem_2132 L V → matrixDef_514 L g → matrixDef_514 L s → (∀ x ∈ tensorKronecker L a, g *ᵥ x = x ∧ s *ᵥ x = x) → PolynomialRingsNs756 0 ⊤ (tensorKronecker L a) s → ¬ PolynomialRingsNs756 (2 * n) V (tensorKronecker L a) g →
  ∃ Z ∈ V, IsNilpotent (ad L ℚ_[l] Z) ∧ let u := IsNilpotent.exp (ad L ℚ_[l] Z)
    ArtinGaloisNs2372 (l ^ n) u ∧ ArtinGaloisNs2372 (l ^ n) u⁻¹ ∧ ArtinGaloisNs2372 1 (u⁻¹ * g * u) ∧ ¬ ArtinGaloisNs2372 1 (u⁻¹ * s * u)

structure MatrixLinearNs862 (D : PolynomialRingsNs280) (𝔱 : MatrixLinearNs1520 D.n) (B : ℕ) (a : IsPolynomialRingsEqPred490 D.n ℤ) (f : Polynomial ℤ) (d : ℕ) : Prop where
  ker : ∀ b, (b ∈ 𝔱 ↔ ad D.L ℚ (submoduleDef_248 a) *ᵥ b = 0) ∧ (b ∈ 𝔱 → ad D.L ℚ b ∈ Algebra.adjoin ℚ {ad D.L ℚ (submoduleDef_248 a)})
  matrix_linear_eq_of_mvpoly_poly_lem_274 : f.Monic ∧ f.natDegree ≤ D.n + 1 ∧ f.eval 0 = 0 ∧ Polynomial.aeval (ad D.L ℤ a) f = 0 ∧ ∀ z ∈ f.rootSet ℂ, ‖z‖ ≤ B
  artin_galois_exists_lem_598 : 0 < d ∧ d ≤ B ∧ (d : Polynomial ℤ) ∈ Ideal.span {f, f.derivative}
def combinatoricsGraphDef_604 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ 𝔱 x δ N, D.ConvexMeasureNs1540 𝔱 x → D.cen 𝔱 = 𝔱 → D.Hom D δ → CoreArithmeticNs3878 N δ → (∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) →
  ∃ a f d, MatrixLinearNs862 D 𝔱 ((N + 2) ^ c) a f d
def IsDiffLePred : Prop := ∀ (D : PolynomialRingsNs280) 𝔱 B a f d val_fld_846 B' a' f' d', MatrixLinearNs862 D 𝔱 B a f d → MatrixLinearNs862 D val_fld_846 B' a' f' d' → finrank ℚ 𝔱 = finrank ℚ val_fld_846
def measurableDef_2 {n : ℕ} (e : CoreArithmeticNs1920 n ℂ) (𝔱 : MatrixLinearNs1520 n) : CoreArithmeticNs2466 n ℂ := (core_arithmetic_le_lem 𝔱).map e.mulVecLin
def IsMvpolyPolyExistsPred266 : Prop := ∀ (D : PolynomialRingsNs280) U y e 𝔱 B a f d, D.CoreArithmeticNs236 U y → CoreArithmeticNs638 D U e → MatrixLinearNs862 D 𝔱 B a f d → 𝔱 ≤ coreArithmeticDef_62 D U ⊔ D.cen U →
  Nonempty (MatrixLinearNs932 D.L (core_arithmetic_le_lem 𝔱)) ∧ CombinatoricsGraphAlgNs D.L e (measurableDef_2 e 𝔱) ∧ measurableDef_2 e 𝔱 ≤ core_arithmetic_le_lem 𝔱 ∧ measurableDef_2 e 𝔱 = measurableDef_2 e (𝔱 ⊓ coreArithmeticDef_62 D U) ∧
    let F := IntermediateField.adjoin ℚ (f.rootSet ℂ); (∀ i j, e i j ∈ F) ∧ ∀ ν ∈ cont_measurable_norm_eq_lem D.L e (measurableDef_2 e 𝔱), ∀ i, ν i ∈ F
def normSumDef_14 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ 𝔱 x B a f d, D.ConvexMeasureNs1540 𝔱 x → MatrixLinearNs862 D 𝔱 B a f d → ∃ d', 0 < d' ∧ d' ≤ (B + 2) ^ c ∧
  ∀ (l : ℕ) [Fact l.Prime] (N : ℕ), ¬ l ∣ d' → 0 < N → N.Coprime l → ∃ (s : CoreArithmeticNs1920 D.n ℚ) (q : ℕ) (A : CoreArithmeticNs1920 D.n ℤ), D.Hom D s ∧
    (∀ b ∈ 𝔱, s *ᵥ b = b) ∧ q.Coprime (l * N) ∧ CoreArithmeticNs3878 q s ∧ (q : ℚ) • (s - 1) = (N : ℚ) • matrixMatrixDef_106 A ∧ PolynomialRingsNs756 0 ⊤ (sumDef_80 l 𝔱) (core_arithmetic_eq_lem_218 s)
def MatrixLinearStruct36 (Q : ℕ → ∀ {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {k y}, ArtinGaloisNs2828 C k y → MatrixLinearNs1520 D.n → IsPolynomialRingsEqPred490 D.n ℤ → ℕ → Prop) : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ,
  ∀ k y (R : ArtinGaloisNs2828 (S.C D) k y) U t B, (S.C D).ArtinGaloisNs846 k y → CoreArithmeticNs4008 D y U t B → Q c R U t B
def IsAbsExistsPred366 : Prop := MatrixLinearStruct36 S fun c D C k y R U t B => ∀ p (v : ArtinGaloisNs2550 p) (σ : IsPolynomialRingsEqPred380 k) E x w 𝔱 δ₀, v.σ = σ → IsArtinGaloisPropPred68 C y U t v E x w 𝔱 δ₀ →
  ∃ (d : ℕ) (𝓑 : Finset ℕ), 0 < d ∧ d ≤ (B + E + 2) ^ c ∧ 2 ^ 𝓑.card ≤ E ∧ ∀ (l : ℕ) [Fact l.Prime] W, ¬ l ∣ d * p → l ∉ 𝓑 →
    PolynomialRingsNs402 p w W → PolynomialRingsNs756 c (sumDef_80 l (coreArithmeticDef_62 D U)) ((sumDef_80 l 𝔱).map W.mulVecLin) (R.ϱ l σ)
def ArtinGaloisNs950 {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {k y} (R : ArtinGaloisNs2828 C k y) (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (e : CoreArithmeticNs1920 D.n ℂ) (K : AlgClosureLoc10) (N : ℕ) (s : IsPolynomialRingsEqPred380 k) : Prop :=
  0 < N ∧ ∀ p (v : ArtinGaloisNs2550 p) (σ : IsPolynomialRingsEqPred380 k) E x w 𝔱 δ₀, v.σ = σ → ¬ p ∣ N → R.ArtinGaloisNs2926 N σ s → IsArtinGaloisPropPred68 C y U t v E x w 𝔱 δ₀ → SchemesCurvesStruct258 D.L e (measurableDef_2 e 𝔱) K
def ArtinDedekindLSeries : Prop := MatrixLinearStruct36 S fun _ D _ k _ R U t _ => ∀ e (K : AlgClosureLoc10) (G₀ : Subgroup (IsPolynomialRingsEqPred380 k)), CoreArithmeticNs638 D U e → FiniteDimensional ℚ K → G₀.index ≠ 0 →
  ∃ N, ∃ s ∈ G₀, ArtinGaloisNs950 R U t e K N s
def IsTotDegExistsPred4 : Prop := ∀ f : ℕ, MatrixLinearStruct36 S fun c D C k y R U t B => ∀ e (K : AlgClosureLoc10) [NumberField K] p (v : ArtinGaloisNs2550 p) (σ : IsPolynomialRingsEqPred380 k) (E : ℕ) x w 𝔱 δ₀, CoreArithmeticNs638 D U e →
  finrank ℚ K ≤ f → v.σ = σ → IsArtinGaloisPropPred68 C y U t v E x w 𝔱 δ₀ → SchemesCurvesStruct258 D.L e (measurableDef_2 e 𝔱) K →
  ∃ N, ArtinGaloisNs950 R U t e K N σ ∧ (N : ℝ) ≤ (B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2) ^ c
def IsConvexMeasureEqPred224 : Prop := ∀ D' : PolynomialRingsNs280, MatrixLinearStruct36 S fun c D C k y R U t _ => ∀ y' (R' : ArtinGaloisNs2828 (S.C D') k y') U' β e e' ψ (K : AlgClosureLoc10) p (v : ArtinGaloisNs2550 p) (σ : IsPolynomialRingsEqPred380 k)
  (E d m : ℕ) x w 𝔱 δ₀, MatrixLinearNs2246 D' U' y' → CoreArithmeticNs6 ψ U U' β e e' → v.σ = σ → IsArtinGaloisPropPred68 C y U t v E x w 𝔱 δ₀ → SchemesCurvesStruct258 D.L e (measurableDef_2 e 𝔱) K → R'.MatrixLinearNs2216 σ p d →
  0 < m → (∀ (l : ℕ) [Fact l.Prime] (j : ℕ), ∀ a ∈ U, R'.ϱ l σ ^ (m * j) *ᵥ matrix_linear_eq_lem_11738 (β *ᵥ a) = injDef_100 β *ᵥ R.ϱ l σ ^ (m * j) *ᵥ matrix_linear_eq_lem_11738 a) →
  ∀ M, ConvexMeasureSitesNs p M → ∃ x' val_fld_846 δ, minpoly ℚ δ = minpoly ℚ δ₀ ∧ WittSubspaceNs24 D y U t ((E + d) ^ c) x' val_fld_846 δ ∧ MatrixLinearNs1280 ψ p ((E + d) ^ c) δ ∧ IsMvpolyPolyEqZeroPred22 D K e val_fld_846 ∧
    CoreArithmeticNs24 C v ((E + d) ^ c) M x' y ∧ CoreArithmeticNs24 C v ((E + d) ^ c) M y x'

def IsArtinGaloisEqPred120 : Prop := Ext S → IsFinrankLogPrimeExistsPred S
def IsArtinGaloisEqPred482 : Prop := Ext S → IsPrimeMemPred6 S → IsFinrankLogExistsPred S
def IsPolynomialRingsEqPred156 : Prop := Ext S → IsLinearRecurrenceLePred2 → IsPolynomialRingsEqPred850 S
def IsConvexMeasureEqPred46 : Prop := IsSubmodulePrimeCoprimeExistsPred → IsLinearRecurrenceLePred2 → IsAbsExistsPred366 S
def IsArtinGaloisEqPred2160 : Prop := PolynomialRingsMapsNs → IsPrimeMemPred6 S → IsLinearRecurrenceLePred2 → ArtinDedekindLSeries S
def IsArtinGaloisEqPred18 : Prop := PolynomialRingsMapsNs → IsLinearRecurrenceLePred2 → IsAbsExistsPred366 S → IsTotDegExistsPred4 S
def IsArtinGaloisEqPred2042 : Prop := CoreArithmeticNs1450.IsArtinGaloisEqPred1820 S → IsLinearRecurrenceLePred2 → IsConvexMeasureEqPred224 S
def IsMatrixLinearEqPred698 : Prop := IsLinearRecurrenceLePred2 → IsFinrankLogPrimeExistsPred S → IsFinrankLogExistsPred S → ArtinGaloisNs1956 S
def IsLinearRecurrenceEqPred98 : Prop := IsFinrankLogPrimeExistsPred S → IsFinrankLogExistsPred S → IsPolynomialRingsEqPred850 S → ArtinDedekindLSeries S → IsTotDegExistsPred4 S → IsConvexMeasureEqPred224 S → IsSubmoduleMatrixSumExistsPred S
theorem core_arithmetic_eq_lem_224 (a : IsArtinGaloisEqPred120 S) (b : IsArtinGaloisEqPred482 S) (c : IsPolynomialRingsEqPred156 S) (d : IsConvexMeasureEqPred46 S) (e : IsArtinGaloisEqPred2160 S) (f : IsArtinGaloisEqPred18 S) (g : IsArtinGaloisEqPred2042 S) (h : IsMatrixLinearEqPred698 S)
    (i : IsLinearRecurrenceEqPred98 S) (x : Ext S) (r : IsPrimeMemPred6 S) (t : IsLinearRecurrenceLePred2) : ArtinGaloisNs1956 S ∧ IsSubmoduleMatrixSumExistsPred S :=
  ⟨h t (a x) (b x r), i (a x) (b x r) (c x t) (e x.ar.2.1 r t) (f x.ar.2.1 t (d x.ar.2.2.2.2.2.2.2 t)) (g x.abs_exists_lem_148.2.2.2.2.1 t)⟩
end PureShimura.ArtinGaloisNs896
