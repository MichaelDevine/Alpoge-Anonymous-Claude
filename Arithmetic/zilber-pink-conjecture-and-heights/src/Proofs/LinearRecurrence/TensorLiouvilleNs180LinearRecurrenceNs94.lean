import Proofs.ArtinGalois.ArtinGaloisNs1064LinearRecurrenceNat
import Proofs.ArtinGalois.EPolynomialRingsMaps

set_option autoImplicit false
noncomputable section
namespace PureShimura.TensorLiouvilleNs180
open Matrix Polynomial
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 Eqv val_iff_lem_160)
open ArtinGaloisNs1064 (LinearRecurrenceNatNs8)
open Top (CoreArithmeticNs2402)

abbrev LinearRecurrenceNs94 := ℂ ≃+* ℂ
def ConvexMeasureConeNs2 (k : CoreArithmeticNs2402) (σ : LinearRecurrenceNs94) : Prop := ∀ a ∈ k, σ a = a
def One {p : ℕ} (v : ArtinGaloisNs2550 p) (k : CoreArithmeticNs2402) : Prop := LinearRecurrenceNatNs8 v ∧ ∀ a ∈ k, ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε
def IsLinearRecurrenceEqZeroPred2 {p : ℕ} (v : ArtinGaloisNs2550 p) (e : ℕ) (τ : LinearRecurrenceNs94) : Prop := 0 < e ∧ ∀ a, IsAlgebraic ℚ a → v.ν a ≤ 1 → v.ν (τ a - a ^ p ^ e) < 1
def CoreArithmeticNs816 {n : ℕ} (M : ℕ) (α β : CoreArithmeticNs1920 n ℚ) : Prop := ∃ (d : ℕ) (A : CoreArithmeticNs1920 n ℤ), d.Coprime M ∧ (d : ℚ) • (α - β) = (M : ℚ) • matrixMatrixDef_106 A
abbrev IsMvpolyPolyCoeffNeZeroPred {n : ℕ} (δ : CoreArithmeticNs1920 n ℚ) : Set ℂ := (minpoly ℚ δ).rootSet ℂ
def IsLinearRecurrenceNeZeroPred2 (R : Set ℂ) (P : ℚ[X]) : Prop := ∀ a ∈ R, aeval a P ≠ 0 ∧ ∀ b ∈ R, a * b ∈ R → aeval (a * b) P = aeval a P * aeval b P

def IsLinearRecurrenceExistsPred54 : Prop := ∀ (k E : CoreArithmeticNs2402) (τ : LinearRecurrenceNs94) (r : ℕ), FiniteDimensional ℚ E → k ≤ E → ConvexMeasureConeNs2 k τ → 0 < r →
  ∃ (p : ℕ) (v : ArtinGaloisNs2550 p), ¬ p ∣ r ∧ One v k ∧ ∀ a ∈ E, v.σ a = τ a
def IsLinearRecurrenceEqPred4 : Prop := E.PolynomialRingsMapsNs → ArtinGaloisNs1064.IsValIffPred16 → IsLinearRecurrenceExistsPred54
def IsMatrixLinearEqZeroPred14 : Prop := ∀ (f : ℚ[X]) (F : ℂ → ℂ), (∀ σ : LinearRecurrenceNs94, ∀ a ∈ f.rootSet ℂ, σ (F a) = F (σ a)) →
  ∃ P : ℚ[X], ∀ a ∈ f.rootSet ℂ, aeval a P = F a
def IsArtinGaloisExistsPred578 : Prop := ∀ (K : CoreArithmeticNs2402) [FiniteDimensional ℚ K] (θ : K) (m : ℕ), IsIntegral ℤ θ → 0 < m →
  (∀ q, q.Prime → q ≤ Module.finrank ℚ K → q ∣ m) → ∃ (a : K) (t : ℕ), IsIntegral ℤ ((a - θ) / m) ∧ 0 < t ∧
    ∏ φ : K →ₐ[ℚ] ℂ, φ a = t ∧ ∀ q, q.Prime → q ∣ t → ¬ q ∣ m → ∃ w : ArtinGaloisNs2550 q, One w K ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1
def IsCoprimeSumProdExistsPred : Prop := ∀ (k E : CoreArithmeticNs2402) (p e m : ℕ) (v : ArtinGaloisNs2550 p) (τ : LinearRecurrenceNs94), FiniteDimensional ℚ E → k ≤ E → ConvexMeasureConeNs2 k τ → IsLinearRecurrenceEqZeroPred2 v e τ →
  0 < m → m.Coprime p → ∃ (K : CoreArithmeticNs2402) (_ : FiniteDimensional ℚ K) (a : K) (s : Finset ℕ) (j i : ℕ → ℕ), k ≤ K ∧
    IsIntegral ℤ ((a - 1) / m) ∧ ∏ φ : K →ₐ[ℚ] ℂ, φ a = (p ^ e * ∏ q ∈ s, q ^ j q : ℕ) ∧ ConvexMeasureConeNs2 E (τ ^ (1 + ∑ q ∈ s, i q * j q)) ∧
    ∀ q ∈ s, ¬ q ∣ m * p ∧ ∃ w : ArtinGaloisNs2550 q, One w k ∧ (∀ b ∈ E, w.σ b = (τ ^ i q) b) ∧ ∀ φ ≠ K.val, w.ν (φ a) = 1
def IsLinearRecurrenceEqPred14 : Prop := IsArtinGaloisExistsPred578 → IsCoprimeSumProdExistsPred
def IsSeparableNormAbsExistsPred : Prop := ∀ (n N : ℕ) (δ₀ : CoreArithmeticNs1920 n ℚ) (wt : ℂ → ℤ) (k : CoreArithmeticNs2402) (u : LinearRecurrenceNs94 → ℕ → CoreArithmeticNs1920 n ℤ), 0 < N → (minpoly ℚ δ₀).Separable →
  FiniteDimensional ℚ k → (∀ b ∈ IsMvpolyPolyCoeffNeZeroPred δ₀, b ∈ k ∧ ‖b‖ = 1 ∧ |wt b| ≤ 1 ∧ wt b⁻¹ = -wt b) →
  (∀ M, 0 < M → (∀ σ σ', ConvexMeasureConeNs2 k σ → ConvexMeasureConeNs2 k σ' → MatrixLinearNs774 M (u (σ * σ') M) (u σ M * u σ' M)) ∧
    (∀ σ M', ConvexMeasureConeNs2 k σ → M' ∣ M → MatrixLinearNs774 M' (u σ M') (u σ M)) ∧ ∃ E : CoreArithmeticNs2402, FiniteDimensional ℚ E ∧ ∀ σ, ConvexMeasureConeNs2 E σ → MatrixLinearNs774 M (u σ M) 1) →
  (∀ q (w : ArtinGaloisNs2550 q), ¬ q ∣ N → One w k → ∃ P : ℚ[X], (∀ b ∈ IsMvpolyPolyCoeffNeZeroPred δ₀, ‖aeval b P‖ = 1 ∧ w.ν (aeval b P) = w.ν q ^ wt b) ∧
    ∀ M, 0 < M → M.Coprime q → Eqv q M (aeval δ₀ P) (matrixMatrixDef_106 (u w.σ M))) →
  ∀ p e (v : ArtinGaloisNs2550 p) τ, ConvexMeasureConeNs2 k τ → IsLinearRecurrenceEqZeroPred2 v e τ → ∃ P : ℚ[X], (∀ b ∈ IsMvpolyPolyCoeffNeZeroPred δ₀, ‖aeval b P‖ = 1 ∧ IsIntegral ℤ (p ^ e * aeval b P)) ∧
    ∀ M, 0 < M → M.Coprime p → Eqv p M (aeval δ₀ P) (matrixMatrixDef_106 (u τ M))
def IsLinearRecurrenceEqPred20 : Prop := IsMatrixLinearEqZeroPred14 → IsCoprimeSumProdExistsPred → IsSeparableNormAbsExistsPred
def IsPolynomialRingsExistsPred296 : Prop := ∀ (L : CoreArithmeticNs2402) (a : ℂ) (e : ℕ), Complex.I ∈ L → a ∈ L → FiniteDimensional ℚ L → 0 < e →
  (∀ σ, ConvexMeasureConeNs2 L σ → ∃ b, b ^ e = a ∧ σ b = b) → ∃ b ∈ L, b ^ e = a
def IsDetPrimeSeparableExistsPred2 : Prop := ∀ n, ∃ c, 0 < c ∧ ∀ (δ : CoreArithmeticNs1920 n ℚ) (e N : ℕ), 0 < e → 0 < N → (minpoly ℚ δ).Separable → δ.det ≠ 0 →
  (∀ (l : ℕ) [Fact l.Prime], ¬ l ∣ N → ∃ g : CoreArithmeticNs1920 n ℚ_[l], g ^ e = δ.map Rat.cast) → ∃ P : ℚ[X], aeval δ P ^ e = δ ^ c ∧ IsLinearRecurrenceNeZeroPred2 (IsMvpolyPolyCoeffNeZeroPred δ) P
def IsLinearRecurrenceEqPred6 : Prop := IsLinearRecurrenceExistsPred54 → IsMatrixLinearEqZeroPred14 → IsPolynomialRingsExistsPred296 → IsDetPrimeSeparableExistsPred2
def IsMatrixLinearExistsPred116 : Prop := ∀ (n r : ℕ) [Fact r.Prime], ∃ c, 0 < c ∧ ∀ (ζ : CoreArithmeticNs1920 n ℚ_[r]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1
def IsPrimeExistsPred128 : Prop := ∀ (k : CoreArithmeticNs2402) (c N : ℕ), FiniteDimensional ℚ k → 0 < c → 0 < N → ∃ c', 0 < c' ∧
  ∀ (l : ℕ) (G : Submonoid LinearRecurrenceNs94) (E : CoreArithmeticNs2402), l.Prime → FiniteDimensional ℚ E → (∀ σ, ConvexMeasureConeNs2 E σ → σ ∈ G) →
    (∀ ρ, ConvexMeasureConeNs2 k ρ → ∀ σ ∈ G, ρ * σ * ρ⁻¹ ∈ G) → (∀ p (v : ArtinGaloisNs2550 p), ¬ p ∣ N * l → One v k → v.σ ^ (c * val_iff_lem_160 c p) ∈ G) →
    ∀ σ, ConvexMeasureConeNs2 k σ → σ ^ c' ∈ G
def IsLinearRecurrenceEqPred218 : Prop := IsLinearRecurrenceExistsPred54 → IsPrimeExistsPred128
def IdealPrimeStruct2 : Prop := ∀ (n m : ℕ) (δ : CoreArithmeticNs1920 n ℚ) (F : Type) [Field F] [CharZero F] (Q : MvPolynomial (Fin n × Fin n) F), 0 < m →
  (minpoly ℚ δ).Separable → CoreArithmeticNs816 3 δ 1 → (∀ j, MvPolynomial.eval (fun i => ((δ ^ (m * j)) i.1 i.2 : F)) Q = 0) →
    ∀ j, MvPolynomial.eval (fun i => ((δ ^ j) i.1 i.2 : F)) Q = 0
def IsPrimeNatDegNormExistsPred : Prop := ∀ n c : ℕ, Set.Finite {R : Set (Fin n → ℤ) | ∃ (p : ℕ) (f : ℚ[X]) (a : Fin n → ℂ), p.Prime ∧ f.natDegree ≤ n ∧
  (∀ b ∈ f.rootSet ℂ, ‖b‖ = 1 ∧ IsIntegral ℤ (p ^ c * b)) ∧ (∀ i, a i ∈ f.rootSet ℂ) ∧ R = {m | IsOfFinOrder (∏ i, a i ^ m i)}}

end PureShimura.TensorLiouvilleNs180
