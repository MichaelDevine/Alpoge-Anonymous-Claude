import Proofs.CoreArithmetic.PolynomialRingsNs2312FinrankExistsPred32
import Proofs.AbelianHeights.PolynomialRingsNs2312AbelianHeightsLe
import Proofs.PolynomialRings.CArtinGaloisEq
set_option autoImplicit false

namespace PolynomialRingsNs2312.HeightGap
open MvPolynomial Module PolynomialRingsNs ArtinGaloisNs2890 ArtinGaloisNs2890.C
noncomputable section
variable {K : Type} [Field K] [NumberField K] {δ : ℕ}

structure MatrixLinearNs1942 (f : ArtinGaloisNs2890.PolynomialRingsNs582 K δ) (δ0 : 0 < δ) (D a : ℕ) (x : ArtinGaloisStruct14 K 2) : Type 1 where
  σ : Type
  [fin : Finite σ]
  C : σ → ArtinGaloisNs1088 (AlgClosureLoc6 K) 2
  IsCombinatoricsGraphLePred60 : σ → σ
  o : ∀ s, Over (IsPolynomialRingsExistsPred102 f δ0) (C s) (C (IsCombinatoricsGraphLePred60 s))
  convex_measure_exists_lem_240 : ∃ l, 0 < l ∧ l ≤ D ∧ ∀ s, IsCombinatoricsGraphLePred60^[l] s = s
  all : ∃ s₀, ∀ s, ∃ j ≤ D, IsCombinatoricsGraphLePred60^[j] s₀ = s
  le : ∀ s, (C s).e ≤ D
  polynomial_rings_prop_lem_664 : ∀ s, CoreArithmeticNs2824 (C s)
  co : ∀ s, ∃ O z, ConvexMeasureConeNs2 (C s) O ∧ MatrixLinearNs44 (C s) O z ∧ ∃ j ≤ a, O.CoreArithmeticNs2600 (C s).y (up (f.arithmeticAction^[j] x))
def IsAbsExistsPred366 : Prop := ∀ δ (δ0 : 0 < δ), ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ArtinGaloisNs2890.PolynomialRingsNs582 K δ) (D : ℕ) (x : ArtinGaloisStruct14 K 2),
  x ≠ 0 → ¬ f.CoreArithmeticNs228 x → ¬ GeneralPosition D {y | ∃ j ≤ c * D ^ c, y = f.arithmeticAction^[j] x} → Nonempty (MatrixLinearNs1942 f δ0 D (c * D ^ c) x)
def abs_sum_eq_lem_10 {σ : Type} (IsCombinatoricsGraphLePred60 : σ → σ) {e : σ → ℕ} (ψ : ∀ s, ArtinGaloisNs2890.ArtinGaloisNs82 K 1 (e s)) (z : σ × ArtinGaloisStruct14 K 1) : σ × ArtinGaloisStruct14 K 1 :=
  (IsCombinatoricsGraphLePred60 z.1, (ψ z.1).arithmeticAction z.2)
def IsAbsExistsPred162 {σ : Type} (T : σ × ArtinGaloisStruct14 K 1 → σ × ArtinGaloisStruct14 K 1) (δ : ℕ) (s : σ) (ε : ℝ) : Set (ArtinGaloisStruct14 K 1) :=
  {t | t ≠ 0 ∧ ∃ C : ℝ, ∀ n, ht (T^[n] (s, t)).2 ≤ ε * (δ : ℝ) ^ n + C}
def IsFinrankExistsPred180 : Prop := ∀ δ, 2 ≤ δ → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : Type) [Finite σ] (IsCombinatoricsGraphLePred60 : σ → σ) (e m : σ → ℕ)
  (ψ : ∀ s, ArtinGaloisNs2890.ArtinGaloisNs82 K 1 (e s)) (D : ℕ) (ε : ℝ), (∃ s₀, ∀ s, ∃ j ≤ D, IsCombinatoricsGraphLePred60^[j] s₀ = s) →
  (∀ s, 0 < m s ∧ m s ≤ D ∧ e s ≤ δ ^ 2 ∧ e s * m (IsCombinatoricsGraphLePred60 s) = δ * m s) →
  (∀ s, GeneralPosition (c * finrank ℚ K ^ c) (IsAbsExistsPred162 (abs_sum_eq_lem_10 IsCombinatoricsGraphLePred60 ψ) δ s ε)) → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * D)) * ε
def IsPolynomialRingsEqPred1602 : Prop := IsFinrankExistsPred24 → IsFinrankExistsPred180
def MvpolyPolyAnalyticStruct4 : Prop := ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ArtinGaloisNs2890.PolynomialRingsNs582 K δ) (D a : ℕ)
  (x : ArtinGaloisStruct14 K 2) (ε : ℝ) (Z : MatrixLinearNs1942 f δ0 D a x), ¬ f.CoreArithmeticNs228 x → x ∈ MatrixLinearNs812 f.artinGaloisDef_16 ε → (∀ s, ¬ IsSqrtPrimeLePred (Z.C s)) →
    1 ≤ (δ : ℝ) ^ (a + c * (finrank ℚ K * D) ^ c) * ε
def IsComplexAnalyticEqPred90 : Prop := IsFinrankExistsPred180 → MvpolyPolyAnalyticStruct4
def IsFinrankExistsPred98 : Prop := ∃ c : ℕ, ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ArtinGaloisNs2890.PolynomialRingsNs582 K δ) (P : ArtinGaloisNs1088 (AlgClosureLoc6 K) 2)
  (O : Place (AlgClosureLoc6 K) P.Φ) (z : P.Φ) (x : ArtinGaloisStruct14 K 2) (ε : ℝ), Over (IsPolynomialRingsExistsPred102 f δ0) P P → CoreArithmeticNs2824 P → IsSqrtPrimeLePred P → ConvexMeasureConeNs2 P O → MatrixLinearNs44 P O z →
    O.CoreArithmeticNs2600 P.y (up x) → ¬ f.CoreArithmeticNs228 x → x ∈ MatrixLinearNs812 f.artinGaloisDef_16 ε → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * P.e) ^ c) * ε
def MatrixLinearNs796 : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : ArtinGaloisNs1088 (AlgClosureLoc6 K) 2) (O : Place (AlgClosureLoc6 K) P.Φ) (z : P.Φ), MatrixLinearNs2330 O z →
  O.nat_deg_exists_lem z = -2 → ∃ (T : Set (Place (AlgClosureLoc6 K) P.Φ)) (C : ℝ), T.Finite ∧ ∀ v ∉ T, ∀ (p : ArtinGaloisStruct14 K 2) (c : K), v.CoreArithmeticNs2600 P.y (up p) →
    Val P z v c → ht (![c, 1] : ArtinGaloisStruct14 K 1) ≤ (2 * P.e + 4) * ht p + C
def PolynomialRingsStruct318 : Prop := ∀ (K : Type) [Field K] [NumberField K] (p q r : K), ∃ C : ℝ, ∀ a b c : K, a ^ 3 + p * a ^ 2 + q * a + r ≠ 0 →
  (c - a) ^ 2 * (b - a) ^ 2 - 2 * (c - a) * (2 * (a ^ 3 + p * a ^ 2 + q * a + r) + (3 * a ^ 2 + 2 * p * a + q) * (b - a)) +
    (3 * a ^ 2 + 2 * p * a + q) ^ 2 - 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (b + p + 2 * a) = 0 →
  ht (![c, 1] : ArtinGaloisStruct14 K 1) ≤ 40 * (ht (![a, 1] : ArtinGaloisStruct14 K 1) + ht (![b, 1] : ArtinGaloisStruct14 K 1)) + C
def IsPolynomialRingsEqPred630 : Prop := IsMatrixLinearEqPred862 → MatrixLinearNs796 → PolynomialRingsStruct318 → IsFinrankExistsPred98
def IsPolynomialRingsEqPred270 : Prop := IsMatrixLinearEqPred862 → IsAbsExistsPred366 → MvpolyPolyAnalyticStruct4 → IsFinrankExistsPred98 → IsFinrankExistsPred32

end
end PolynomialRingsNs2312.HeightGap
