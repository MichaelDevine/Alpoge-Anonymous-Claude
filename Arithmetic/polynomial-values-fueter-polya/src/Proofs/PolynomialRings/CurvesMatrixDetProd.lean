module
public import Proofs.ArtinGalois.CurvesSchemesCurvesNs258

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128

def IsMatrixDetProdMemPred : Prop := ∀ (k L F M : Type) [Field k] [Field L] [Algebra k L] [Field F] [Fintype M]
  [DecidableEq M] (D : M → Derivation k L L) (Ξ : M → Finset L) (z : CoreArithmeticNs62 L F) (a : M → L), CoreArithmeticNs3920 D Ξ →
  (∀ i, a i ∈ Ξ i) → (∀ i, a i ∈ z.A ∧ (a i)⁻¹ ∈ z.A ∧ ∀ s, D s (a i) ∈ z.A) →
    (Matrix.of fun s i => z.val (D s (a i)) / z.val (a i)).det = ∏ i, z.val (D i (a i) / a i)

def IsPolynomialRingsExistsPred252 : Prop := ∀ (k F L Z M ν : Type) [Field k] [Field F] [NumberField F] [Field L] [Algebra k L]
  [Fintype M] [DecidableEq M] [Fintype ν] [DecidableEq ν] (D : M → Derivation k L L) (z : CoreArithmeticNs62 L F)
  (𝒰 : Finset L) (co : L → ν) (S : Finset L) (Ξ : M → Finset L) (c : Z → F) (p : M ⊕ ν → F)
  (v : M → M ⊕ ν → F) (E : ℝ),
  (∀ u ∈ 𝒰, u ∈ z.A ∧ u⁻¹ ∈ z.A ∧ z.val u ≠ 0 ∧ p (.inr (co u)) = z.val u ∧
    ∀ s, D s u ∈ z.A ∧ v s (.inr (co u)) = z.val (D s u)) →
  (∀ b ∈ S, z.val b ≠ 0 ∧ ∃ j, c j = z.val b) → CoreArithmeticNs3920 D Ξ → (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ D i u ∈ 𝒰) →
    IsPrimeSpectrumPropPred6 c p v E → ConvexMeasurePermNs D z S Ξ (E / finrank ℚ F)

def IsPolynomialRingsEqPred1454 : Prop := IsMatrixDetProdMemPred → IsPolynomialRingsExistsPred252

def MvpolyPolySumStruct10 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (g : ℕ) (a : MvPolynomial σ ℤ)
  (x : σ → F), Bounded2 g a → ht (MvPolynomial.aeval x a) ≤ g * (1 + ∑ s, ht (x s))

def CardStruct138 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P₀ : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ) (H : ℝ) (A M φ : Type) [Fintype A] [Fintype M]
  [Fintype φ] [DecidableEq A] [DecidableEq M] (P : MatrixLinearDefsNs2 D (A ⊕ M)) (q : A → points_2 F K) (Φ : φ → K)
  (𝒰 : Finset P.L) (S : Finset F), IsModel P₀ t y → D t = 1 → DegreeLe P₀ g → height_2 P₀ ≤ H →
  Fintype.card M + Fintype.card φ + 𝒰.card + S.card ≤ g → (∀ f, CoreArithmeticNs42 F t y g H (Φ f)) →
  (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize g (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) u) → (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ H) →
    ∃ (Z ν : Type) (_ : Fintype Z) (_ : Fintype ν) (_ : DecidableEq ν) (ρ : ν → MvPolynomial (Z ⊕ M ⊕ ν) ℤ)
      (c : Z → F) (co : P.L → ν) (𝒲 : Finset (MvPolynomial (M × φ) F)) (B : Set (points_2 F K)),
      Fintype.card (Z ⊕ M ⊕ ν) ≤ G g ∧ (∀ i, Bounded2 (G g) (ρ i)) ∧ (∀ b ∈ S, ∃ j, c j = b) ∧
      ∑ j, ht (c j) ≤ G g * (1 + H) ∧ 𝒲.card ≤ G g ∧
      (∀ h ∈ 𝒲, h.totalDegree ≤ G g ∧ MvPolynomial.aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) h ≠ 0) ∧
      B.encard ≤ G g ∧ (∀ O, O ∉ B → t ∈ O.1 ∧ y ∈ O.1 ∧ (∀ f, Φ f ∈ O.1) ∧ ∀ f ∈ O.1, D f ∈ O.1) ∧
      ∀ (x : M → points_2 F K) (z : CoreArithmeticNs62 P.L F), (∀ i, x i ∉ B) → ArtinGaloisStruct94 P z (Sum.elim q x) →
        (∀ h ∈ 𝒲, MvPolynomial.eval (fun p : M × φ => value_2 (x p.1) (Φ p.2)) h ≠ 0) →
        (∀ u ∈ 𝒰, u ∈ z.A ∧ z.val u ≠ 0) ∧ ∃ (p : M ⊕ ν → F) (v : M → M ⊕ ν → F), IsMatrixLinearEqZeroPred40 ρ c p v ∧
          (∀ i, p (.inl i) = value_2 (x i) t) ∧
          (∀ u ∈ 𝒰, p (.inr (co u)) = z.val u ∧ ∀ s, v s (.inr (co u)) = z.val (P.pd (.inr s) u)) ∧
          ∑ l, ht (p l) ≤ G g * (1 + H + ∑ i, (ht (value_2 (x i) t) + ht (value_2 (x i) y)))

def MvpolyPolyCardStruct28 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P₀ : F[X][X]) (t y : K) (D : Derivation F K K) (g N : ℕ) (H : ℝ) (A M φ : Type) [Fintype A] [Fintype M]
  [Fintype φ] [DecidableEq A] [DecidableEq M] (P : MatrixLinearDefsNs2 D (A ⊕ M)) (Φ : φ → K)
  (𝒲 : Finset (MvPolynomial (M × φ) F)) (R : MvPolynomial M F) (T : Set (points_2 F K)), IsModel P₀ t y →
  DegreeLe P₀ g → Fintype.card M + Fintype.card φ + 𝒲.card ≤ g → (∀ f, CoreArithmeticNs42 F t y g H (Φ f)) →
  (∀ O ∈ T, t ∈ O.1 ∧ ∀ f, Φ f ∈ O.1) →
  (∀ h ∈ 𝒲, h.totalDegree ≤ g ∧ MvPolynomial.aeval (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) h ≠ 0) →
  R ≠ 0 → R.totalDegree ≤ N → G (g + N) < T.encard →
    ∃ x : M → points_2 F K, (∀ i, x i ∈ T) ∧
      (∀ h ∈ 𝒲, MvPolynomial.eval (fun p : M × φ => value_2 (x p.1) (Φ p.2)) h ≠ 0) ∧
      MvPolynomial.eval (fun i => value_2 (x i) t) R ≠ 0

def IsPolynomialRingsEqPred1144 : Prop := SchemesCurvesNs258 → IsPolynomialRingsLePred138 → CombinatoricsGraphNs518 → MvpolyPolySumStruct10 →
  ∀ G, CoreArithmeticNs3170 G → IsConvexMeasureExistsPred98 G → CardStruct138 G^[40]

def IsPolynomialRingsEqPred1418 : Prop := SchemesCurvesNs258 → IsPolynomialRingsLePred138 → ∀ G, CoreArithmeticNs3170 G → IsConvexMeasureExistsPred98 G → MvpolyPolyCardStruct28 G^[40]

def IsPolynomialRingsEqPred1336 : Prop := IsPolynomialRingsLePred138 → IsMatrixDetProdMemPred → IsPolynomialRingsEqPred1454 → MvpolyPolySumStruct10 → IsPolynomialRingsEqPred1144 →
  IsPolynomialRingsEqPred1418 → IsArtinGaloisEqPred1484

end Corollaries.Curves
