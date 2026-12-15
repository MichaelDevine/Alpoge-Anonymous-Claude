import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearProducts

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676
open Matrix Complex
open W hiding IsPolynomialRingsEqPred1054 ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open CoreArithmeticNs3740 hiding IsCoprimeMemPred4 IsMeasurableAbsEqZeroPred IsMatrixLinearExistsPred560 IsLinIndepExistsPred22 IsMatrixLinearEqPred862 IsMatrixLinearExistsPred36
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14)

section
variable {D : PolynomialRingsNs280} {m : ℕ} (ρ : Fin D.n → CoreArithmeticNs1920 m ℚ) (ψ a : CoreArithmeticNs1920 m ℚ) (z : CoreArithmeticNs1920 m ℝ)
def combinatoricsGraphDef_26 (x : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs1920 m ℝ := ∑ k, x k • artin_galois_iff_lem_86 (ρ k)
def Lift (h : CoreArithmeticNs1920 D.n ℝ) (A : CoreArithmeticNs1920 m ℝ) : Prop := Aᵀ * artin_galois_iff_lem_86 ψ * A = artin_galois_iff_lem_86 ψ ∧ A * artin_galois_iff_lem_86 a = artin_galois_iff_lem_86 a * A ∧ ∀ x, A * combinatoricsGraphDef_26 ρ x = combinatoricsGraphDef_26 ρ (h *ᵥ x) * A
structure CoreArithmeticNs3162 (y : IsPolynomialRingsEqPred490 D.n ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (e : Fin 2 → CoreArithmeticNs1920 m ℚ) (X : ℕ) (q : ℚ) : Prop where
  cut : IsPolynomialRingsNeZeroPred D ∧ y ∈ D.X ∧ |(matrix_linear_mem_lem_2370 D.L ℤ).det| ≤ X ∧ ∀ i, coreArithmeticDef_224 (t i) y = y
  pair : Pair D m ρ ψ a z t e ∧ a ≠ 0 ∧ MatrixLinearProductsNs ρ ψ z y
  convex_measure_eq_lem_564 : ∀ c : CoreArithmeticNs1920 m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}
  cen : ∀ i (c : CoreArithmeticNs1920 m ℚ), c * a = a * c → (∀ x, t i *ᵥ x = x → c * ∑ k, x k • ρ k = (∑ k, x k • ρ k) * c) → c * e i = e i * c
  den : (∀ k, IsMatrixMatrixExistsPred24 X (ρ k)) ∧ IsMatrixMatrixExistsPred24 X ψ ∧ IsMatrixMatrixExistsPred24 X ψ⁻¹ ∧ IsMatrixMatrixExistsPred24 1 a ∧ -(a * a).trace ≤ X ∧ ∀ i, IsMatrixMatrixExistsPred24 X (t i) ∧ IsMatrixMatrixExistsPred24 X (e i)
  mvpoly_poly_tot_deg_le_lem_20 : 0 < q ∧ (∀ i, ∀ v ∈ D.pp y, coreArithmeticDef_224 (t i) v = v → (combinatoricsGraphDef_26 ρ v ^ 2 * artin_galois_iff_lem_86 (e i)).trace = q * euclid_norm_eq_lem_8 D y v) ∧
    ∀ v, |(combinatoricsGraphDef_26 ρ v ^ 2).trace| ≤ X * euclid_norm_eq_lem_8 D y v
def PolynomialRingsNs1332 {D₀ : PolynomialRingsNs280} {m₀ : ℕ} (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ρ₀ : Fin D₀.n → CoreArithmeticNs1920 m₀ ℚ) (h_eq_hyp_6376 a₀ : CoreArithmeticNs1920 m₀ ℚ) (z₀ : CoreArithmeticNs1920 m₀ ℝ)
    (e₀ : Fin 2 → CoreArithmeticNs1920 m₀ ℚ) (e : Fin 2 → CoreArithmeticNs1920 m ℚ) (X : ℕ) : Prop := ∃ (κ : Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀)) →ₐ[ℚ] CoreArithmeticNs1920 m ℚ),
  (∀ b, κ b * a = a * κ b ∧ (IsMatrixMatrixExistsPred24 1 b.1 → IsMatrixMatrixExistsPred24 X (κ b)) ∧ (∀ k, b.1 = ρ₀ k → κ b = ∑ i, ι i k • ρ i) ∧ (∀ i, b.1 = e₀ i → κ b = e i) ∧
    (∀ b', b.1ᵀ * h_eq_hyp_6376 = h_eq_hyp_6376 * b'.1 → (κ b)ᵀ * ψ = ψ * κ b') ∧ (b.1 = a₀ → κ b ∈ Algebra.adjoin ℚ {a} ∧
      ∀ P : Polynomial ℝ, z₀ = Polynomial.aeval (artin_galois_iff_lem_86 a₀) P → z = Polynomial.aeval (artin_galois_iff_lem_86 (κ b)) P)) ∧ m * D₀.n = m₀ * D.n
def SchemesCurvesNs116 (h : CoreArithmeticNs1920 D.n ℝ) (e e' : CoreArithmeticNs1920 m ℚ) : Prop := ∃ A, Lift ρ ψ a h A ∧ artin_galois_iff_lem_86 e' * A = A * artin_galois_iff_lem_86 e
def matrixDef_326 (y : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs1920 m ℝ := (2 : ℝ) • combinatoricsGraphDef_26 ρ y + z
def IsMatrixExistsPred34 {k : ℕ} (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : CoreArithmeticNs1920 m ℚ) (d : ℕ) : Prop := ∀ (N : ℕ) (g : CoreArithmeticNs1920 m ℤ), 0 < N → 3 ∣ N →
  MatrixLinearNs774 (d * N) g 1 → (PolynomialRingsNs1684.matrixMatrixDef_106 g)ᵀ * ψ * PolynomialRingsNs1684.matrixMatrixDef_106 g = ψ → PolynomialRingsNs1684.matrixMatrixDef_106 g * (1 - e) = 1 - e →
  (∀ c, polynomial_rings_eq_of_matrix_lem_166 c ∈ ConvexMeasureCellNs6 ρ a φ → e * c * e * PolynomialRingsNs1684.matrixMatrixDef_106 g = PolynomialRingsNs1684.matrixMatrixDef_106 g * (e * c * e)) → ∃ (G : CoreArithmeticNs1920 m ℤ) (γ : matrixLinearDef_768 D.n), MatrixLinearNs774 N G 1 ∧ MatrixLinearNs774 N γ.1 1 ∧
    Lift ρ ψ a (artin_galois_iff_lem_86 (matrixMatrixDef_106 γ)) (artin_galois_iff_lem_86 (PolynomialRingsNs1684.matrixMatrixDef_106 G)) ∧ PolynomialRingsNs1684.matrixMatrixDef_106 G * e = PolynomialRingsNs1684.matrixMatrixDef_106 g * e ∧ (∀ c ∈ ConvexMeasureCellNs6 ρ a φ, c * polynomial_rings_eq_of_matrix_lem_166 (PolynomialRingsNs1684.matrixMatrixDef_106 G) = polynomial_rings_eq_of_matrix_lem_166 (PolynomialRingsNs1684.matrixMatrixDef_106 G) * c) ∧
      ∃ γ', matrixMatrixDef_106 γ * φ = φ * γ'
end
def IsArtinGaloisLePred52 (P : ℕ → ∀ (D : PolynomialRingsNs280) {m : ℕ}, (Fin D.n → CoreArithmeticNs1920 m ℚ) → CoreArithmeticNs1920 m ℚ → CoreArithmeticNs1920 m ℚ → CoreArithmeticNs1920 m ℝ → IsPolynomialRingsEqPred490 D.n ℝ → (Fin 2 → CoreArithmeticNs1920 D.n ℚ) →
    (Fin 2 → CoreArithmeticNs1920 m ℚ) → ℕ → ℚ → Prop) : Prop := ∀ n m, ∃ c : ℕ, ∀ (D : PolynomialRingsNs280) ρ ψ a z y t e X q, D.n ≤ n →
  CoreArithmeticNs3162 (m := m) ρ ψ a z y t e X q → P c D ρ ψ a z y t e X q

def IsMatrixExistsPred128 : Prop := ∀ D₀ m₀ ρ₀ h_eq_hyp_6376 a₀ z₀ y₀ t₀ e₀, ArtinGaloisNs2300 (D := D₀) (m := m₀) ρ₀ h_eq_hyp_6376 a₀ y₀ z₀ t₀ e₀ → MatrixLinearProductsNs ρ₀ h_eq_hyp_6376 z₀ y₀ → ∀ n, ∃ (c : ℕ) (q : ℚ),
  ∀ D ι X t, IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι t₀ t → ∃ m ρ ψ a z e, CoreArithmeticNs3162 (m := m) ρ ψ a z (coreArithmeticDef_224 ι y₀) t e ((X + 2) ^ c) q ∧
    PolynomialRingsNs1332 ρ ψ a z ι ρ₀ h_eq_hyp_6376 a₀ z₀ e₀ e ((X + 2) ^ c)
def CoreArithmeticNs2176 : Prop := IsArtinGaloisLePred52 fun c D m ρ ψ a z _ t e X _ => (∀ h ∈ CoreArithmeticNs4008 D, ∃ A, Lift ρ ψ a h A) ∧ (∀ y ∈ D.X, MatrixLinearProductsNs ρ ψ z y) ∧
  (∀ B α i, MatrixLinearNs974 D B α → ∃ e', SchemesCurvesNs116 ρ ψ a (artin_galois_iff_lem_86 α) (e i) e' ∧ IsMatrixMatrixExistsPred24 ((X + B + 2) ^ c) e' ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3,
    matrixMatrixDef_106 γ * α * t i * α⁻¹ = α * t i * α⁻¹ * matrixMatrixDef_106 γ → SchemesCurvesNs116 ρ ψ a (artin_galois_iff_lem_86 (matrixMatrixDef_106 γ * α)) (e i) e') ∧
  ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ A : CoreArithmeticNs1920 m ℤ, A.det ≠ 0 ∧ (ψ⁻¹ * (PolynomialRingsNs1684.matrixMatrixDef_106 A)ᵀ * ψ * PolynomialRingsNs1684.matrixMatrixDef_106 A).trace ≤ (X + 2) ^ c ∧ PolynomialRingsNs1684.matrixMatrixDef_106 A * a = a * PolynomialRingsNs1684.matrixMatrixDef_106 A ∧
    ∀ x, artin_galois_iff_lem_86 (PolynomialRingsNs1684.matrixMatrixDef_106 A) * combinatoricsGraphDef_26 ρ x = combinatoricsGraphDef_26 ρ (arithmeticAction γ x) * artin_galois_iff_lem_86 (PolynomialRingsNs1684.matrixMatrixDef_106 A)
def IsMatrixLinearEqPred848 : Prop := IsPolynomialRingsIffPred → CoreArithmeticNs938 → IsConvexMeasureExistsPred44 → CardStruct10 → IsMatrixLinearExistsPred208 → IsCoprimeMemPred4 → CoreArithmeticNs2176
def IsMatrixLinearExistsPred8 : Prop := ∀ D₀ m₀ ρ₀ h_eq_hyp_6376 a₀ z₀ y₀ t₀ e₀, ArtinGaloisNs2300 (D := D₀) (m := m₀) ρ₀ h_eq_hyp_6376 a₀ y₀ z₀ t₀ e₀ → ∃ η > 0, ∀ D ι X t m ρ ψ a z e q,
  IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι t₀ t → CoreArithmeticNs3162 (m := m) ρ ψ a z (coreArithmeticDef_224 ι y₀) t e X q → PolynomialRingsNs1332 ρ ψ a z ι ρ₀ h_eq_hyp_6376 a₀ z₀ e₀ e X →
  ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, MatrixLinearNs974 D B (α i) ∧ l i * α i = α i * t i ∧ SchemesCurvesNs116 ρ ψ a (artin_galois_iff_lem_86 (α i)) (e i) (e' i)) →
    IsMatrixLinearExistsPred494 D (coreArithmeticDef_224 ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
def IsMatrixLinearEqPred1114 : Prop := IsPolynomialRingsIffPred → IsArtinGaloisExistsPred328 → CoreArithmeticNs2176 → IsMatrixLinearExistsPred8
def SchemesCurvesNs588 {m : ℕ} (a : CoreArithmeticNs1920 m ℚ) (u : Fin 2 → CoreArithmeticNs1920 m ℝ) (j : CoreArithmeticNs1920 m ℝ) (e : Fin 2 → CoreArithmeticNs1920 m ℚ) : Prop :=
  (u 0 = u 1 ∧ ∀ b ∈ Algebra.adjoin ℚ {a}, (artin_galois_iff_lem_86 (b * (e 0 - e 1)) * j).trace = 0) ∨ (e 1 * e 0).rank < (e 0).rank ∧
    ∀ i v, artin_galois_iff_lem_86 (e i) *ᵥ v = v → artin_galois_iff_lem_86 (e (i + 1)) *ᵥ v = 0 → j *ᵥ v = u (i + 1) *ᵥ v
def IsPolynomialRingsIffPred30 : Prop := IsArtinGaloisLePred52 fun _ D m ρ ψ a z y t e _ _ => (∀ v ∈ D.pp y, (∀ i, coreArithmeticDef_224 (t i) v = -v) → v = 0) → ∃ u : Fin 2 → CoreArithmeticNs1920 m ℝ,
  (∀ i, u i ∈ Algebra.adjoin ℝ {artin_galois_iff_lem_86 a} ∧ u i ^ 2 = -1) ∧ ∀ (h : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, h i ∈ CoreArithmeticNs4008 D ∧ h i *ᵥ y = x ∧
    SchemesCurvesNs116 ρ ψ a (h i) (e i) (e' i)) → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree → SchemesCurvesNs588 a u (matrixDef_326 ρ z x) e'
def IsMatrixLinearEqPred1852 : Prop := IsPolynomialRingsIffPred → CoreArithmeticNs2176 → IsPolynomialRingsIffPred30
def IsArtinGaloisEqPred1722 : Prop := ∀ m, ∃ c : ℕ, ∀ (ψ a : CoreArithmeticNs1920 m ℚ) (X : ℕ) (u : Fin 2 → CoreArithmeticNs1920 m ℝ), ψᵀ = -ψ → ψ.det ≠ 0 → aᵀ * ψ + ψ * a = 0 →
  Irreducible (minpoly ℚ a) → IsMatrixMatrixExistsPred24 X ψ → IsMatrixMatrixExistsPred24 X ψ⁻¹ → IsMatrixMatrixExistsPred24 1 a → -(a * a).trace ≤ X →
  (∀ i, u i ∈ Algebra.adjoin ℝ {artin_galois_iff_lem_86 a} ∧ u i ^ 2 = -1) → (∃ Q : CoreArithmeticNs1920 m ℝ, Q.PosDef ∧ (artin_galois_iff_lem_86 a)ᵀ * Q = -(Q * artin_galois_iff_lem_86 a)) →
  ∃ g ≤ m, ∃ (τ : Fin 2 → ArtinGaloisNs1088 g) (Z : Fin 2 → Set (AbelianHeightsNs14 g ℤ)), (∀ i, τ i ∈ MatrixLinearNs2372.absDef_314 g ∧
    MatrixLinearNs2372.artinGaloisDef_132 (τ i) ∈ Submodule.span ℝ (MatrixLinearNs2372.matrixMatrixDef_80 '' Z i) ∧ ∀ A ∈ Z i, matrixDef_582 A ≤ (X + 2) ^ c ∧ MatrixLinearNs2372.PolynomialRingsNs660 A ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
    ∀ (Q j : CoreArithmeticNs1920 m ℝ) (e : Fin 2 → CoreArithmeticNs1920 m ℚ) (B : ℕ), Q.PosDef → j * artin_galois_iff_lem_86 a = artin_galois_iff_lem_86 a * j → jᵀ * artin_galois_iff_lem_86 ψ + artin_galois_iff_lem_86 ψ * j = 0 →
      (∀ i, e i * e i = e i ∧ (e i)ᵀ * ψ = ψ * e i ∧ a * e i = e i * a ∧ IsMatrixMatrixExistsPred24 B (e i) ∧ j * artin_galois_iff_lem_86 (e i) = artin_galois_iff_lem_86 (e i) * j ∧
        j ^ 2 * artin_galois_iff_lem_86 (e i) = -artin_galois_iff_lem_86 (e i) ∧ Q * artin_galois_iff_lem_86 (e i) = artin_galois_iff_lem_86 ψ * j * artin_galois_iff_lem_86 (e i)) → (e 0).rank = (e 1).rank →
      (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree → SchemesCurvesNs588 a u j e →
      ∃ φ φ' : Matrix (Fin m ⊕ MatrixLinearNs2372.artinGaloisDef_1040 g) (Fin m ⊕ MatrixLinearNs2372.artinGaloisDef_1040 g) ℚ, AbelianHeightsNs490 ((X + B + 2) ^ c) φ ∧ φ' * φ = fromBlocks (e 0) 0 0 1 ∧
        φ = fromBlocks (e 1) 0 0 1 * φ * fromBlocks (e 0) 0 0 1 ∧ φ.map Rat.cast * fromBlocks j 0 0 (MatrixLinearNs2372.artinGaloisDef_132 (τ 0)) =
          fromBlocks j 0 0 (MatrixLinearNs2372.artinGaloisDef_132 (τ 1)) * φ.map Rat.cast ∧ ((fromBlocks ψ 0 0 (-J (Fin g) ℚ))⁻¹ * φᵀ *
            fromBlocks ψ 0 0 (-J (Fin g) ℚ) * φ).trace ≤ (X + B + 2) ^ c
def IsMatrixExistsPred210 : Prop := ∀ D₀ m₀ ρ₀ h_eq_hyp_6376 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁, ArtinGaloisNs2300 (D := D₀) (m := m₀) ρ₀ h_eq_hyp_6376 a₀ y₀ z₀ t₀ e₀ →
  MatrixStruct80 D₀ (t₀ i) H₀ φ₀ c₀ → CutOutInWeight H₀ y' s₀ → MatrixStruct80 H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ ConvexMeasureCellNs6 ρ₀ a₀ φ₀, b * polynomial_rings_eq_of_matrix_lem_166 e₁ = polynomial_rings_eq_of_matrix_lem_166 e₁ * b) →
  CoreArithmeticNs466 ρ₀ h_eq_hyp_6376 a₀ (coreArithmeticDef_224 φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∀ n, ∃ c : ℕ, ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l' H' φ' z', D.n ≤ n →
    IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι t₀ t → CoreArithmeticNs3162 (m := m) ρ ψ a z (coreArithmeticDef_224 ι y₀) t e X q → PolynomialRingsNs1332 ρ ψ a z ι ρ₀ h_eq_hyp_6376 a₀ z₀ e₀ e X → MatrixLinearNs974 D X α →
    l * α = α * t i → SchemesCurvesNs116 ρ ψ a (artin_galois_iff_lem_86 α) (e i) e' → MatrixStruct80 D l H φ (coreArithmeticDef_224 (α * ι) c₀) → IsMatrixMatrixExistsPred24 1 φ → φ * ι' = α * ι * φ₀ → IsMatrixPrimeNormExistsPred4 H₀ H ι' X X →
    WittSubspaceNs304 H ι' s₀ s → SchemesCurvesNs922 H X (s j) l' → MatrixStruct80 H l' H' φ' z' → ∃ e'' d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ IsMatrixMatrixExistsPred24 d e'' ∧ e'' * e' = e'' ∧
      e'' * e'' = e'' ∧ e''ᵀ * ψ = ψ * e'' ∧ polynomial_rings_eq_of_matrix_lem_166 e'' ∈ ConvexMeasureCellNs6 ρ a (φ * φ') ∧ (∀ x, matrix_linear_eq_lem_5424 ρ (polynomial_rings_eq_of_matrix_lem_166 (φ * φ') *ᵥ x) * polynomial_rings_eq_of_matrix_lem_166 e'' = 0 → x = 0) ∧
      IsMatrixExistsPred34 ρ ψ a (φ * φ') e'' d ∧ ∀ x ∈ SchemesCurvesNs450 H (artin_galois_iff_lem_86 l'), ∀ b ∈ ConvexMeasureCellNs6 ρ a (φ * φ'), polynomial_rings_eq_of_matrix_lem_166 e'' * b * polynomial_rings_eq_of_matrix_lem_166 e'' * matrix_linear_eq_lem_5424 ρ (mvpoly_poly_eq_lem_10 (coreArithmeticDef_224 φ x + coreArithmeticDef_224 (α * ι) c₀)) =
        matrix_linear_eq_lem_5424 ρ (mvpoly_poly_eq_lem_10 (coreArithmeticDef_224 φ x + coreArithmeticDef_224 (α * ι) c₀)) * (polynomial_rings_eq_of_matrix_lem_166 e'' * b * polynomial_rings_eq_of_matrix_lem_166 e'')
def IsMatrixLinearEqPred1570 : Prop := CardStruct10 → IsSubmoduleExistsPred28 → CoreArithmeticNs2176 → IsMatrixExistsPred210
def IsMatrixLinearEqPred1474 : Prop := IsPolynomialRingsIffPred → CoreArithmeticNs938 → IsConvexMeasureExistsPred44 → CardStruct10 → IsMatrixLinearExistsPred208 → IsCoprimeMemPred4 → IsMvpolyPolyAbsExistsPred12 → MatrixStruct18 → IsMatrixExistsPred128 → CoreArithmeticNs2176 → IsMatrixLinearExistsPred8 → IsPolynomialRingsIffPred30 → IsArtinGaloisEqPred1722 → IsMatrixLinearExistsPred356 → IsMatrixExistsPred210 → IsMatrixLinearExistsPred402

end PureShimura.MatrixLinearNs1676
