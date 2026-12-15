import Proofs.ArtinGalois.CoreArithmeticNs2522AbsStruct18
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGalois112

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix SchemesCurvesGaloisNs4 NumberField IntermediateField

def IsPrimeNormExistsPred2 (δ u : AlgebraicNumbers) (v : Set AlgebraicNumbers) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p),
  ‖ι δ‖ = 1 → ∃ z ∈ v, z ≠ 0 ∧ ‖ι u‖ ≤ ‖ι z‖

def IsPrimeNormEqPred (K : AlgClosureLoc10) (δ z : AlgebraicNumbers) : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) (γ : CoreArithmeticNs92 K),
  ‖ι δ‖ = 1 → IsNormAbsPrimeLePred ι 1 γ.1 → γ.1 z = z

structure ArtinGaloisNs2698.AbsStruct18 {g k m : ℕ} (c : ArtinGaloisNs2698 g k m) (K : AlgClosureLoc10) (δ : AlgebraicNumbers) : Prop where
  core_arithmetic_eq_of_log_prime_lem : ∀ a b : MatrixLinearNs1568 (Fin g) 8, IsPrimeNormExistsPred2 δ (c.matrixMatrixDef_44 a) (c.matrixMatrixDef_44 '' {b' | ∃ t, PolynomialRingsNs1402.up b' = PolynomialRingsNs1402.up b + 2 • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t, PolynomialRingsNs1402.up l = (4 * artinGaloisDef_112 g k) • (PolynomialRingsNs1402.up a + k • t) →
    ∀ i j, IsPrimeNormEqPred K δ (c.value i l / c.value j l)

def IsComputableExistsPred82 : Prop := ∀ [Primcodable AlgebraicNumbers], IsComputableEqPred28 →
  ∃ R : ((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ → List ArtinGaloisStruct642, Computable R ∧ ∀ α δ n g H,
    (∀ x ∈ R (((α, δ), n), g, H), ∃ k m, ∃ c : ArtinGaloisNs2698 g k m, c.CoreArithmeticModelNs ℚ⟮α⟯ n ∧ c.AbsStruct18 ℚ⟮α⟯ δ ∧
      ∀ A : SchemesCurvesNs602 ℚ⟮α⟯, c.ArtinGaloisNs138 A → CoreArithmeticNs3336 x A) ∧
    ∀ k m (c : ArtinGaloisNs2698 g k m), c.CoreArithmeticModelNs ℚ⟮α⟯ n → c.AbsStruct18 ℚ⟮α⟯ δ → c.ConvexMeasurePermNs H →
      ∃ x ∈ R (((α, δ), n), g, H), ∀ A : SchemesCurvesNs602 ℚ⟮α⟯, c.ArtinGaloisNs138 A → CoreArithmeticNs3336 x A

end CoreArithmeticNs2522
