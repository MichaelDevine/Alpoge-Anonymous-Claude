import Proofs.ArtinGalois.CoreArithmeticNs2522PrimeNormExists
import Proofs.ArtinGalois.CoreArithmeticNs2522FinrankExistsPred182
import Proofs.PolynomialRings.PolynomialRingsNs410PolynomialRingsStruct384

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix SchemesCurvesGaloisNs4 NumberField IntermediateField

def CoreArithmeticModelNs4 {p g : ℕ} [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) (y : MatrixLinearNs1568 (Fin g) 9 → AlgebraicNumbers) : Prop :=
  ∀ a b : MatrixLinearNs1568 (Fin g) 9, ∃ b' t, PolynomialRingsNs1402.up b' = PolynomialRingsNs1402.up b + 3 • t ∧ y b' ≠ 0 ∧ ‖ι (y a)‖ ≤ ‖ι (y b')‖

def CoreArithmeticNs118 {p g : ℕ} [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) (θ : PolynomialRingsNs410.PolynomialRingsStruct384 (Fin g) → AlgebraicNumbers) (a₀ : PolynomialRingsNs410.PolynomialRingsStruct384 (Fin g)) : Prop :=
  θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧ ∃ b, 3 • b ∈ PolynomialRingsNs410.MatrixLinearNs2444 (Fin g) ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖

def IsArtinGaloisExistsPred398 {K : AlgClosureLoc10} (A : SchemesCurvesNs602 K) : Prop := ∀ e g (F : SchemesCurvesNs684 A e g), ∃ k, ∃ X : CombinatoricsGraphNs30 g k _ _, F.AbelianHeightsNs8 X

structure ArtinGaloisNs2698.AbsStruct46 {g k m : ℕ} (c : ArtinGaloisNs2698 g k m) (K : AlgClosureLoc10) (δ : AlgebraicNumbers) : Prop where
  core_arithmetic_eq_of_log_prime_lem : ∀ l, PolynomialRingsNs1402.up l = 0 → ∀ a b : MatrixLinearNs1568 (Fin g) (16 * k), (∃ t, PolynomialRingsNs1402.up a = (16 * k / 9) • t) →
    (∃ t, PolynomialRingsNs1402.up b = (16 * k / 9) • t) →
      IsPrimeNormExistsPred2 δ (c.table l a) (c.table l '' {b' | ∃ t, PolynomialRingsNs1402.up b' = PolynomialRingsNs1402.up b + (16 * k / 3) • t})
  fixed : ∀ l, ∀ a ∈ c.classes, ∀ t, PolynomialRingsNs1402.up l = (16 * artinGaloisDef_112 g k / 3) • (PolynomialRingsNs1402.up a + k • t) →
    ∀ i j, IsPrimeNormEqPred K δ (c.value i l / c.value j l)

def IsDiscrFinrankComputableExistsPred2 (β : ℕ → ℕ) : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (K : AlgClosureLoc10) [NumberField K] n (A : SchemesCurvesNs602 K),
  2 ≤ n → Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → IsArtinGaloisLePred30 (β n) n A →
    ∃ k m, ∃ c : ArtinGaloisNs2698 (dim A) k m, 9 ∣ k ∧ c.CoreArithmeticModelNs K n ∧ c.ConvexMeasurePermNs (H n) ∧ c.ArtinGaloisNs138 A

def IsComputableExistsPred62 : Prop := ∀ [Primcodable AlgebraicNumbers], IsComputableEqPred28 →
  ∃ R : ((AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ × ℕ → List ArtinGaloisStruct642, Computable R ∧ ∀ α δ n g H,
    (∀ x ∈ R (((α, δ), n), g, H), ∃ k m, ∃ c : ArtinGaloisNs2698 g k m, 9 ∣ k ∧ c.CoreArithmeticModelNs ℚ⟮α⟯ n ∧ c.AbsStruct18 ℚ⟮α⟯ (2 * δ) ∧
      c.AbsStruct46 ℚ⟮α⟯ (3 * δ) ∧ ∀ A : SchemesCurvesNs602 ℚ⟮α⟯, c.ArtinGaloisNs138 A → CoreArithmeticNs3336 x A) ∧
    ∀ k m (c : ArtinGaloisNs2698 g k m), 9 ∣ k → c.CoreArithmeticModelNs ℚ⟮α⟯ n → c.AbsStruct18 ℚ⟮α⟯ (2 * δ) → c.AbsStruct46 ℚ⟮α⟯ (3 * δ) →
      c.ConvexMeasurePermNs H → ∃ x ∈ R (((α, δ), n), g, H), ∀ A : SchemesCurvesNs602 ℚ⟮α⟯, c.ArtinGaloisNs138 A → CoreArithmeticNs3336 x A

end CoreArithmeticNs2522
