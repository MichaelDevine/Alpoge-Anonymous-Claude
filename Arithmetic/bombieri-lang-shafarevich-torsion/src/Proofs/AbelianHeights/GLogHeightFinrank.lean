import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.CorePrimeSpectrumPrime
import Proofs.WittSubspace.GInfPlaceProd

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.G

open NumberField IsDedekindDomain

noncomputable section

def LogHeightFinrankStruct24 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    Height.logHeight₁ x = (Module.finrank ℚ F : ℝ) * affineHeight x

def AbelianHeightsStruct206 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [CharZero E] [CharZero F] (φ : E →+* F) (x : E),
    affineHeight (φ x) = affineHeight x

def LogHeightFinrankStruct18 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (ι : Type) [Fintype ι] (v : ι → E), v ≠ 0 →
    Height.logHeight (fun i => φ (v i)) / (Module.finrank ℚ F : ℝ) =
      Height.logHeight v / (Module.finrank ℚ E : ℝ)

theorem abelian_heights_eq_lem_2766 : LogHeightFinrankStruct24 := LogHeightFinrankStruct12

theorem abelian_heights_eq_lem_3204 : AbelianHeightsStruct206 := WittSubspaceStruct78

theorem abelian_heights_eq_lem_746 : LogHeightFinrankStruct18 := LogHeightFinrankStruct

def abelianHeightsDef_340 {F : Type} [Field F] (y : Fin 5 → F) : Fin 6 → F := ![1, y 0, y 1, y 2, y 3, y 4]

def LogHeightStruct6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F),
    Height.logHeight (Core.primeSpectrumDef_30 y q) ≤ Height.logHeight (abelianHeightsDef_340 y) + Height.logHeight (abelianHeightsDef_340 q)

def LogStruct4 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : F),
    affineHeight (1 - x) ≤ affineHeight x + Real.log 2 ∧ affineHeight x⁻¹ = affineHeight x

def PrimeSpectrumIdealNormIdealStruct2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)),
    (∀ x : F, Core.primeSpectrumPrimeSpectrumDef_4 w x = 1 ↔ w.valuation F x = 1) ∧
    (∀ x : F, Core.primeSpectrumPrimeSpectrumDef_4 w x ≤ 1 ↔ w.valuation F x ≤ 1) ∧
    (∀ x : F, Core.primeSpectrumPrimeSpectrumDef_4 w x < 1 → Core.primeSpectrumPrimeSpectrumDef_4 w x ≤ (Ideal.absNorm w.asIdeal : ℝ)⁻¹) ∧
    (∀ m : ℤ, Core.primeSpectrumPrimeSpectrumDef_4 w (m : F) ≤ 1 ∧ ((m : 𝓞 F) ∈ w.asIdeal ↔ Core.primeSpectrumPrimeSpectrumDef_4 w (m : F) < 1)) ∧
    (∀ p : ℕ, p.Prime → (p : 𝓞 F) ∈ w.asIdeal →
      (p : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) ∧ ∀ m : ℤ, ((m : 𝓞 F) ∈ w.asIdeal ↔ (p : ℤ) ∣ m)) ∧
    ∃ O : ValuationSubring F, ∀ x : F,
      (O.valuation x ≤ 1 ↔ Core.primeSpectrumPrimeSpectrumDef_4 w x ≤ 1) ∧ (O.valuation x = 1 ↔ Core.primeSpectrumPrimeSpectrumDef_4 w x = 1)

def PrimeSpectrumFinPlaceInjStruct : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ sum_le_lem_864 : HeightOneSpectrum (𝓞 F) → FinitePlace F, Function.Injective sum_le_lem_864 ∧
      ∀ (w : HeightOneSpectrum (𝓞 F)) (x : F), sum_le_lem_864 w x = Core.primeSpectrumPrimeSpectrumDef_4 w x

def ArtinGaloisNs170 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)), ∃ (polynomial_rings_lt_lem_158 : HeightOneSpectrum (𝓞 E)) (c : ℕ), 0 < c ∧
      ∀ x : E, Core.primeSpectrumPrimeSpectrumDef_4 w (φ x) = Core.primeSpectrumPrimeSpectrumDef_4 polynomial_rings_lt_lem_158 x ^ c

def AbelianHeightsNs526 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (v : HeightOneSpectrum (𝓞 E)), ∃ (w : HeightOneSpectrum (𝓞 F)) (c : ℕ), 0 < c ∧
      ∀ x : E, Core.primeSpectrumPrimeSpectrumDef_4 w (φ x) = Core.primeSpectrumPrimeSpectrumDef_4 v x ^ c

def PrimeSpectrumStruct36 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (v : HeightOneSpectrum (𝓞 E)) (w : HeightOneSpectrum (𝓞 F)) (c : ℕ), 0 < c →
    (∀ x : E, Core.primeSpectrumPrimeSpectrumDef_4 w (φ x) = Core.primeSpectrumPrimeSpectrumDef_4 v x ^ c) →
    ∃ (va : AddValuation E (WithTop ℤ)) (coreArithmeticDef_1110 : AddValuation F (WithTop ℤ)) (e : ℕ), 0 < e ∧
      (∀ x : E, coreArithmeticDef_1110 (φ x) = e • va x) ∧
      (∀ (x : E) (k : ℤ), va x = (k : WithTop ℤ) →
        Core.primeSpectrumPrimeSpectrumDef_4 v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k)) ∧
      (∀ (x : F) (k : ℤ), coreArithmeticDef_1110 x = (k : WithTop ℤ) →
        Core.primeSpectrumPrimeSpectrumDef_4 w x = (Ideal.absNorm w.asIdeal : ℝ) ^ (-k))

def PrimeSpectrumIdealNormIdealStruct10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), 0 < m →
    ∀ S : Finset (HeightOneSpectrum (𝓞 F)), (∀ w ∈ S, (m : 𝓞 F) ∈ w.asIdeal) →
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ) ≤ (Module.finrank ℚ F : ℝ) * Real.log m

def PrimeSpectrumIdealNormIdealStruct18 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : F), t ≠ 0 → t ≠ 1 →
    0 ≤ finrankLogDef_8 F t ∧ ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
      (∀ w, w ∈ S ↔ (w.valuation F t ≠ 1 ∨ w.valuation F (1 - t) ≠ 1)) ∧
      finrankLogDef_8 F t = (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal : ℝ)) / (Module.finrank ℚ F : ℝ)

def FinrankStruct92 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F) (t : E),
    t ≠ 0 → t ≠ 1 →
    (Module.finrank ℚ E : ℝ) * finrankLogDef_8 E t ≤ (Module.finrank ℚ F : ℝ) * finrankLogDef_8 F (φ t)

def PrimeSpectrumStruct26 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)) (polynomial_rings_lt_lem_158 : HeightOneSpectrum (𝓞 E)) (c : ℕ), 0 < c →
    (∀ x : E, Core.primeSpectrumPrimeSpectrumDef_4 w (φ x) = Core.primeSpectrumPrimeSpectrumDef_4 polynomial_rings_lt_lem_158 x ^ c) →
    ∀ (y q : Fin 5 → E) (T : ℕ), Core.WittSubspaceNs48 w (fun i => φ (y i)) (fun i => φ (q i)) T →
      Core.WittSubspaceNs48 polynomial_rings_lt_lem_158 y q T

def AbelianHeightsStruct142 : Prop :=
  ∀ (E F : Type) [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (y : Fin 5 → E) (M : ℕ),
    (CoreArithmeticNs3170 (fun i => φ (y i)) ↔ CoreArithmeticNs3170 y) ∧ (Core.MatrixLinearNs1300 (fun i => φ (y i)) M ↔ Core.MatrixLinearNs1300 y M)

def LinearRecurrenceNs82 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (t : F), t ≠ 0 → t ≠ 1 →
    affineHeight (256 * (t ^ 2 - t + 1) ^ 3 / (t ^ 2 * (t - 1) ^ 2)) ≤ 6 * affineHeight t + Real.log 6912

end

end AbelianHeightsNs446.G
