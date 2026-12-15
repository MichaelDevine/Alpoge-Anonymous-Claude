import Proofs.SchemesCurves.AbelianVarietySchemesCurvesNs526
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisStruct642Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1526ExplicitConstantsFormPart2

open ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open Finset Matrix CoreArithmeticNs120

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ)

def coreArithmeticDef_52 (δ : Fin n → ℚ) (b k H : ℕ) : Part (Finset (ExplicitConstantsForm n)) :=
  (Nat.rfind fun B => Part.some (decide (IsCoreArithmeticExistsPred280 T H B fun _ => True))).map (absDef_402 T δ b k H)

def coreArithmeticDef_1482 (E : ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (ExplicitConstantsForm n)) :=
  let S := abelianHeightsDef_378 (b + n) (detSumDef_2 T δ b) E
  let k := (abelianHeightsDef_578 (b + n) S).factorial
  coreArithmeticDef_52 T δ b k (abelianHeightsDef_838 (b + n) (detSumDef_2 T δ b) S + 2 * artinGaloisDef_112 b k ^ 2)

def coreArithmeticDef_1296 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (δ : Fin n → ℚ) (b : ℕ) : Part (Finset (ExplicitConstantsForm n)) :=
  coreArithmeticDef_1482 T (artinGaloisDef_182 e C (b + n)) δ b

noncomputable def coreArithmeticDef_110 {K : schemesCurvesDef_174} (β : Module.Basis (Fin n) ℚ K) (v : Fin n → ℚ) : ArtinGaloisStruct462 :=
  (∑ i, v i • β i : K)

noncomputable def ExplicitConstantsForm.core_arithmetic_eq_lem_110 {K : schemesCurvesDef_174} (β : Module.Basis (Fin n) ℚ K) (x : ExplicitConstantsForm n) :
    ArtinGaloisStruct642 :=
  (x.1.map (coreArithmeticDef_110 β), x.2.map (·.map (Prod.map (coreArithmeticDef_110 β) id)))

end CoreArithmeticNs2522.CoreArithmeticNs1526
