import Proofs.WittSubspace.PolynomialRingsNs1842ArtinGaloisNs20
import Proofs.CoreArithmetic.SharpFormCoreArithmetic1056
import Proofs.LinearRecurrence.PolynomialRingsNs10PolynomialRingsNs930

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement NumberField MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm Arithmetic2.PolynomialRingsNs264 Arithmetic2.DivisorialModels Real

def abelian_heights_le_lem_190 (a b : ℕ) : ℕ := (b + 2) ^ 2 ^ (10 ^ 5 * (a + 1))
def depth (g : ℕ) : ℕ := tower 2 (10 ^ 24 * (g + 2) ^ 2)
def polynomialRingsDef_732 (g : ℕ) : ℕ := size (depth g + sumDef_256 (g + 1) 2)
def count_2 (g : ℕ) : ℕ := 2 ^ (polynomialRingsDef_732 g + 1)
def polynomialRingsDef_502 (g : ℕ) : ℕ+ := IsLogPrimeEqPred 1 (size (count_2 g + sumDef_256 (count_2 g) 4))
def polynomialRingsDef_674 (g : ℕ) : ℕ := tower 3 (10 ^ 15 * (coreArithmeticDef_1056 (WittSubspaceNs66.coreArithmeticDef_1626 0)^[9] (g + 1) (polynomialRingsDef_732 g) + 1) ^ 5)

def IsPolynomialRingsEqPred1110 : Prop := PolynomialRingsNs10.CoreArithmeticNs1630 fun g => (g + 2) ^ 200
def IsPolynomialRingsLePred160 : Prop := ∀ (a : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K),
  IsTranscendenceBasis ℚ z → n ≤ a → IsMatrixDetSumNePred a (abelian_heights_le_lem_190 a) z
def IsPolynomialRingsLtPred100 : Prop := ∀ a i, 0 < i → ArtinGaloisNs2378 a (abelian_heights_le_lem_190 a)^[i]
def CoreArithmeticNs1228 : Prop := ∀ g, let G := (abelian_heights_le_lem_190 (g + 1))^[99 ^ 9 * (2 * (g + 1) + 1)]
  G^[(2 * G (G g) + 1) * G g] g ≤ size (depth g)
def ArtinGaloisNs306 : Prop := ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [CharZero F] (x : ι → K) (y : ι → F),
  gen x = ⊤ → Specialises x y → ∃ z : CoreArithmeticNs62 K F, (∀ b, x b ∈ z.A) ∧ z.val ∘ x = y ∧ MatrixLinearNs768.MatrixLinearNs82 z ∧
    Subfield.closure (z.A : Set K) = ⊤
def IsPolynomialRingsEqPred534 : Prop := ∀ e err, LogHeightDiscrFinrankStruct12 e err → IsAbsExistsPred316 (fun g => size (depth g)) polynomialRingsDef_502
  (fun g d => e (g + 1) (polynomialRingsDef_732 g) d + size (count_2 g + 1)) fun g => err (g + 1) (polynomialRingsDef_732 g)
def CoreArithmeticNs3956 : Prop := ∀ g d, let c := size (depth g) * (size (count_2 g + 1) + Nat.log 2 (polynomialRingsDef_502 g) + 3)
  c * polynomialRingsDef_674 g ≤ artinGaloisDef_874 g ∧ c * wittSubspaceDef_220 (g + 1 + d) (polynomialRingsDef_732 g) ≤ artinGaloisDef_874 (g + d) ∧
    4 * g + 2 ≤ size (depth g) ∧ artinGaloisDef_874 ((g + 2) ^ 2) ≤ artinGaloisDef_770 g

def IsPolynomialRingsEqPred632 : Prop := PolynomialRingsNs10.PolynomialRingsNs930 → PolynomialRingsNs10.IsMvpolyPolyExistsPred262 → PolynomialRingsNs10.MvpolyPolyMatrixStruct34 → PolynomialRingsNs10.LinearRecurrenceNs88 →
  PolynomialRingsNs10.PolynomialRingsNs1306 → IsPolynomialRingsEqPred1110
def PolynomialRingsNs578 : Prop := IsMatrixLinearLePred80 → IsPolynomialRingsLePred160
def IsPolynomialRingsEqPred1118 : Prop := WittSubspaceNs66.IsCoreArithmeticLePred296 → IsPolynomialRingsEqPred1110 → IsPolynomialRingsLePred160 → Lang.AbelianHeightsNs158 (WittSubspaceNs66.coreArithmeticDef_1626 0)^[9] →
  IsSumLePred28 (WittSubspaceNs66.coreArithmeticDef_1626 0)^[9] → IsPolynomialRingsLtPred100
def PolynomialRingsNs336 : Prop := WittSubspaceNs66.IsCoreArithmeticLePred296 → CoreArithmeticNs3956
def PolynomialRingsNs708 : Prop := MvpolyPolySumStruct8 → ArtinGaloisStruct590 → SharpForm.ValStruct60 → PolynomialRingsNs1842.NcardAbsStruct10 → ArtinGaloisNs306 →
  IsPolynomialRingsEqPred534
def CoreArithmeticNs350 : Prop := CoreArithmeticNs3956 →
  let e := fun g _ : ℕ => polynomialRingsDef_674 g + size (count_2 g + 1)
  let err := fun (g d : ℕ) (L : ℝ) => polynomialRingsDef_674 g * (d * (1 + log d) ^ polynomialRingsDef_674 g + L) + d
  ((WittSubspaceNs612 e fun g m d L => m * err g d L / d + (4 * g + 2) * log (polynomialRingsDef_502 g : ℕ) + 1) → IsCoreArithmeticExistsPred522) ∧
    ((IsWittSubspacePropPred18 (fun _ P m f => ∀ i, IsValExistsPred36 P m 0 (f i)) (fun g => size (depth g)) e
      fun g d L => size (depth g) * (err g d L / d + log (polynomialRingsDef_502 g : ℕ) + 1)) → IsArtinGaloisEqPred1860) ∧
    ((IsArtinGaloisEqPred1506 (fun g _ => artinGaloisDef_874 ((g + 2) ^ 2)) fun g d L => logDef_40 (artinGaloisDef_874 ((g + 2) ^ 2)) d L) →
      IsArtinGaloisEqPred1256)
def CoreArithmeticNs2750 : Prop := CoreArithmeticNs3956 →
  let e := fun g d : ℕ => wittSubspaceDef_220 (g + 1 + d) (polynomialRingsDef_732 g) + size (count_2 g + 1)
  let err := fun (g d : ℕ) (L : ℝ) => L + wittSubspaceDef_220 (g + 1 + d) (polynomialRingsDef_732 g)
  ((WittSubspaceNs612 e fun g m d L => m * err g d L / d + (4 * g + 2) * log (polynomialRingsDef_502 g : ℕ) + 1) → IsArtinGaloisEqPred1706) ∧
    ((IsWittSubspacePropPred18 (fun _ P m f => ∀ i, IsValExistsPred36 P m 0 (f i)) (fun g => size (depth g)) e
      fun g d L => size (depth g) * (err g d L / d + log (polynomialRingsDef_502 g : ℕ) + 1)) → IsArtinGaloisEqPred1298) ∧
    ((IsArtinGaloisEqPred1506 (fun g => wittSubspaceDef_390 artinGaloisDef_874 ((g + 2) ^ 2)) fun g d L =>
      artinGaloisDef_874 ((g + 2) ^ 2) * (L / d) + artinGaloisDef_874 ((g + 2) ^ 2 + d)) → IsArtinGaloisEqPred174)

end Arithmetic2.PolynomialRingsNs1842
