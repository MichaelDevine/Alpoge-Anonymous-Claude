import Proofs.CoreArithmetic.LevelSevenArtinGaloisNs758
import Proofs.CoreArithmetic.ArtinGaloisNs304ConvexMeasureNs1206

noncomputable section
namespace Arithmetic2.LevelSeven
open Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304

section
variable {F : Type} [Field F] (t : F) (A B C : F → F)
def CoreArithmeticNs2976 (w : Valuation F Γ) : Prop := ∀ g, w (A g ^ 2) ≤ w g ∧ w (t * B g ^ 2) ≤ w g ∧ w (C g) ≤ w g
def lift (δ : F → F) (g : F) : F := A g ^ 2 * t * B g ^ 2 +
  ((δ g - 2 * A g * δ (A g) - 2 * t * B g * δ (B g) - B g ^ 2 * δ t) / 2 - C g - δ (C g)) ^ 2
end

def PolynomialRingsNs1300 : Prop := Over fun p _ F _ _ D => p = 2 → ∀ z c η Φ (H : CoreArithmeticNs228 D z c), ArtinGaloisNs90 z c η Φ → H.MatrixLinearNs364 η →
  MatrixLinearNs1334 z c η → ∀ a, ArtinGaloisNs846 c a ∨ a = 0 → ∃ A B C : F → F,
    (∀ g, g = A g ^ 2 + (z - algebraMap _ F a) * B g ^ 2 + 2 * C g) ∧
    (∀ ρ, ConvexMeasureNs1540 c a ρ → CoreArithmeticNs2976 (z - algebraMap _ F a) A B C (H.v a ρ)) ∧
    (ArtinGaloisNs846 c a → CoreArithmeticNs2976 (z - algebraMap _ F a) A B C (H.u a)) ∧
    ∀ b g, ArtinGaloisNs846 c b → H.u b g ≤ 1 → H.u b (A g) ≤ 1 ∧ H.u b (B g) ≤ 1 ∧ H.u b (C g) ≤ 1
def ConvexMeasureNs22 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (w : Valuation F Γ) (δ : F → F) (t : F) (A B C : F → F), w 2 < 1 → ConvexMeasureNs14 2 w δ → Odd (IsPolynomialRingsIffPred48 (w t)) →
  (∀ g, g = A g ^ 2 + t * B g ^ 2 + 2 * C g) → CoreArithmeticNs2976 t A B C w → CombinatoricsGraphStruct30 w δ (lift t A B C δ)
def IsCoreArithmeticEqPred1786 : Prop := Over fun p _ _ _ _ D => p = 2 → ∀ l (A : MatrixLinearNs52 l D), A.ConvexMeasureNs1206 → IsDerivNormExistsPred D → IsCoreArithmeticEqPred1530 D

def IsCoreArithmeticEqPred756 : Prop := IsCoreArithmeticEqPred2424 → PolynomialRingsNs1300 → ConvexMeasureNs22 → IsCoreArithmeticEqPred1786
def IsCoreArithmeticEqPred74 : Prop := IsPrimeNormExistsPred4 → ArtinGaloisNs80 → IsArtinGaloisNePred4 → IsNormExistsPred92 → IsNormExistsPred86 → IsCoreArithmeticEqPred1786 → IsCoreArithmeticEqPred2006

end Arithmetic2.LevelSeven
