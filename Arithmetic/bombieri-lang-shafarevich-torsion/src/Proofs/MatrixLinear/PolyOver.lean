import Proofs.MatrixLinear.PolyCoreArithmeticNs186
import Proofs.ArtinGalois.RelativeFormWittSubspaceNs884
set_option autoImplicit false

namespace CanonicalHeights.Poly
open Arithmetic2.AbelianHeights

def Over {K : Ground} [NumberField K] (A : AbelianVariety K) (H : ℝ) : Prop :=
  1 ≤ H ∧ ∀ ω : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim, ω.Regular2 → RelativeForm.WittSubspaceNs884 K A ω H

def OverGround : Prop := CoreArithmeticNs186 fun {_ _ A _} c B => A.dim ≠ 0 → (∀ P, CoreArithmeticNs18 {P} → Over A (B * c.abelianHeightsDef_12 P)) ∧
  (∀ t, CoreArithmeticNs18 {P | c.abelianHeightsDef_12 P ≤ t} → Over A (B * t)) ∧ ∀ (r : ℕ) (P : Fin r → WittSubspaceNs42 A), LinearIndependent ℤ P →
    CoreArithmeticNs18 (Set.range P) → Over A ((B * r) ^ r * c.matrixDef_8 P)

end CanonicalHeights.Poly
