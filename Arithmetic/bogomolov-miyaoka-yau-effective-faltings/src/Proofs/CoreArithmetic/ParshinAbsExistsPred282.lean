import Proofs.ArtinGalois.ParshinBundleArtinGaloisNs206
import Proofs.MatrixLinear.MatrixLinearNs1334CoreArithmeticNs226

noncomputable section

namespace Arithmetic2.Parshin

open Module CoreArithmeticNs3662
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (X : Frame Ω F) (b : Valuation Ω ℝ≥0)

section

variable {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) (P : Finset S.CoreArithmeticNs3758)

def IsAbsExistsPred282 : Set F := {η | η ∈ X.R 2 0 ∧ IsAbsExistsPred188 X 2 b η ≤ 1 ∧ ∀ β ∈ P, ∃ a ∈ M.CoreArithmeticNs16 β, ∃ a' ∈ M.CoreArithmeticNs16 β,
  η * M.gen X β ^ 2 = M.par β * a + M.par (S.matrix_linear_eq_lem_3368 β) * a'}

structure CoreArithmeticStruct400 : Prop where
  model : IsModel X b M
  sub : P ⊆ S.convexMeasureDef_14
  gen : ∀ β : S.CoreArithmeticNs3758, ∃ s ∈ X.R 3 0, IsAbsExistsPred188 X 3 b s ≤ 1 ∧ β.2.val (M.red β.1 (s * M.gen X β ^ 3)) ≠ 0
  free : ∀ β ∈ P, ∃ η ∈ X.R 2 0, IsAbsExistsPred188 X 2 b η ≤ 1 ∧
    ∀ β' ∈ P, β'.2.val (M.red β'.1 (η * M.gen X β' ^ 2)) = if β' = β then 1 else 0

end

variable (L) in
def ConvexMeasureNs1734 {r : ℕ} (ξ : Fin r → F →ₗ[Ω] Ω) (y : ℝ) : Prop := ∀ ε > 0, ∃ (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S) (P : Finset S.CoreArithmeticNs3758),
  CoreArithmeticStruct400 X b M P ∧ (2 * genus Ω F - 2) * drop (expDef_2 b (IsAbsExistsPred282 X b M P))
    (expDef_2 b (IsAbsExistsPred282 X b M P) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) + 3 * ∑ β ∈ P, M.mvpolyPolySuppDef β ≤ y + ε

def PolynomialRingsNs368 : Prop := IsMatrixLinearPropPred70 fun L Ω F _ _ _ _ _ _ t C => ∀ (r : ℕ) (ξ : Fin r → F →ₗ[Ω] Ω) (d : Derivation ℤ Ω Ω)
  (a : Derivation ℤ F F), d t = 1 → (∀ c, d (algebraMap L Ω c) = 0) → ConvexMeasureNs256 d a →
  (∀ η ∈ C.X.R 2 0, (∀ i, ξ i η = 0) → sumDef_80 C.X a η = 0) →
    ∀ φ : ArtinGaloisDefsNs6 L t → ℝ, ConvexMeasureNs18 φ → (∀ b, ConvexMeasureNs1734 L C.X b.1 ξ (φ b)) → C.matrixLinearDef_800 ≤ integrable_integral_eq_of_tendsto_lem φ

end Arithmetic2.Parshin
