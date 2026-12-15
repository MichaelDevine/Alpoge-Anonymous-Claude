import Proofs.CoreArithmetic.CoreArithmeticNs862SumStruct104

noncomputable section
namespace Arithmetic2.CoreArithmeticNs862
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven

def IsCoreArithmeticExistsPred218 : Prop := IsWittSubspacePropPred38 fun {_ _} _ _ _ {D} u {_} C => (∃ x, ¬ IsCombinatoricsGraphExistsPred20 D (C.S x).polynomial_rings_lt_lem_158 u) →
  (∀ x d m i, (C.S x).w d (u m) < norm_le_lem ((C.S x).w d) u → i ≠ m → (C.S x).w d (u i) = norm_le_lem ((C.S x).w d) u) ∧
  ∃ L, L ≠ 0 ∧ IsPolynomialRingsIffPred48 L = 0 ∧ ∀ x, (∀ i, (C.S x).polynomial_rings_lt_lem_158 (u i) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 u) →
    (∀ i j, i ≠ j → (C.S x).polynomial_rings_lt_lem_158 (artinGaloisDef_26 D (u i / u j)) = L) ∧ (C.S x).polynomial_rings_lt_lem_158 (artinGaloisDef_1432 D u) ≤ (C.S x).polynomial_rings_lt_lem_158 2 * L ∧
    ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
      (C.S x).polynomial_rings_lt_lem_158 (sum_eq_lem_32 D ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < L ^ 2
def IsCoreArithmeticExistsPred182 : Prop := ConvexMeasureNs1758 fun {K F} _ _ _ D u => MatrixLinearNs232 K F → IsWittSubspaceExistsPred316 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ k : K,
  ∃ T₀ : Set F, T₀.Finite ∧
  ∀ B T (C : CombinatoricsGraphNs340 D B T) L Θ, IsAbsProdExistsPred2 D u ⊆ B → (∀ δ q, wittSubspaceDef_4 D δ u ⊆ T δ q ∧ T₀ ⊆ T δ q) →
    (∀ x, IsCoreArithmeticNeZeroPred28 u (C.S x) L Θ ∧ IsFinrankEqPred22 u (C.S x) L Θ) →
    (∃ x d v, IsCoreArithmeticExistsPred140 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v ∧ v (u 0) < norm_le_lem v u ∧
      (v (u 2) = v (u 3) → v (artinGaloisDef_26 D (u 2 / u 3) - algebraMap K F k) < 1)) →
    (∀ x d v, IsCoreArithmeticExistsPred140 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v → ∀ i, nat_deg_exists_lem v u i = 0 ∨ nat_deg_exists_lem v u i = 8) ∨
      ∀ x, IsCoreArithmeticLePred266 u (C.S x) Θ ∧ ∀ d, (∃ e', C.Edge ⟨x, d⟩ e') ∨ IsCoreArithmeticLePred18 u (C.S x) Θ d
def IsCoreArithmeticEqPred280 : Prop := CoreArithmeticNs912 → IsMatrixLinearLePred32 → IsCoreArithmeticExistsPred218
def IsCoreArithmeticEqPred1930 : Prop := IsCoreArithmeticNeZeroPred38 → IsCoreArithmeticExistsPred182

end Arithmetic2.CoreArithmeticNs862
