import Proofs.WittSubspace.LevelSevenIrredNatDeg

namespace Arithmetic2.LevelSeven
open Arithmetic2.CoreArithmeticNs2070

def IsIdealSumIdealFrequentlyPred {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F)
    (u : Fin 4 → F) (k : Fin 4) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧ IsCombinatoricsGraphLtPred2 D w δ q (u ∘ σ) E ∧ nu_2 w (u ∘ σ) E = PolynomialRingsNs1248 D w δ u

def IsCombinatoricsGraphLtPred28 : Prop := Loc → Val fun D u w δ q => w (u 0) < norm_le_lem w u → w (u 1) < norm_le_lem w u → IsIdealSumIdealFrequentlyPred D w δ q u 0 →
  (pp D w u 0 1 * pp D w u 1 3) ^ 7 = PolynomialRingsNs1248 D w δ u
def IsCombinatoricsGraphLtPred30 : Prop := Loc → Val fun D u w δ q => polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u → w (u 0) = norm_le_lem w u → IsIdealSumIdealFrequentlyPred D w δ q u 0 →
  IsIdealSumIdealFrequentlyPred D w δ q u 1
def IsCombinatoricsGraphLtPred32 : Prop := Loc → Val fun D u w δ q => ¬ IsCombinatoricsGraphExistsPred20 D w u → IsIdealSumIdealFrequentlyPred D w δ q u 0 → IsIdealSumIdealFrequentlyPred D w δ q u 1 →
  ¬ IsIdealSumIdealFrequentlyPred D w δ q u 2 → ¬ IsIdealSumIdealFrequentlyPred D w δ q u 3 → w (u 0) = norm_le_lem w u ∧ w (u 1) = norm_le_lem w u ∧
    (w (u 2) = norm_le_lem w u → w (u 3) = norm_le_lem w u → w (artinGaloisDef_26 D (u 0 / u 1)) < w (artinGaloisDef_26 D (u 0 / u 3)))
def IsCombinatoricsGraphLtPred4 : Prop := ConvexMeasureNs1758 fun D u => ∀ w, polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u → w (u 0 + u 1) < norm_le_lem w u ∧
  ((∀ i, w (u i) = norm_le_lem w u) → w (artinGaloisDef_26 D (u 0 / u 1)) < w (artinGaloisDef_26 D (u 0 / u 3)))
def IsCombinatoricsGraphEqPred : Prop := IsCombinatoricsGraphLtPred28 → IsCombinatoricsGraphLtPred30 → IsCombinatoricsGraphLtPred32 → IsCombinatoricsGraphLtPred4 → IsWittSubspaceEqPred342

end Arithmetic2.LevelSeven
