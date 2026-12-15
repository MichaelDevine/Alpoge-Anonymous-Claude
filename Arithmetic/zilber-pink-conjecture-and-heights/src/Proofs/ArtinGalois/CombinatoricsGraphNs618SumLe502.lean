module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois416
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardLePart7
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumLe1250

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370
namespace ArtinGaloisNs2212
open ArtinGaloisNs1896
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

theorem sum_le_lem_502 (hk : 1 ≤ k) (E : h.ArtinGaloisNs1830 k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.ArtinGaloisStruct66 E s W) (n : ℤ) :
    ConvexMeasureNs826.matrixLinearDef_900 ((polyDef_126 E s n (2 * ∑ v, s v + 1)).convex_measure_eq_lem_4092
        (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ))) ≤
      ((3 * ∑ v, s v + 1 : ℕ) : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) := by
  have core_arithmetic_exists_lem_630 : ∀ p : (Σ v, Fin (s v)),
      (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) ≤ W (n - 3) := by
    intro p
    have h1 : (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ) ≤ (E.z p.1).step ((n : ℝ) * s p.1) := by
      refine (E.z p.1).anti ?_
      have hp : ((p.2 : ℕ) : ℝ) + 1 ≤ s p.1 := by exact_mod_cast p.2.isLt
      push_cast
      linarith
    exact h1.trans ((hW.ge p.1 n).trans (hW.anti (by omega)))
  rw [ConvexMeasureNs826.convex_measure_eq_lem_204, ConvexMeasureNs2026.sum_eq_lem_2432]
  have h1 := ArtinGaloisNs2204.sum_le_lem_1250 E hW hk n
  have h2 : ∑ p : (Σ v, Fin (s v)), ConvexMeasureNs826.matrixLinearDef_900 ((E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) ≤
      ∑ _p : (Σ v, Fin (s v)), ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) :=
    Finset.sum_le_sum fun p _ => ConvexMeasureNs826.core_arithmetic_le_lem_1328 (core_arithmetic_exists_lem_630 p)
  have h3 : ∑ _p : (Σ v, Fin (s v)), ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) = (∑ v, s v : ℕ) * ConvexMeasureNs826.matrixLinearDef_900 (W (n - 3)) := by
    simp [Finset.sum_const, Fintype.card_sigma]
  push_cast at h1 h2 h3 ⊢
  linarith

end ArtinGaloisNs2212
end AnalyticZeroFree.Field
