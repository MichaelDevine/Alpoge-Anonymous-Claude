module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Zmod96
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L}

open Classical in
def artinGaloisDef_996 (Ps : Finset (CoreArithmeticNs226 L)) (x : CoreArithmeticNs226 L → h.W.M.F) : h.ConvexMeasureNs where
  supp := Ps
  n := fun p => (h.norm_iff_lem p).nu_2 (if p ∈ Ps then x p else 0)
  convex_measure_eq_lem_7024 := fun p => ((h.norm_iff_lem p).abs_eq_zero_lem_218 _ 0).2.1

theorem artin_galois_mem_lem_232 (Ps : Finset (CoreArithmeticNs226 L)) (x : CoreArithmeticNs226 L → h.W.M.F) : (artinGaloisDef_996 Ps x).supp = Ps := rfl

theorem artin_galois_eq_lem_8168 {Ps : Finset (CoreArithmeticNs226 L)} (x : CoreArithmeticNs226 L → h.W.M.F) {p : CoreArithmeticNs226 L} (hp : p ∈ Ps) :
    (artinGaloisDef_996 Ps x).n p = (h.norm_iff_lem p).nu_2 (x p) := by
  simp [artinGaloisDef_996, hp]

theorem sum_le_lem_366 {Ps : Finset (CoreArithmeticNs226 L)} (x : CoreArithmeticNs226 L → h.W.M.F) (M : CoreArithmeticNs226 L → ℝ)
    (hM : ∀ p ∈ Ps, norm_integral_eq_of_measurable_lem (x p).matrix_linear_eq_lem_3254 ≤ M p) : h.logSumDef_12 (artinGaloisDef_996 Ps x) ≤ ∑ p ∈ Ps, h.galoisLogCardDef p * M p := by
  unfold ConvexMeasureReductionNs.logSumDef_12
  rw [artin_galois_mem_lem_232]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [artin_galois_eq_lem_8168 x hp, (h.norm_iff_lem p).abs_eq_zero_lem_38]
  refine mul_le_mul_of_nonneg_left (hM p hp) (div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _))
  exact_mod_cast (p.1.P).2.one_lt.le

end AnalyticZeroFree.Field.Quantitative
