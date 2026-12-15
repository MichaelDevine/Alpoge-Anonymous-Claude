module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLe52
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville
namespace ArtinGaloisNs1376
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem sum_mem_lem_1320 {k : ℕ} (E : h.ArtinGaloisNs1830 k) {Q : ℕ} (hQ : 1 ≤ Q)
    (hg : ∀ v, E.submoduleZmodDef_2 v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) :
    h.height_2 (E.convex_measure_eq_lem_120 ((Q : L), 1)) =
      ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), -h.sumDef_304 ((E.convex_measure_eq_lem_120 ((Q : L), 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j)) := by
  have hoff := ConvexMeasureNs2022.convex_measure_prop_lem_1668 h E hg hQ
  have hI : ConvexMeasureNs2026.ConvexMeasureNs836 (E.convex_measure_eq_lem_120 ((Q : L), 1)) E.PolynomialRingsNs1248 := by
    rw [← E.toData2.convex_measure_ne_zero_lem_170 hoff]
    exact E.toData2.convex_measure_eq_lem_882 hoff.1
  show -∫ a, h.sumDef_304 ((E.convex_measure_eq_lem_120 ((Q : L), 1)).step a) = _
  rw [hI.sum_integral_mem_lem_10 (fun S => h.sumDef_304 S) h.sum_eq_zero_lem_260 h.artin_galois_eq_zero_lem_414, Finset.sum_neg_distrib, neg_inj]
  refine Finset.sum_bij' (fun i _ => ((E.PolynomialRingsNs1248 : ℤ) - i).toNat) (fun j _ => (E.PolynomialRingsNs1248 : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have hz : ((((E.PolynomialRingsNs1248 : ℤ) - i).toNat : ℤ) : ℝ) = (((E.PolynomialRingsNs1248 : ℤ) - i : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    have h2 : (E.PolynomialRingsNs1248 : ℝ) - (((E.PolynomialRingsNs1248 : ℤ) - i).toNat : ℝ) = (i : ℝ) := by
      push_cast at hz
      linarith
    rw [h2]

end ArtinGaloisNs1376
end AnalyticZeroFree.Field
