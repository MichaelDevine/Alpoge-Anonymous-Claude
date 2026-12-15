module
public import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisLe
public import Proofs.ArtinGalois.FieldSumEq1818

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field CoreArithmeticNs3666
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem sum_eq_lem_1794 {k : ℕ} (z : Fin k → h.W.M.F) (hz : ∀ v, h.ConvexMeasureReductionNs2 (z v)) (R : ℕ) (hR : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) R) :
    h.sumDef_304 (primeDef_2 h z R) = -∑ v, h.height_2 (z v) := by
  have hw : ∀ p : Fin k × Fin (2 * R), h.W.ConvexMeasureNs104 ((z p.1).step ((R : ℝ) - ((p.2 : ℕ) : ℝ))) :=
    fun p => (hz p.1).2 _
  rw [primeDef_2, h.toExt.sum_eq_lem_1308 _ hw, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ArtinGaloisNs1896.sum_mem_lem_972 (hz v) (hR v), neg_neg]
  rw [Fin.sum_univ_eq_sum_range (fun i => h.sumDef_304 ((z v).step ((R : ℝ) - (i : ℝ)))) (2 * R)]
  symm
  refine Finset.sum_nbij' (fun j : ℤ => ((R : ℤ) - j).toNat) (fun i : ℕ => (R : ℤ) - i) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Ioc] at hj
    simp only [Finset.mem_range]
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Ioc]
    omega
  · intro j hj
    simp only [Finset.mem_Ioc] at hj
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    omega
  · intro j hj
    simp only [Finset.mem_Ioc] at hj
    have e : ((((R : ℤ) - j).toNat : ℕ) : ℝ) = (R : ℝ) - (j : ℝ) := by
      rw [show ((((R : ℤ) - j).toNat : ℕ) : ℝ) = ((((R : ℤ) - j).toNat : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    simp only [e, sub_sub_cancel]

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048
