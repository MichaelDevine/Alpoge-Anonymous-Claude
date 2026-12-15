module
public import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisLe
public import Proofs.ArtinGalois.MatrixLinearNs2048InjMatrix10
public import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2576ConvexMeasureIff
public import Proofs.ArtinGalois.ArtinGaloisNs2576SumLe546
public import Proofs.ArtinGalois.FieldLatticeMatrixLinearNe

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field CoreArithmeticNs3666
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem log_sum_le_lem_70 (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.ArtinGaloisNs1830 k), E.H ≤ H → E.MatrixLinearNs2764 (0, 1) →
    ∀ z : Fin k → h.W.M.F, (∀ v, h.ConvexMeasureReductionNs2 (z v)) → (∀ v, ∃ R : ℕ, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) R) → ∀ b : ℕ, 1 ≤ b →
      matrixDef_2 h E (artinGaloisDef_522 h z b) b - C * b * ∑ v, ∑ a ∈ Finset.Ioc b (2 * b),
          (ConvexMeasureNs826.matrixLinearDef_900 ((z v).step (a : ℝ)) + 1 - ConvexMeasureNs826.matrixLinearDef_900 ((z v).step (1 - (a : ℝ)))) - C * b * Real.log (4 * b) ≤
        matrixDef_2 h E (artinGaloisDef_522 h z (2 * b)) (2 * b) := by
  obtain ⟨C, val_fld_5594, hC⟩ := log_le_lem_462 h k H
  refine ⟨2 * C, by positivity, ?_⟩
  intro E h_log_le_hyp_294 hoff z hf hint b hb
  have hfu : ∀ v, h.ConvexMeasureReductionNs2 (artinGaloisDef_522 h z b v) := fun v => ArtinGaloisNs2576.artin_galois_eq_lem_4788 h (z v) (hf v) _
  have hfz : ∀ v, h.ConvexMeasureReductionNs2 (artinGaloisDef_522 h z (2 * b) v) := fun v => ArtinGaloisNs2576.artin_galois_eq_lem_4788 h (z v) (hf v) _
  have hwu : h.W.ConvexMeasureNs104 (primeDef_2 h (artinGaloisDef_522 h z b) (2 * b)) :=
    ArtinGaloisLatticeNs2.artin_galois_prop_lem_552 h.toExt _ fun p => (hfu p.1).2 _
  have hwz : h.W.ConvexMeasureNs104 (primeDef_2 h (artinGaloisDef_522 h z (2 * b)) (2 * b)) :=
    ArtinGaloisLatticeNs2.artin_galois_prop_lem_552 h.toExt _ fun p => (hfz p.1).2 _
  have core_arithmetic_exists_lem_630 := hC E h_log_le_hyp_294 hoff (2 * b) (by omega) (artinGaloisDef_522 h z (2 * b)) (artinGaloisDef_522 h z b) hwz hwu
  have hrange := artin_galois_eq_lem_8708 h E hoff (artinGaloisDef_522 h z b) b
    (fun v => by obtain ⟨R, hR⟩ := hint v; exact ArtinGaloisNs2576.convex_measure_iff_lem_282 h (z v) hR b) hfu
  have hlen := ArtinGaloisNs2576.sum_le_lem_546 h z b
  rw [hrange] at core_arithmetic_exists_lem_630
  push_cast at core_arithmetic_exists_lem_630
  have diff_on_diff_exists_lem_8 : Real.log (2 * (2 * (b : ℝ))) = Real.log (4 * b) := by ring_nf
  rw [diff_on_diff_exists_lem_8] at core_arithmetic_exists_lem_630
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ b := by positivity
  have hm := mul_le_mul_of_nonneg_left hlen (by positivity : (0 : ℝ) ≤ C * (2 * b))
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048
