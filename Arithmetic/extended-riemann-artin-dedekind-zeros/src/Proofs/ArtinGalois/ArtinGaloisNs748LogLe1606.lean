module

public import Proofs.ArtinGalois.ArtinGaloisNs748CoreArithmeticEq
public import Proofs.ArtinGalois.ConvexMeasureIncNsLogLe656

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_le_lem_1606 : ∃ C : ℝ, 0 < C ∧ ∀ (h : ConvexMeasureReductionNs L) (artinGaloisDef_1328 : ℝ) (m0 : ℕ), CoreArithmeticNs134 h artinGaloisDef_1328 m0 →
    ∀ (p : CoreArithmeticNs226 L) (s : MatrixLinearStateNs h p) (x : h.W.M.F) (R B : ℝ), h.IsRat x R B → 1 ≤ R →
      norm_integral_eq_of_measurable_lem (absDef_564 x) * (1 + h.galoisLogCardDef p * s.mvpolyPolySuppDef) ≤ 1 →
        h.galoisLogCardDef p * (h.norm_iff_lem p).b ((injDef_80 h.toExt).φ x) s.IsConvexMeasureExistsPred2 ≤
          B + 1 + C * artinGaloisDef_1328 * R * Real.log (2 * R * (1 + h.galoisLogCardDef p * s.mvpolyPolySuppDef)) ^ 2 := by
  classical
  obtain ⟨C, hC, hF⟩ := ArtinDedekindLSeries.ConvexMeasureIncNs.matrix_linear_mem_lem (L := L)
  refine ⟨C, hC, fun h artinGaloisDef_1328 m0 hL p s x R B hx hR polynomial_rings_eq_of_mvpoly_poly_lem_560 => ?_⟩
  let e : ∀ q : CoreArithmeticNs226 L, MatrixLinearStateNs h q := fun q => ⟨[], by simp, by simp, by simp⟩
  let S : ∀ q : CoreArithmeticNs226 L, ConvexMeasureIncNs h (injDef_80 h.toExt) q := Function.update (fun q => (e q).prodDef_4) p s.prodDef_4
  have hSp : S p = s.prodDef_4 := by simp [S]
  have h_step_hyp_7972 : matrixLinearDef_20 S {p} = h.galoisLogCardDef p * s.mvpolyPolySuppDef := by
    simp [matrixLinearDef_20, hSp, MatrixLinearStateNs.artin_galois_eq_lem_1914]
  have hHs : CoreArithmeticNs1650 S {p} x = h.height_2 x - h.galoisLogCardDef p * s.IsTensorLiouvilleLtPred x := by
    simp only [CoreArithmeticNs1650, Finset.sum_singleton, hSp]
    rfl
  have hoff : s.IsTensorLiouvilleLtPred x = (h.norm_iff_lem p).b ((injDef_80 h.toExt).φ x) s.IsConvexMeasureExistsPred2 := by
    have hc : x.matrix_linear_eq_lem_3254 = x := by
      unfold FilteredRingGrading.matrix_linear_eq_lem_3254
      rw [hx.mean, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798]
    simp only [MatrixLinearStateNs.IsTensorLiouvilleLtPred, hc]
  obtain ⟨h1, -⟩ := hF h artinGaloisDef_1328 m0 hL (injDef_80 h.toExt) S {p} x R B hx hR (by rwa [h_step_hyp_7972])
  rw [hHs, h_step_hyp_7972] at h1
  have hB := hx.ht
  rw [← hoff]
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs748
