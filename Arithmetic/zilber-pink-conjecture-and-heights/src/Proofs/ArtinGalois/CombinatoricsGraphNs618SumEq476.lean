module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois416
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ValuesMatrixLinearIff

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370
namespace ArtinGaloisNs1896
namespace ArtinGaloisNs3116
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

theorem sum_eq_lem_476 (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.ArtinGaloisStruct66 E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_770 ((0 : L), (1 : L)) (e + ∑ v, s v)) (polyDef_126 E s (n + 1) (e + ∑ v, s v)) =
      CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_770 ((0 : L), (1 : L)) e) (polyDef_126 E s n e) := by
  have he0 : 0 < e := by omega
  have val_fld_4070 : 0 < e + ∑ v, s v := by omega
  have hc := ArtinGaloisNs2712.coeff_sum_ne_zero_lem E h₀ (s := s)
  apply le_antisymm
  · rw [← ArtinGaloisNs2712.sum_eq_lem_2504 E h₀ hW n he, CoreArithmeticNs170.Sub.matrix_eq_lem_46, CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro z hz
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678] at hz
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, core_arithmetic_eq_lem_24950, ArtinGaloisNs2712.sum_eq_lem_2382, map_add, map_sum]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
    · rw [ArtinGaloisNs2712.matrix_linear_eq_lem_2468 val_fld_4070, ArtinGaloisNs2712.coeff_eq_lem_1022 _ he0 val_fld_4070]
      refine CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨(ArtinGaloisNs2712.sumProdDef_20 E s).coeff 0 • (fun j => z (Sum.inl j)),
        Submodule.smul_mem _ _ hz.1, ?_⟩
      rw [map_smul, ArtinGaloisNs2712.matrix_linear_eq_lem_2468 he0]
      funext u
      simp
    · have hy := ArtinGaloisNs2712.artin_galois_mem_lem_898 E hW n p ((ConvexMeasureNs2026.matrix_linear_iff_lem_502 _ _).1 hz.2 p)
      have hm := Submodule.smul_mem _ ((AnalyticZeroFree.CoreArithmeticVecNs.mvpolyPolySuppDef_44 s e (ArtinGaloisNs2712.coreArithmeticDef_1212 E) p).coeff 0)
        (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (ArtinGaloisNs2712.matrix_linear_le_of_sum_lem_10 E h₀ hW n he) hy)
      rw [ArtinGaloisNs2712.matrix_linear_eq_lem_2468 val_fld_4070]
      convert hm using 1
      funext u
      simp [ArtinGaloisNs2712.IsCoeffNatDegLtPred]
  · rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro x hx
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem]
    have h1 := hx
    rw [← ArtinGaloisNs2712.sum_eq_lem_1812 E s n e] at h1
    refine CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.2 ⟨((ArtinGaloisNs2712.sumProdDef_20 E s).coeff 0)⁻¹ •
        arithmeticAction h.W.M.W (ConvexMeasureNs2026.matrixCoeffDef_6 (ArtinGaloisNs2712.sumProdDef_20 E s) e (e + ∑ v, s v)) x,
      Submodule.smul_mem _ _ (CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.1 h1), ?_⟩
    rw [map_smul, ArtinGaloisNs2712.matrix_linear_eq_lem_2468 val_fld_4070, ArtinGaloisNs2712.matrix_linear_eq_lem_2468 he0,
      ArtinGaloisNs2712.coeff_eq_lem_1022 _ he0 val_fld_4070]
    funext u
    simp [smul_smul, inv_mul_cancel₀ hc]

end ArtinGaloisNs3116
end ArtinGaloisNs1896
end AnalyticZeroFree.Field
