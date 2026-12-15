import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

theorem core_arithmetic_eq_lem_11864 : IsArtinGaloisEqPred1542 := by
  intro IsConvexMeasureExistsPred82 hM hA hC hR k F _ _ _ hK
  obtain ⟨x, hx, -⟩ := hK.prime_spectrum_abs_mem_lem
  have hnc : ∀ c d : k, x - algebraMap k F c ≠ algebraMap k F d := by
    intro c d h
    apply hx
    rw [sub_eq_iff_eq_add] at h
    rw [h, ← map_add]
    exact isAlgebraic_algebraMap _
  choose f hf using fun c : k => IsConvexMeasureExistsPred82 k F (x - algebraMap k F c) (hnc c)
  haveI := hK.val_fld_182
  have hinj : Function.Injective f := by
    intro c c' h
    have h1 := hf c
    have h2 := hf c'
    rw [h] at h1
    have g1 : (f c').suppSumProdDef 1 (x - algebraMap k F c) := Or.inr (by omega)
    have g2 : (f c').suppSumProdDef 1 (x - algebraMap k F c') := Or.inr (by omega)
    have coreArithmeticDef_2204 := (f c').matrix_linear_eq_lem_4472 hM hA g1 g2
    have e : x - algebraMap k F c - (x - algebraMap k F c') = algebraMap k F (c' - c) := by
      rw [map_sub]; ring
    rw [e] at coreArithmeticDef_2204
    exact (sub_eq_zero.mp ((f c').abs_eq_zero_lem_240 hC coreArithmeticDef_2204)).symm
  exact Infinite.of_injective f hinj

end Arithmetic2.CoreArithmeticNs3662
