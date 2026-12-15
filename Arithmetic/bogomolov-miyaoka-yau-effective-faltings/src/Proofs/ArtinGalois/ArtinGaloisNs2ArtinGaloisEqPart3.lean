import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred16
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

theorem artin_galois_eq_lem_8378 : IsMatrixLinearEqPred1870 := by
  intro K _ _ V
  refine ⟨fun D => MatrixLinearNs1896.prod_eq_zero_of_coeff_lem D V, fun D u h => ⟨MatrixLinearNs1896.artin_galois_ne_zero_lem_104 h, ?_, fun u' => ?_, fun D' u' h' => ?_⟩,
    fun D u n => ?_, fun ι _ s u hs => ?_⟩
  all_goals simp only [MatrixLinearNs1896.prime_iff_lem_2] at *
  · rw [MatrixLinearNs1896.artin_galois_eq_lem_1982, map_inv₀, h]
  · rw [h]
  · rw [MatrixLinearNs1896.core_arithmetic_le_lem_6606, MatrixLinearNs1896.artin_galois_eq_lem_2674, map_mul, map_div₀, h, h']
    exact ⟨rfl, rfl⟩
  · rw [MatrixLinearNs1896.abs_sum_prod_mem_lem_12, map_pow]
    exact ⟨fun h => by rw [h], fun hn h => MatrixLinearNs1896.artin_galois_iff_lem_14 hn.ne' h⟩
  · rw [MatrixLinearNs1896.val_eq_lem_270 hs]

end Arithmetic2.Parshin.ArtinGaloisNs2
