import Proofs.CombinatoricsGraph.LinearRecurrenceNs130CoeffNatDeg
import Proofs.CoreArithmetic.LinearRecurrenceNs130SumEq1576
import Proofs.MatrixLinear.LinearRecurrenceNs130NcardEventually

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

section
variable {R : Type} [CommRing R] {k m e : ℕ} {φ y : R⸨X⸩} {n : Fin k → ℕ} {b : Fin k → R⸨X⸩}
  {N : Matrix (Fin k) (Fin k) R[X]}

theorem CoreArithmeticNs2444.coeff_eq_zero_of_sum_lem (hb : CoreArithmeticNs2444 n b) (hφ : CoreArithmeticEchelonNs2 k φ) (hy : CoreArithmeticEchelonNs4 m y)
    (hN : ∀ l, y * b l = ∑ l', aeval φ (N l l') * b l') (he : m < e * k) : N.trace.coeff e = 0 := by
  rw [Matrix.trace, finsetSum_coeff]
  refine Finset.sum_eq_zero fun l _ => hb.witt_subspace_eq_zero_lem_10 (q := N l) (m := m + n l) hφ ?_ (by push_cast; omega)
  exact hN l ▸ hy.mul (hb.monic l).core_arithmetic_eq_lem_14618

theorem CoreArithmeticNs2444.coeff_eq_of_sum_lem_14 (hb : CoreArithmeticNs2444 n b) (hφ : CoreArithmeticEchelonNs2 k φ) (hy : CoreArithmeticEchelonNs2 (e * k) y)
    (hN : ∀ l, y * b l = ∑ l', aeval φ (N l l') * b l') : N.trace.coeff e = k := by
  have h : ∀ l, (N l l).coeff e = 1 := fun l => by
    have hm := hy.mul (hb.monic l)
    rw [hN l] at hm
    exact (hb.witt_subspace_lt_of_poly_coeff_lem (q := N l) hφ hm.core_arithmetic_eq_lem_14618).symm.trans hm.1
  simp [Matrix.trace, h]

end

theorem core_arithmetic_eq_lem_22448 : IsArtinGaloisEqPred798 := by
  intro _ _ k m hk
  obtain ⟨c, hc, diff_det_eq_of_matrix_lem_6⟩ := det_nat_deg_eq_of_matrix_coeff_lem k m hk
  refine ⟨c, hc, fun A γ φ f h hA hφ hf hh => ?_⟩
  obtain ⟨n, b, hn, hb⟩ := core_arithmetic_exists_lem_422 hA hk hφ hf
  choose N hN using fun a a' => hb.matrix_exists_lem_84 fun l => h a * h a' * b l
  have hN' : ∀ a a' l, ((h a).1 * (h a').1) * (b l).1 = ∑ l', aeval φ.1 (N a a' l l') * (b l').1 := fun a a' l => by
    simpa only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, mvpoly_poly_exists_lem_72] using congrArg Subtype.val (hN a a' l)
  have hm : ∀ a a' : Fin k, CoreArithmeticEchelonNs2 (2 * m + a + a') ((h a).1 * (h a').1) := fun a a' => by
    rw [show 2 * m + a + a' = m + a + (m + a') by omega]
    exact (hh a).mul (hh a')
  obtain ⟨D, hD, hd, hG⟩ := diff_det_eq_of_matrix_lem_6 (Matrix.of fun a a' => (N a a').trace)
    (fun a a' e he => hn.coeff_eq_zero_of_sum_lem hφ (hm a a').core_arithmetic_eq_lem_14618 (hN' a a') he)
    fun a a' e he => hn.coeff_eq_of_sum_lem_14 hφ (he ▸ hm a a') (hN' a a')
  refine ⟨D, hD, hd, fun T hT => ?_⟩
  rw [← eval_C_mul, ← hG, ← coe_evalRingHom, RingHom.map_det, matrixMatrixDef_4]
  congr 1
  ext a a'
  simpa using sum_mem_of_matrix_ncard_lem hk hT (hb.matrix_linear_ne_zero_of_ncard_lem hk hT) (hN a a')

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
