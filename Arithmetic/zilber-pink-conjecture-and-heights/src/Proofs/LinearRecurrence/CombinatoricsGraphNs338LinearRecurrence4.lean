import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

namespace Arithmetic2.RelativeForm.CombinatoricsGraphNs338
open Polynomial

theorem linear_recurrence_prop_lem_4 {k F L : Type} [Field k] [Field F] [Algebra k F] [FiniteDimensional k F]
    [Field L] [Algebra k L] (x : F) (r : L)
    (hr : ((Algebra.lmul k F x).charpoly.map (algebraMap k L)).IsRoot r) :
    ((minpoly k x).map (algebraMap k L)).IsRoot r := by
  classical
  have : Nonempty (Fin (Module.finrank k F)) := ⟨⟨0, Module.finrank_pos⟩⟩
  set b := Module.finBasis k F
  set A := Algebra.leftMulMatrix b x with h_step_hyp_60346
  have hA : aeval A (minpoly k x) = 0 := by
    rw [h_step_hyp_60346, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  set IsCoreArithmeticLePred128 := A.map (algebraMap k L) with h_step_hyp_6370
  have h_le_hyp_11758 : aeval IsCoreArithmeticLePred128 ((minpoly k x).map (algebraMap k L)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have mvpoly_poly_coeff_eq_lem_106 : IsCoreArithmeticLePred128 = (Algebra.ofId k L).mapMatrix A := rfl
    rw [mvpoly_poly_coeff_eq_lem_106, Polynomial.aeval_algHom_apply, hA, map_zero]
  have hch : (Algebra.lmul k F x).charpoly = A.charpoly := by
    rw [h_step_hyp_60346, Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]
  rw [hch, ← Matrix.charpoly_map] at hr
  have hspec : r ∈ spectrum L IsCoreArithmeticLePred128 := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hr
  have hmem := spectrum.subset_polynomial_aeval IsCoreArithmeticLePred128 ((minpoly k x).map (algebraMap k L)) ⟨r, hspec, rfl⟩
  rw [h_le_hyp_11758, spectrum.zero_eq] at hmem
  exact Set.mem_singleton_iff.mp hmem

end Arithmetic2.RelativeForm.CombinatoricsGraphNs338
