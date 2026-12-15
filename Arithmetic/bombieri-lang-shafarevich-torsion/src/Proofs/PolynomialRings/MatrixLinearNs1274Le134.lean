import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308

namespace Arithmetic2.WittSubspaceNs904.MatrixLinearNs1274

open Arithmetic2.V.SchemeSetting

theorem val_le_lem_134 {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ArtinGaloisNs80 k K}
    (Δ : PolynomialRingsNs1372 Y) (O : ValuationSubring K) (hk : ∀ a : k, algebraMap k K a ∈ O) {j : Fin Δ.count} {z : K}
    (hz : Δ.MvpolyPolyStruct58 O j z) : O.valuation z ≤ 1 := by
  obtain ⟨b, l, hO, core_arithmetic_eq_lem_15176, -⟩ := hz
  rw [core_arithmetic_eq_lem_15176, ValuationSubring.valuation_le_one_iff, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    Finset.sum_div]
  refine sum_mem fun m hm => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, m i = Δ.deg j := by
    have h := Δ.homogeneous j l (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  rw [← IsPolyCoeffNatDegLePred6, ← Finset.prod_pow_eq_pow_sum, mul_div_assoc, ← Finset.prod_div_distrib]
  simp_rw [← div_pow]
  exact mul_mem (hk _) (prod_mem fun i _ => pow_mem (hO i) _)

end Arithmetic2.WittSubspaceNs904.MatrixLinearNs1274
