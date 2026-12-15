import Proofs.CoreArithmetic.KMatrixLinearStruct112
import Proofs.MatrixLinear.MatrixLinearNs1748Iff74

set_option autoImplicit false
open IntermediateField Set UniformBounds UniformBounds.MatrixLinearNs1748 MatrixLinearNs2160.MatrixLinearNs718.J

namespace ProjectiveVarieties.K

theorem CoreArithmeticNs1616.iff {k K : Type} [Field k] [Field K] [Algebra k K] (fg : ArtinGaloisNs k K) {n : ℕ} {O : ValuationSubring K} {u : Fin n → K}
    {i : Fin n} {D : Fin n → Derivation k K K} : CoreArithmeticNs2538.IsMvpolyPolyMatrixIffPred4 O u i D ↔ IsMvpolyPolyValNeZeroPred k O u i ∧ MatrixLinearNs1134 O (u i) ∧ ArtinGaloisNs1316 u D := by
  refine ⟨fun ⟨tb, du, un, matrixLinearDef_666⟩ => ?_, fun ⟨val_iff_lem_160, un, polynomial_rings_iff_lem_218⟩ => ⟨val_iff_lem_160.1, Matrix.ext fun a b => (polynomial_rings_iff_lem_218.dual a b).trans Matrix.one_apply.symm,
    fun a => Iff.trans ⟨un.2.2 a, fun h => h.trans_lt un.2.1⟩ (val_iff_lem_74 O un.1).symm, val_iff_lem_160.2.2⟩⟩
  have n0 := tb.1.ne_zero i
  have l : O.valuation (u i) < 1 := (un _).2 (by rw [div_self n0]; exact O.one_mem)
  exact ⟨⟨tb, l, matrixLinearDef_666⟩, ⟨n0, l, fun a h => (val_iff_lem_74 O n0).1 ((un a).1 h)⟩, fg, tb,
    fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩

theorem artin_galois_eq_lem_444 : CoreArithmeticStruct478 → AbsStruct40 → CoreArithmeticNs2538.AbsStruct40 := by
  intro o tb k K _ _ _ _ n m q z y μ π matrix_linear_le_lem_842 top combinatoricsGraphDef_40 m1 fin h_eq_hyp_8246 t0 t1
  have := submoduleDef_248 (AlgebraicClosure ℚ) k
  have fg : ArtinGaloisNs k K := fg_def.2 ⟨_, finite_range y, top⟩
  obtain ⟨D, polynomial_rings_iff_lem_218⟩ := matrix_linear_exists_lem o.matrixLinearDef_1116 fg combinatoricsGraphDef_40
  obtain ⟨M, M0, g, matrixLinearDef_936, hg⟩ := tb k K n q z D y μ polynomial_rings_iff_lem_218 ⟨top, m1, fin⟩ n m z π matrix_linear_le_lem_842 combinatoricsGraphDef_40.isAlgebraic_field h_eq_hyp_8246
    fun O u i D' val_iff_lem_160 un matrixLinearDef_580 I => by
      obtain ⟨β, hβ, matrix_linear_eq_lem_4104, e⟩ := val_exists_lem_122 z O
      have d := (CoreArithmeticNs1616.iff fg).2 ⟨val_iff_lem_160, un, matrixLinearDef_580⟩
      beta_reduce
      rw [← e, ← map_inv₀, ← val_iff_lem_74 O (inv_ne_zero matrix_linear_eq_lem_4104), div_inv_eq_mul]
      rcases hβ with rfl | ⟨a, rfl⟩
      · rw [mul_one]
        exact t0 O u i D' d I _ rfl
      · convert t1 a O u i D' d I (wt I i) rfl using 1
        simp only [convexMeasureDef_624, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        ring
  have key : ∀ a, (∀ O : ValuationSubring K, O.valuation a ≤ ht z O) → CoreArithmeticNs2538.IsForm k μ z M (g * a) := by
    intro a ha O u i D' d
    obtain ⟨val_iff_lem_160, un, matrixLinearDef_580⟩ := (CoreArithmeticNs1616.iff fg).1 d
    have IsConvexMeasureLePred102 := (o.val_abs_ne_zero_lem_4 k K fg _ O u i val_iff_lem_160).1
    have h := ((o.val_exists_lem_172 k K fg _ z D polynomial_rings_iff_lem_218 O IsConvexMeasureLePred102).2.1 u i M _ _ val_iff_lem_160 un).1
      ((hg O IsConvexMeasureLePred102 _ un).smul (mul_inv_le_one_of_le₀ (ha O) zero_le))
    obtain ⟨ideal_zmod_eventually_lem, combinatoricsGraphDef_306⟩ := matrix_linear_ne_zero_lem_760 o.matrixLinearDef_1116 polynomial_rings_iff_lem_218 matrixLinearDef_580
    have mvpolyPolyDef_950 : IsDerivExistsPred14 D z = 1 := by
      rw [IsDerivExistsPred14, ← Matrix.det_one (n := Fin n)]
      exact congrArg _ (Matrix.ext fun a b => (polynomial_rings_iff_lem_218.dual a b).trans Matrix.one_apply.symm)
    rw [one_mul, ← map_pow, ← val_iff_lem_74 O (pow_ne_zero _ ideal_zmod_eventually_lem)] at h
    convert h using 1
    rw [show (Matrix.of fun a b => D' a (z b)).det = (IsDerivExistsPred14 D u)⁻¹ from eq_inv_of_mul_eq_one_right ((combinatoricsGraphDef_306 z).symm.trans mvpolyPolyDef_950)]
    ring
  exact ⟨M, M0, g, matrixLinearDef_936, by simpa using key 1 fun O => (map_one _).trans_le (artin_galois_le_lem_100 _ _), fun a => key _ fun O => val_le_lem_190 z O a⟩

end ProjectiveVarieties.K
