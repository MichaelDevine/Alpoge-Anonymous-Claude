import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical NNReal

theorem core_arithmetic_eq_lem_24902 : IsMatrixLinearEqPred1234 := by
  intro cl artin_galois_le_lem_818 polynomial_rings_eq_lem_4466 co matrix_linear_iff_lem_120 L Ω F _ _ _ _ _ _ t ht hg X b S M hM x hx
  have op := S.core_arithmetic_iff_lem_156.1 hx
  have matrix_linear_eventually_lem_124 : ∀ y, M.Over y (M.sp x) ↔ M.sp y = M.sp x := fun y => by simp [ComplexAnalyticNs64.Over, op]
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, -⟩ := artin_galois_le_lem_818.coord L Ω F t ht X b S M hM.pre (M.sp x)
  obtain ⟨mid, matrix_linear_mem_lem_1776⟩ := c1 x (M.core_arithmetic_iff_lem_880 x)
  change x.nat_deg_exists_lem (cen M x) = 1 at matrix_linear_mem_lem_1776
  have small : M.v (M.sp x).1 (algebraMap Ω F (x.val (M.par (M.sp x)))) < 1 := by rw [hM.ext]; exact mid.1
  have coeffDef_70 : M.v (M.sp x).1 (cen M x) = 1 := by rw [cen, Valuation.map_sub_eq_of_lt_left _ (matrix_linear_eq_lem_12938 ▸ small), matrix_linear_eq_lem_12938]
  have separable_eq_lem_16 : M.red (M.sp x).1 (cen M x) = coreArithmeticDef_2488 M (M.sp x) := by
    rw [cen, hM.toCoreArithmeticNs1792.core_arithmetic_eq_lem_7778 matrix_linear_eq_lem_12938.le small.le, (hM.core_arithmetic_eq_zero_lem_196 _ _ small.le).2 small, sub_zero, coreArithmeticDef_2488]
  have CombinatoricsGraphNs140 : X.D (cen M x) = X.D (M.par (M.sp x)) := by simp [cen]
  have z0 : cen M x ≠ 0 := fun h => by simp [h] at coeffDef_70
  have coreArithmeticDef_1360 : ∀ y ≠ x, M.sp y = M.sp x → y.nat_deg_exists_lem (cen M x) = 0 := fun y hy e => by
    have r := (hM.par (M.sp x)).1.1 y ((matrix_linear_eventually_lem_124 y).2 e)
    have rc := y.artin_galois_eq_lem_1500 cl.val_fld_270 (x.val (M.par (M.sp x)))
    refine (y.core_arithmetic_iff_lem_16 cl z0 (y.matrix_linear_eq_lem_4472 cl.val_eq_lem_308 cl.artinGaloisDef_482 r rc)).1 ?_
    rw [cen, y.artin_galois_mem_lem_14 cl r rc, y.val_iff_lem_102 cl.val_eq_lem_308 cl.artinGaloisDef_482 cl.val_fld_270 cl.val_fld_4816, sub_ne_zero]
    exact fun h => hy ((c2 _ mid).unique ⟨(matrix_linear_eventually_lem_124 y).2 e, h⟩ ⟨M.core_arithmetic_iff_lem_880 x, rfl⟩)
  have mem : ∀ (j : ℤ) h, M.v (M.sp x).1 h ≤ 1 → x.suppSumProdDef (-j) h → (∀ y ≠ x, M.sp y = M.sp x → y.suppSumProdDef 0 h) →
      cen M x ^ j * h ∈ M.CoreArithmeticNs16 (M.sp x) := fun j h h1 h2 h3 => by
    have : M.v (M.sp x).1 (cen M x ^ j * h) ≤ 1 := by simpa [coeffDef_70] using h1
    refine ⟨fun y hy => ?_, this, by rwa [op]⟩
    by_cases e : y = x
    · subst e
      simpa using y.matrix_linear_le_lem_176 cl.val_eq_lem_308 (n := j) (Or.inr (by rw [y.artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 z0, matrix_linear_mem_lem_1776, mul_one])) h2
    · simpa using y.matrix_linear_le_lem_176 cl.val_eq_lem_308 (n := 0) (a := cen M x ^ j)
        (Or.inr (by rw [y.artin_galois_eq_zero_lem_668 cl.val_eq_lem_308 z0, coreArithmeticDef_1360 y e ((matrix_linear_eventually_lem_124 y).1 hy), mul_zero])) (h3 y e ((matrix_linear_eventually_lem_124 y).1 hy))
  have core_arithmetic_eq_lem_13686 : ∀ (j : ℤ) h, M.v (M.sp x).1 h ≤ 1 →
      M.red (M.sp x).1 (cen M x ^ j * h) = coreArithmeticDef_2488 M (M.sp x) ^ j * M.red (M.sp x).1 h := fun j h h1 => by
    rw [hM.zmod_le_lem_74 _ _ _ (by simp [coeffDef_70]) h1, hM.toCoreArithmeticNs1792.abs_eq_lem_188 coeffDef_70, separable_eq_lem_16]
  obtain ⟨a1, -, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, -, a7, -⟩ := co Ω F X x _ matrix_linear_mem_lem_1776
  obtain ⟨mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, -, val_fld_2352, -⟩ := co L _ (S.X _) (M.sp x).2 (coreArithmeticDef_2488 M (M.sp x)) (hM.par _).2.1
  have nat : ∀ m : ℕ, ∀ h ∈ M.CoreArithmeticNs16 (M.sp x),
      MatrixLinearExpansionNs b.1 (x.mvpoly_poly_tot_deg_exists_lem (cen M x) m h) ((M.sp x).2.mvpoly_poly_tot_deg_exists_lem (coreArithmeticDef_2488 M (M.sp x)) m (M.red (M.sp x).1 h)) := by
    intro m
    induction m with
    | zero =>
      intro h hh
      rw [Nat.cast_zero, ← a7 h (hh.1 x (M.core_arithmetic_iff_lem_880 x)), ← val_fld_2352 _ (hM.value _ h hh).1]
      exact (hM.value _ h hh).2 x (M.core_arithmetic_iff_lem_880 x)
    | succ m ih =>
      intro h hh
      have matrixDef_726 : MatrixLinearExpansionNs b.1 (-x.val h) (-(M.sp x).2.val (M.red (M.sp x).1 h)) := by
        simpa using (core_arithmetic_le_lem_5498 0).core_arithmetic_prop_lem_12 ((hM.value _ h hh).2 x (M.core_arithmetic_iff_lem_880 x))
      have polynomialRingsDef_562 : M.v (M.sp x).1 (algebraMap Ω F (-x.val h)) ≤ 1 := by rw [hM.ext]; exact matrixDef_726.le
      have v1 := (M.v (M.sp x).1).map_add_le hh.2.1 polynomialRingsDef_562
      have := ih _ (mem (-1) _ v1 (by simpa [sub_eq_add_neg] using x.core_arithmetic_eq_lem_11278 cl (hh.1 x (M.core_arithmetic_iff_lem_880 x)))
        fun y _ e => cl.artinGaloisDef_482 Ω F y _ _ _ (hh.1 y ((matrix_linear_eventually_lem_124 y).2 e)) (y.artin_galois_eq_lem_1500 cl.val_fld_270 _))
      rw [core_arithmetic_eq_lem_13686 _ _ v1, hM.zmod_le_lem_42 _ _ _ hh.2.1 polynomialRingsDef_562, hM.toCoreArithmeticNs1792.core_arithmetic_eq_lem_18132 (b.artin_galois_exists_lem_4 _) matrixDef_726, a3, polynomial_rings_eq_lem_3516, a1, mvpoly_poly_eq_lem_1986,
        polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_690, if_neg (by omega), if_neg (by omega), add_zero, add_zero] at this
      simpa using this
  have all : ∀ h, M.v (M.sp x).1 h ≤ 1 → (∀ y ≠ x, M.sp y = M.sp x → y.suppSumProdDef 0 h) → ∀ i,
      MatrixLinearExpansionNs b.1 (x.mvpoly_poly_tot_deg_exists_lem (cen M x) i h) ((M.sp x).2.mvpoly_poly_tot_deg_exists_lem (coreArithmeticDef_2488 M (M.sp x)) i (M.red (M.sp x).1 h)) := by
    intro h h1 h2 i
    have := nat (i.natAbs + (x.nat_deg_exists_lem h).natAbs) _ (mem (i.natAbs + (x.nat_deg_exists_lem h).natAbs - i) h h1 (Or.inr (by omega)) h2)
    rw [core_arithmetic_eq_lem_13686 _ _ h1, a3, polynomial_rings_eq_lem_3516] at this
    simpa using this
  refine ⟨matrix_linear_mem_lem_1776, CombinatoricsGraphNs140, coeffDef_70, separable_eq_lem_16, all, fun n q hq hr i => ?_⟩
  obtain ⟨e1, e2⟩ := (matrix_linear_iff_lem_120 L Ω F t ht hg X b S M hM).2.2.2.2.2.2.1 (M.sp x) n q
  rw [IsCoreArithmeticEqPred1172, coeff_eq_lem_6, coeff_eq_lem_6, CombinatoricsGraphNs140, ← e2 hq]
  refine all _ (e1 ▸ hq) (fun y hy e => ?_) i
  have := ((co Ω F X y _ (c1 y ((matrix_linear_eventually_lem_124 y).2 e)).2).2.2.2.2.2.2.2.2.1 n 0 q).1 (by simpa using hr y hy e)
  simpa using this

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
