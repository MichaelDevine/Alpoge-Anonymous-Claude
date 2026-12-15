import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_10390 : IsMatrixLinearEqPred1462 := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := T.matrix_linear_eq_lem_7804.polynomial_rings_mem_of_has_deriv_deriv_lem
  have hm := T.loc.fill L Ω F t hB X b S M hM
  have matrixLinearDef_1292 := T.matrix_linear_eq_lem_7804.form.val_fld_4822 L Ω F t hB X b S M hM
  have cn := fun n : ℕ => T.matrix_linear_eq_lem_7804.form.IsAbsExistsPred188 L Ω F t hB X b S M hM n (Int.natCast_nonneg n)
  have matrixLinearDef_936 : ∀ β, M.gen X β ≠ 0 := fun β h => by
    have := (T.loc.complex_analytic_eq_lem_98 L Ω F t hB X b S M hM β).2.1
    simp [h, ComplexAnalyticNs64.val_le_lem_110] at this
  have polynomial_rings_eq_lem_3886 : ∀ (n : ℕ) q β x, M.Over x β → (x.suppSumProdDef 0 (q * M.gen X β ^ n) ↔ x.suppSumProdDef (-(((n : ℤ) • X.K + 0) x)) q) :=
    fun n q β x hx => by
    by_cases hq : q = 0
    · simp [hq, Place.suppSumProdDef]
    · have := (matrixLinearDef_1292 β n q).2.2.1 hq x hx
      rw [zpow_natCast] at this
      rw [x.matrix_linear_iff_lem_570 hq, x.matrix_linear_iff_lem_570 (mul_ne_zero hq (pow_ne_zero _ (matrixLinearDef_936 β))), this]
      simp only [add_zero, Finsupp.smul_apply, smul_eq_mul]
      omega
  have key : ∀ (n : ℕ) q, q ∈ core_arithmetic_mem_lem_4 X b.1 n ↔ ∀ β, q * M.gen X β ^ n ∈ M.CoreArithmeticNs16 β := fun n q => by
    constructor
    · rintro ⟨h1, h2⟩ β
      rw [(cn n q h1).2, Finset.sup_le_iff] at h2
      refine ⟨fun x hx => (polynomial_rings_eq_lem_3886 n q β x hx).mpr ((hC.val_fld_2362 Ω F _ q).mp h1 x), ?_, ?_⟩
      · rw [← zpow_natCast, (matrixLinearDef_1292 β n q).1]
        exact h2 _ (Finset.mem_univ _)
      · rw [← zpow_natCast, (matrixLinearDef_1292 β n q).2.1]
        exact h2 _ (Finset.mem_univ _)
    · intro h
      have h1 : q ∈ X.R n 0 := (hC.val_fld_2362 Ω F _ q).mpr fun x =>
        (polynomial_rings_eq_lem_3886 n q _ x (M.core_arithmetic_iff_lem_880 x)).mp ((h _).1 x (M.core_arithmetic_iff_lem_880 x))
      refine ⟨h1, ?_⟩
      rw [(cn n q h1).2, Finset.sup_le_iff]
      intro i _
      obtain ⟨P⟩ := (hC.val_fld_5518 L (S.K i)).nonempty
      have := (h ⟨i, P⟩).2.1
      rwa [← zpow_natCast, (matrixLinearDef_1292 ⟨i, P⟩ n q).1] at this
  intro n
  refine ⟨key n, ?_, fun q hq => (key n q).mpr fun β => ?_, ?_⟩
  · obtain ⟨i⟩ := S.pos
    refine (hm.dim (fun i => (X.D (M.z i) ^ (n : ℤ))⁻¹) (X.R n 0) (fun h => ?_) (hC.val_fld_3990 Ω F _)).congr
      fun q hq => ?_
    · exact inv_ne_zero (zpow_ne_zero _ (T.loc.vertex L Ω F t hB X b S M hM i).2.2) (congrFun h i)
    · simp only [(cn n q hq).2, ComplexAnalyticNs64.val_le_lem_110, div_eq_mul_inv]
  · refine matrix_linear_prop_lem_2428 (fun q => q * M.gen X β ^ n ∈ M.ring hC β) (by simp) (fun a h => (key n a).mp h β)
      (fun a a' h h' => add_mul a a' _ ▸ add_mem h h') (fun c a hc h => ?_) hq
    rw [Algebra.smul_def, mul_assoc]
    exact mul_mem (M.core_arithmetic_mem_lem_1034 hC hM.toCoreArithmeticNs1792 β hc) h
  · rintro n' _ ⟨a, ha, a', ha', rfl⟩
    refine (key _ _).mpr fun β => ?_
    rw [pow_add, mul_mul_mul_comm]
    exact (M.ring hC β).mul_mem ((key _ _).mp ha β) ((key _ _).mp ha' β)

end Arithmetic2.Parshin.Loc
