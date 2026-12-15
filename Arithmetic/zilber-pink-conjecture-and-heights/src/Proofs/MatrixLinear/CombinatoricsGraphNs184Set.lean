import Proofs.CoreArithmetic.CombinatoricsGraphNs184MatrixSumEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs184
open Matrix L
open PolynomialRingsNs1684 (CoreArithmeticNs3878 matrixMatrixDef_106)
open W (coreArithmeticDef_224 IsPolynomialRingsNeZeroPred)
theorem set : IsLogCardLePred2 := fun D D₁ F ε q b _ Γ M n R X hn lv hR core_arithmetic_le_lem_5742 mvpoly_poly_tot_deg_eq_lem_10 mvpolyPolyProdDef_8 matrix_linear_eq_lem_2478 => by
  obtain ⟨s, q0, ⟨⟨d, d0, d1, d2⟩, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩, -, ce⟩ := b.complexAnalyticDef_134
  refine ⟨s, hn, lv, core_arithmetic_le_lem_5742, mvpolyPolyProdDef_8, ?_, _, q, ⟨⟨d, d0, d1.trans q0, d2⟩, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500⟩, mvpoly_poly_tot_deg_eq_lem_10, fun α h => ?_⟩
  · obtain e | e := (b.mvpoly_poly_eq_lem_4 R).card.eq_zero_or_pos
    · rw [e, Nat.cast_zero, Real.log_zero]; exact zero_le_two.trans core_arithmetic_le_lem_5742
    · exact (Real.log_le_log (Nat.cast_pos.2 e) (Nat.cast_le.2 Finset.card_image_le)).trans matrix_linear_eq_lem_2478
  obtain ⟨a, h', rfl⟩ := Finset.mem_image.1 h
  obtain ⟨a1, m, -, A, B, p, p'⟩ := hR a h'
  obtain ⟨u, v⟩ := submodule_iff_lem_66.1 (inv_mem a1).1
  have deriv_norm_integral_le_lem_2 : ∀ i j, ((a⁻¹.1 * matrixMatrixDef_208 ℚ b.ι) i j).den ∣ M := fun i j => by
    have : (a⁻¹.1 * matrixMatrixDef_208 ℚ b.ι) i j = Rat.divInt ((B * b.ι) i j) M := by
      have := congrFun₂ ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans ((congrArg (· * matrixMatrixDef_208 ℚ b.ι) p').trans (Matrix.smul_mul _ _ _))) i j
      rw [Rat.divInt_eq_div, eq_div_iff (by positivity), coe_units_inv, mul_comm]
      exact this.symm
    exact_mod_cast this ▸ Rat.den_dvd _ _
  refine ⟨⟨⟨M, m, le_rfl, deriv_norm_integral_le_lem_2⟩, (rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a⁻¹.isUnit)).trans polynomial_rings_eq_lem_4406, fun x => ?_,
    fun y c => matrix_linear_eq_of_matrix_lem_776 _ _ y ▸ prime_mem_lem_36 (inv_mem a1) (polynomial_rings_exists_lem_690 y c), core_arithmetic_le_lem_4402, fun x _ => ?_⟩, deriv_norm_integral_le_lem_2, fun ω c => ?_, fun x => ?_⟩
  · rw [Matrix.mul_assoc, polynomial_rings_eq_lem_3516, ← Matrix.mul_assoc, u, Matrix.mul_assoc, mulVec_mulVec]
  · rw [← one_mulVec x, ← a.inv_mul, ← mulVec_mulVec]
    refine Submodule.mem_comap (f := a⁻¹.1.mulVecLin).1 (Submodule.span_le.2 ?_ (val_fld_2500 trivial))
    rintro _ ⟨ω, y, c, rfl⟩
    exact Submodule.subset_span ⟨ω, y, c, by
      rw [mulVecLin_apply, mulVec_mulVec _ _ ω, ← v ω c, ← mulVec_mulVec, mulVec_mulVec _ a⁻¹.1]⟩
  · obtain ⟨ω', c', e⟩ := ce ω c
    exact ⟨ω', c', by rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← v ω' c', Matrix.mul_assoc], e⟩
  · have z : ∀ {k k'} (A : Matrix (Fin k) (Fin k') ℤ) x, submoduleDef_248 (A *ᵥ x) = matrixMatrixDef_208 ℚ A *ᵥ submoduleDef_248 x := matrix_eq_lem_24 (Int.castRingHom ℚ)
    have : (M : ℚ) • submoduleDef_248 x = a⁻¹.1 *ᵥ submoduleDef_248 ((∑ i, b.O i * b.ι * b.X i) *ᵥ A *ᵥ x) := by
      rw [b.one.1, one_mulVec, z, show matrixMatrixDef_208 ℚ A = _ from p, smul_mulVec, mulVec_smul, mulVec_mulVec, a.inv_mul, one_mulVec]
    rw [this, sum_mulVec, show ∀ f : Fin b.m → IsPolynomialRingsEqPred490 D₁.n ℤ, submoduleDef_248 (∑ i, f i) = ∑ i, submoduleDef_248 (f i) from
      fun f => funext fun j => by simp [submoduleDef_248], mulVec_sum]
    refine sum_mem fun i _ => Submodule.subset_span ⟨b.O i, b.X i *ᵥ A *ᵥ x, b.one.2 i, ?_⟩
    have c : matrixMatrixDef_208 ℚ (b.O i) ∈ cen D₁.L ℚ := sum_eq_lem_1688 (Int.castRingHom ℚ) fun x => mvpoly_poly_coeff_eq_lem_76 fun u y => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, (b.one.2 i x trivial).2 y trivial]
    rw [← mulVec_mulVec _ _ (b.X i), ← mulVec_mulVec _ (b.O i), z, z, mulVec_mulVec _ a⁻¹.1, ← v _ c, ← mulVec_mulVec _ _ a⁻¹.1,
      mulVec_mulVec _ a⁻¹.1]
    rfl
end PureShimura.CoreArithmeticNs2568.CombinatoricsGraphNs184
