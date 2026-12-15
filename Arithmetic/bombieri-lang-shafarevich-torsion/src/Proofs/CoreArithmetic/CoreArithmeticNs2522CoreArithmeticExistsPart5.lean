import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinear1114
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic538
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearIff

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 PolynomialRingsNs410 Matrix

theorem PolynomialRingsNs1366.core_arithmetic_exists_lem_442 {g k r t : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : PolynomialRingsNs1366 g k Γ)
    (ht : g + k + r ≤ t) (r₀ : r ≠ 0) (hr : Even r) (h : ¬ X.ArtinGaloisNs3030 r) :
    ∃ p, X.MatrixStruct114 p (coreArithmeticDef_1506 t).factorial ∧
      ∀ y ∈ X.finrank_abs_zmod_ne_zero_lem, ∃ a, (coreArithmeticDef_1506 t).factorial • y = (p a : PolynomialRingsStruct384 (Fin g)) := by
  unfold coreArithmeticDef_1506
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.matrixLinearDef_1112 (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.matrixLinearDef_1112 (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.matrixLinearDef_1112 (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := matrix_linear_ne_zero_lem_124 g (2 * (r * k)) X.Ω H
    {G | AbelianHeightsNs520 _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.absDef_314
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ := ((X.matrix_linear_iff_lem_10 hF).tensorLiouvilleDef_6 r₀).deriv_exists_of_mvpoly_poly_lem_14 X.absDef_314 (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha => mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show wittSubspaceDef_174 g (2 * (r * k)) ^ 2 ≤
      wittSubspaceDef_174 t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold wittSubspaceDef_174
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (wittSubspaceDef_174 t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (wittSubspaceDef_174 t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.matrixLinearDef_1618) : a ∈ X.coreArithmeticDef_690 (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.coreArithmeticDef_690 (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.coreArithmeticDef_690 (r ^ 2)) : ∃ l, (c : ℝ) • (linear_recurrence_eq_of_computable_lem a - e (linear_recurrence_eq_of_computable_lem a)) = (k : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.matrix_linear_iff_lem_344.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, matrix_linear_eq_zero_lem_1018, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := matrix_linear_eq_zero_of_submodule_lem_10 (e := e) fun l => by
    obtain ⟨a, ha⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 (matrix_linear_eq_lem_1662 l)
    obtain ⟨l', hl'⟩ := index (period (X.exponent a (CoreArithmeticNs2794.core_arithmetic_iff_lem_564.2 ⟨l, ha⟩)))
    rw [show linear_recurrence_eq_of_computable_lem (k • a) = k • linear_recurrence_eq_of_computable_lem a from map_nsmul matrixLinearDef_536 k a, ha, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, matrix_linear_eq_zero_lem_1018, ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.coreArithmeticDef_690 (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 (matrix_linear_eq_lem_1662 l)
    convert X.exponent b (CoreArithmeticNs2794.core_arithmetic_iff_lem_564.2 ⟨l, hb⟩) using 1
    refine CoreArithmeticNs2794.inj_eq_lem_52 ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul matrixLinearDef_536 c _).trans (((congrArg _ (map_sub matrixLinearDef_536 _ _)).trans hl).trans
      (map_nsmul matrixLinearDef_536 k b).symm)
  replace range (a) : p a ∈ X.coreArithmeticDef_690 (r ^ 2) := by
    rw [← X.matrix_linear_iff_lem_344, ← mem, hp, ← map_smul]
    exact range _
  have core_arithmetic_eq_lem_15624 (a b : PolynomialRingsStruct384 (Fin g)) : sym (linear_recurrence_eq_of_computable_lem a) (linear_recurrence_eq_of_computable_lem b) = IsMatrixSumEqPred2 a b := by simp [sym, IsMatrixSumEqPred2, linear_recurrence_eq_of_computable_lem, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by rw [hp, hA], fun a b => ?_, fun a => CoreArithmeticNs2794.inj_eq_lem_52 ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← core_arithmetic_eq_lem_15624, ← core_arithmetic_eq_lem_15624, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => matrix_linear_ne_zero_lem_384 X.absDef_314 hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b, .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2 (index (X.matrix_linear_mem_lem_2730 r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end CoreArithmeticNs2522
