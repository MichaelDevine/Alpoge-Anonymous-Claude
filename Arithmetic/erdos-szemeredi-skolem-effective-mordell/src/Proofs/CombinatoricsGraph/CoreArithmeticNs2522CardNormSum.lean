import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticNs194
import Proofs.ComplexAnalytic.CoreArithmeticNs2522AnalyticEqDiff
import Proofs.MatrixLinear.KArtinGaloisEq

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : CoreArithmeticNs194 ν} {κ : ℂ}

omit [DecidableEq ν] in
theorem card_norm_sum_ne_zero_lem (t : ℝ) : ‖ex t‖ = 1 := by simp [diff_exp_norm_eq_lem_2]

theorem CoreArithmeticNs194.MatrixLinearNs1850.card_exists_lem_116 (h : T.MatrixLinearNs1850 Ω W κ) (c a : V ν) : mvpoly_poly_eq_lem_4 1 c (CoreArithmeticNs1748 Ω) a =
    κ * ex (sym (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map c)) * mvpoly_poly_eq_lem_4 1 (T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (CoreArithmeticNs1748 W) (T.map a) := by
  rw [mvpoly_poly_eq_lem_4, h.2.2, mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, map_add, add_assoc, ← T.sym_map, PolynomialRingsNs1402.matrix_linear_eq_lem_10454, PolynomialRingsNs1402.matrix_linear_eq_lem_9632]
  simp only [ofReal_one, one_mul, ofReal_add, PolynomialRingsNs1402.artin_galois_eq_lem_10166]
  ring

theorem det_eq_of_matrix_lem_232 (A : Matrix ν ν ℂ) :
    (of fun j k : Option ν => j.elim (k.elim 1 fun _ => 0) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ν)]
  convert det_fromBlocks_zero₂₁ A (0 : Matrix ν PUnit.{1} ℂ) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem CoreArithmeticNs194.MatrixLinearNs1850.matrix_det_eq_lem_10 (h : T.MatrixLinearNs1850 Ω W κ) (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (hW : MatrixLinearNs1282 W) :
    ∃ B : Matrix (Option ν) (Option ν) ℂ, B.det ^ 4 = κ ^ 8 ∧ ∀ c,
      mvpoly_poly_ideal_eq_zero_lem_10 Ω c = (κ * ex (sym (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map c))) • mvpoly_poly_ideal_eq_zero_lem_10 W (T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  refine ⟨_, by rw [det_eq_of_matrix_lem_232 A, hA], fun c => funext fun j => ?_⟩
  cases j with
  | none =>
    have := h.card_exists_lem_116 c 0
    simp only [mvpoly_poly_eq_lem_4, map_zero, zero_add, sym, Prod.fst_zero, Prod.snd_zero, dotProduct_zero, sub_zero,
      ofReal_zero, mul_zero, PolynomialRingsNs1402.torus_fourier_ne_zero_lem, one_mul] at this
    simp [vecMul, dotProduct, Fintype.sum_option, matrix_linear_eq_lem_10374 h_step_hyp_61992.1, matrix_linear_eq_lem_10374 hW.1, this, sym]
  | some j =>
    obtain ⟨P, hP⟩ := h_step_hyp_61992.polynomial_rings_prop_lem_1754
    obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
    have h1 := has_deriv_eq_lem_104 h_step_hyp_61992 c a
    have h2 := (has_deriv_eq_lem_104 hW (T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map a)).const_mul
      (κ * ex (sym (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map c)))
    simp only [h.card_exists_lem_116 c, map_smul] at h1
    have h3 := h1.unique h2
    rw [hper, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h3
    simp [h3, vecMul, dotProduct, Fintype.sum_option]

theorem CoreArithmeticNs194.artin_galois_eq_lem_5160 (T : CoreArithmeticNs194 ν) :
    ∃ γ : CombinatoricsGraphNs704 ν, ∀ Ω W κ, MatrixLinearNs1282 Ω → MatrixLinearNs1282 W → T.MatrixLinearNs1850 Ω W κ → γ.CoreArithmeticNs3616 Ω W := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (core_arithmetic_eq_lem_118 n l) = core_arithmetic_eq_lem_118 n l' := fun n l =>
    (T.prop_fld_302 l).imp fun l' e => by rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278)),
    fun a => ex (sym (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map a)), fun n a a' => ?_, ⟨T.det_eq_lem_278, by simp⟩,
    fun a => card_norm_sum_ne_zero_lem _, fun M l _ => ?_⟩, fun Ω W κ h_step_hyp_61992 hW h => ⟨κ, h.1, fun a => ?_, fun A => ?_⟩⟩
  · simp only [CoreArithmeticNs22, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.prop_fld_32 l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_7888, PolynomialRingsNs1402.matrix_linear_eq_lem_4696, ex, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.det_eq_lem_278.1 ⬝ᵥ l'.2 - T.det_eq_lem_278.2 ⬝ᵥ l'.1)]
    generalize T.det_eq_lem_278.1 ⬝ᵥ l'.2 - T.det_eq_lem_278.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring
  · simp [h.2.2 a, mvpoly_poly_eq_lem_4, mul_assoc]
  · obtain ⟨B, hB, hj⟩ := h.matrix_det_eq_lem_10 h_step_hyp_61992 hW
    have e : (of fun i j => mvpoly_poly_ideal_eq_zero_lem_10 Ω (A i) j) = of (fun i j => (κ * ex (sym (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map (A i)))) *
        ((of fun i j => mvpoly_poly_ideal_eq_zero_lem_10 W (T.map (A i) + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) j) * B) i j) := by
      ext i j
      rw [of_apply, hj]
      rfl
    rw [detMatrixDef, e, det_mul_column, det_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_option, mul_pow, mul_pow _ B.det, hB, detMatrixDef]
    simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight]
    ring

theorem CoreArithmeticNs194.MatrixLinearNs1850.polynomial_rings_eq_zero_of_mvpoly_poly_lem_220 (h : T.MatrixLinearNs1850 Ω W κ) (c : V ν) : ∃ a, ‖CoreArithmeticNs1748 Ω a‖ = ‖κ‖ * ‖CoreArithmeticNs1748 W c‖ := by
  refine ⟨T.map.symm (c - core_arithmetic_eq_lem_118 2 T.det_eq_lem_278), ?_⟩
  rw [h.2.2, mvpoly_poly_eq_lem_4, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one, one_mul,
    card_norm_sum_ne_zero_lem, one_mul]

end CoreArithmeticNs2522
