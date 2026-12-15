import Proofs.ComplexAnalytic.TorusFourierNs22AbsNeZero
import Proofs.MatrixLinear.CoreArithmeticNs2522PolynomialRingsNe

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : CoreArithmeticNs194 ν} {κ : ℂ}

theorem CoreArithmeticNs194.MatrixLinearNs1850.combinatorics_graph_eq_lem_2470 (h : T.MatrixLinearNs1850 Ω W κ) (c a : MatrixStruct42 ν) :
    complex_analytic_prop_lem_48 1 c (matrixDef_518 Ω) a =
    κ * wittSubspaceDef_304 (wittSubspaceDef_82 (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map c)) * complex_analytic_prop_lem_48 1
      (T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (matrixDef_518 W) (T.map a) := by
  rw [complex_analytic_prop_lem_48, h.2.2, complex_analytic_prop_lem_48, complex_analytic_prop_lem_48, map_add, add_assoc, ← T.sym_map,
    core_arithmetic_eq_lem_16490, core_arithmetic_eq_lem_17964]
  simp only [ofReal_one, one_mul, ofReal_add, matrix_linear_eq_lem_13108]
  ring

theorem det_eq_of_matrix_lem_232 (A : Matrix ν ν ℂ) :
    (of fun j k : Option ν => j.elim (k.elim 1 fun _ => 0) fun j =>
      k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ν)]
  convert det_fromBlocks_zero₂₁ A (0 : Matrix ν PUnit.{1} ℂ) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem CoreArithmeticNs194.MatrixLinearNs1850.matrix_det_eq_lem_102 (h : T.MatrixLinearNs1850 Ω W κ) (h_step_hyp_61992 : ComplexAnalyticNs12 Ω)
    (hW : ComplexAnalyticNs12 W) :
    ∃ B : Matrix (Option ν) (Option ν) ℂ, B.det ^ 4 = κ ^ 8 ∧ ∀ c,
      matrixSumMatrixDef_26 Ω c = (κ * wittSubspaceDef_304 (wittSubspaceDef_82 (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map c))) • matrixSumMatrixDef_26 W
        (T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  refine ⟨_, by rw [det_eq_of_matrix_lem_232 A, hA], fun c => funext fun j => ?_⟩
  cases j with
  | none =>
    have := h.combinatorics_graph_eq_lem_2470 c 0
    simp only [complex_analytic_prop_lem_48, map_zero, zero_add, wittSubspaceDef_82, Prod.fst_zero, Prod.snd_zero,
      dotProduct_zero, sub_zero,
      ofReal_zero, mul_zero, matrix_linear_ne_zero_lem_794, one_mul] at this
    simp [vecMul, dotProduct, Fintype.sum_option, witt_subspace_eq_lem_2744 h_step_hyp_61992.1, witt_subspace_eq_lem_2744 hW.1, this,
      wittSubspaceDef_82]
  | some j =>
    obtain ⟨P, hP⟩ := h_step_hyp_61992.complex_analytic_eq_lem_676
    obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
    have h1 := has_deriv_eq_lem_10 h_step_hyp_61992 c a
    have h2 := (has_deriv_eq_lem_10 hW (T.map c + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map a)).const_mul
      (κ * wittSubspaceDef_304 (wittSubspaceDef_82 (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map c)))
    simp only [h.combinatorics_graph_eq_lem_2470 c, map_smul] at h1
    have h3 := h1.unique h2
    rw [hper, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h3
    simp [h3, vecMul, dotProduct, Fintype.sum_option]

theorem CoreArithmeticNs194.artin_galois_eq_lem_5160 (T : CoreArithmeticNs194 ν) :
    ∃ γ : CombinatoricsGraphNs704 ν, ∀ Ω W κ, ComplexAnalyticNs12 Ω → ComplexAnalyticNs12 W → T.MatrixLinearNs1850 Ω W κ →
      γ.CoreArithmeticNs3616 Ω W := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (core_arithmetic_eq_lem_118 n l) = core_arithmetic_eq_lem_118 n l' := fun n l =>
    (T.prop_fld_302 l).imp fun l' e => by rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278)),
    fun a => wittSubspaceDef_304 (wittSubspaceDef_82 (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map a)), fun n a a' => ?_, ⟨T.det_eq_lem_278, by
      simp⟩,
    fun a => norm_exists_lem_168 _, fun M l _ => ?_⟩, fun Ω W κ h_step_hyp_61992 hW h => ⟨κ, h.1, fun a => ?_,
      fun A => ?_⟩⟩
  · simp only [CoreArithmeticNs22, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.prop_fld_32 l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946,
      core_arithmetic_eq_lem_18276, wittSubspaceDef_304, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.det_eq_lem_278.1 ⬝ᵥ l'.2 - T.det_eq_lem_278.2 ⬝ᵥ l'.1)]
    generalize T.det_eq_lem_278.1 ⬝ᵥ l'.2 - T.det_eq_lem_278.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring
  · simp [h.2.2 a, complex_analytic_prop_lem_48, mul_assoc]
  · obtain ⟨B, hB, hj⟩ := h.matrix_det_eq_lem_102 h_step_hyp_61992 hW
    have e : (of fun i j => matrixSumMatrixDef_26 Ω (A i) j) = of (fun i j =>
      (κ * wittSubspaceDef_304 (wittSubspaceDef_82 (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map (A i)))) *
        ((of fun i j => matrixSumMatrixDef_26 W (T.map (A i) + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) j) * B) i j) := by
      ext i j
      rw [of_apply, hj]
      rfl
    rw [detMatrixDef, e, det_mul_column, det_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ,
      Fintype.card_option, mul_pow, mul_pow _ B.det, hB, detMatrixDef]
    simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight]
    ring

theorem CoreArithmeticNs194.MatrixLinearNs1850.polynomial_rings_eq_zero_of_mvpoly_poly_lem_220 (h : T.MatrixLinearNs1850 Ω W κ) (c : MatrixStruct42 ν) :
    ∃ a, ‖matrixDef_518 Ω a‖ = ‖κ‖ * ‖matrixDef_518 W c‖ := by
  refine ⟨T.map.symm (c - core_arithmetic_eq_lem_118 2 T.det_eq_lem_278), ?_⟩
  rw [h.2.2, complex_analytic_prop_lem_48, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one,
    one_mul,
    norm_exists_lem_168, one_mul]

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem CoreArithmeticNs24.absDef_314 (s : CoreArithmeticNs24 Ω W) (h : ComplexAnalyticNs12 Ω) : ComplexAnalyticNs12 W := by
  cases s with
  | translate S hS => exact matrix_det_eq_lem_116 h hS
  | rotate U hU => exact core_arithmetic_eq_of_matrix_det_lem_46 h hU
  | invert i => exact combinatorics_graph_prop_of_matrix_lem_26 h i

theorem norm_exists_of_matrix_lem_2 (h : ComplexAnalyticNs12 Ω) (S : Matrix ν ν ℤ) (hS : S.IsSymm)
    (c : MatrixStruct42 ν) :
    ∃ a, ‖matrixDef_518 (Ω + S.map (↑)) c‖ = ‖matrixDef_518 Ω a‖ := by
  obtain ⟨T, hT⟩ := matrix_prop_lem_66 hS
  obtain ⟨a, ha⟩ := (hT Ω h).polynomial_rings_eq_zero_of_mvpoly_poly_lem_220 c
  exact ⟨a, by simp [ha]⟩

theorem norm_exists_of_matrix_det_lem (h : ComplexAnalyticNs12 Ω) (U : Matrix ν ν ℤ) (hU : IsUnit U.det)
    (c : MatrixStruct42 ν) :
    ∃ a, ‖matrixDef_518 ((U.map (↑))ᵀ * Ω * U.map (↑)) c‖ = ‖matrixDef_518 Ω a‖ := by
  obtain ⟨T, hT⟩ := matrix_prop_of_det_lem_6 hU
  obtain ⟨a, ha⟩ := (hT Ω h).polynomial_rings_eq_zero_of_mvpoly_poly_lem_220 c
  exact ⟨a, by simp [ha]⟩

theorem norm_exists_lem_8 (h : ComplexAnalyticNs12 Ω) (i : ν) (c : MatrixStruct42 ν) :
    ∃ a, ‖matrixDef_518 (matrixDetAbsDef i Ω) c‖ ^ 2 = ‖Ω i i‖ * ‖matrixDef_518 Ω a‖ ^ 2 := by
  obtain ⟨a, ha⟩ := (core_arithmetic_prop_lem_1750 h i).polynomial_rings_eq_zero_of_mvpoly_poly_lem_220 c
  have h0 : Ω i i ≠ 0 := fun e => by simpa [e] using matrix_linear_lt_lem_98 h i
  have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 2 = ‖Ω i i‖ := by
    rw [← norm_pow, one_div, cpow_ofNat_inv_pow]
    simp
  refine ⟨a, ?_⟩
  rw [ha, mul_pow, norm_div, div_pow, h1, norm_one, one_pow, ← mul_assoc,
    mul_one_div_cancel (norm_ne_zero_iff.2 h0),
    one_mul]

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ}

theorem core_arithmetic_prop_of_matrix_lem_148 (T : CoreArithmeticNs194 ν) {f : Matrix ν ν ℂ → Matrix ν ν ℂ} (h₁ : ∀ Z,
    ComplexAnalyticNs12 Z → ComplexAnalyticNs12 (f Z))
    (h₂ : ∀ Z, ComplexAnalyticNs12 Z → ∃ Y, ComplexAnalyticNs12 Y ∧ f Y = Z) (h₃ : ∀ Z, ComplexAnalyticNs12 Z →
      ∃ κ, T.MatrixLinearNs1850 Z (f Z) κ) (h : ComplexAnalyticNs12 Ω) :
    ∃ γ : CombinatoricsGraphNs704 ν, γ.CoreArithmeticNs44 ∧ γ.CoreArithmeticNs3616 Ω (f Ω) := by
  obtain ⟨γ, hγ⟩ := T.artin_galois_eq_lem_5160
  have k : ∀ Z, ComplexAnalyticNs12 Z → γ.CoreArithmeticNs3616 Z (f Z) :=
    fun Z IsConvexMeasureExistsPred82 => (h₃ Z IsConvexMeasureExistsPred82).elim fun κ => hγ _ _ κ IsConvexMeasureExistsPred82 (h₁ Z IsConvexMeasureExistsPred82)
  refine ⟨γ, ⟨fun Z IsConvexMeasureExistsPred82 => ⟨_, h₁ Z IsConvexMeasureExistsPred82, k Z IsConvexMeasureExistsPred82⟩, fun Z IsConvexMeasureExistsPred82 => ?_⟩, k Ω h⟩
  obtain ⟨Y, hY, rfl⟩ := h₂ Z IsConvexMeasureExistsPred82
  exact ⟨Y, hY, k Y hY⟩

theorem CoreArithmeticNs24.artin_galois_eq_lem_5160 (s : CoreArithmeticNs24 Ω W) (h : ComplexAnalyticNs12 Ω) :
    ∃ γ : CombinatoricsGraphNs704 ν, γ.CoreArithmeticNs44 ∧ γ.CoreArithmeticNs3616 Ω W := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := matrix_prop_lem_66 hS
    have := core_arithmetic_prop_of_matrix_lem_148 T (f := fun Z => Z + S.map (Int.cast : ℤ → ℂ)) (fun _ k =>
      matrix_det_eq_lem_116 k hS)
      (fun _ k => matrix_eq_lem_2428 k hS) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | rotate U hU =>
    obtain ⟨T, hT⟩ := matrix_prop_of_det_lem_6 hU
    have := core_arithmetic_prop_of_matrix_lem_148 T (f := fun Z =>
      (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ))
      (fun _ k => core_arithmetic_eq_of_matrix_det_lem_46 k hU) (fun _ k => matrix_eq_of_det_lem_2 k hU) (fun Z k => ⟨_, hT Z k⟩) h
    exact this
  | invert i =>
    exact core_arithmetic_prop_of_matrix_lem_148 _ (fun _ k => combinatorics_graph_prop_of_matrix_lem_26 k i)
      (fun _ k => matrix_linear_exists_lem_1062 k i) (fun Z k => ⟨_, core_arithmetic_prop_lem_1750 k i⟩) h

theorem abs_eq_lem_1432 (c : Relation.ReflTransGen CoreArithmeticNs24 Ω W) (h : ComplexAnalyticNs12 Ω) :
    ComplexAnalyticNs12 W := by
  induction c with
  | refl => exact h
  | tail _ s ih => exact s.absDef_314 ih

theorem abs_eq_lem_796 : IsMatrixExistsPred22 := by
  intro g Ω W h c
  induction c with
  | refl =>
    obtain ⟨γ, hγ⟩ := CombinatoricsGraphNs704.core_arithmetic_eq_lem_7642 (ν := Fin g)
    exact ⟨γ, ⟨fun Z k => ⟨Z, k, hγ Z⟩, fun Z k => ⟨Z, k, hγ Z⟩⟩, hγ Ω⟩
  | tail c s ih =>
    obtain ⟨γ, γ₁, γ₂⟩ := ih
    obtain ⟨δ, δ₁, δ₂⟩ := s.artin_galois_eq_lem_5160 (abs_eq_lem_1432 c h)
    obtain ⟨ε, hε⟩ := γ.core_arithmetic_prop_lem_3570 δ
    refine ⟨ε, ⟨fun X hX => ?_, fun Z IsConvexMeasureExistsPred82 => ?_⟩, hε _ _ _ γ₂ δ₂⟩
    · obtain ⟨Y, hY, k⟩ := γ₁.1 X hX
      obtain ⟨Z, IsConvexMeasureExistsPred82, k'⟩ := δ₁.1 Y hY
      exact ⟨Z, IsConvexMeasureExistsPred82, hε _ _ _ k k'⟩
    · obtain ⟨Y, hY, k'⟩ := δ₁.2 Z IsConvexMeasureExistsPred82
      obtain ⟨X, hX, k⟩ := γ₁.2 Y hY
      exact ⟨X, hX, hε _ _ _ k k'⟩

theorem core_arithmetic_eq_lem_21238 : IsMatrixEqPred60 := fun _ _ h a =>
  ⟨witt_subspace_eq_lem_2744 h.1 a, fun m j => by rw [witt_subspace_eq_lem_2892, add_comm]⟩

theorem core_arithmetic_eq_lem_9618 : IsMatrixExistsPred220 := by
  intro g Ω h q
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (h.complex_analytic_ne_zero_lem_2 (m := 2) even_two two_ne_zero ((2 : ℝ)⁻¹ • q))
  refine ⟨q + matrixDef_680 b, ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, fun e =>
    hb ?_⟩
  · ext i <;> simp [matrixDef_680, core_arithmetic_eq_lem_118, wittSubspaceDef_170, div_eq_inv_mul]
  · simp [combinatoricsGraphDef_348, complex_analytic_prop_lem_48, smul_smul, e]

end CoreArithmeticNs2522

end
