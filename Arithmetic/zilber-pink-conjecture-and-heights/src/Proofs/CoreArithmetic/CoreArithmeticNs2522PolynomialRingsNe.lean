import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic640
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart18

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : MatrixLinearNs1568 (Fin g) 2 → MatrixLinearNs1568 (Fin g) M} {γ : CombinatoricsGraphNs704 (Fin g)}

private theorem polynomial_rings_ne_zero_lem_240 (n : ℕ) (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    core_arithmetic_eq_lem_118 n (l + l') = core_arithmetic_eq_lem_118 n l + core_arithmetic_eq_lem_118 n l' := by
  rw [core_arithmetic_eq_lem_118, matrix_linear_lt_lem_124, smul_add, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118]

private theorem core_arithmetic_exists_lem_812 (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : core_arithmetic_eq_lem_118 n (-l) = -core_arithmetic_eq_lem_118 n l := by
  ext <;> simp [core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem]

private theorem core_arithmetic_exists_lem_918 (hN : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (b : MatrixLinearNs1568 (Fin g) N) (l' : (Fin g → ℤ) × (Fin g → ℤ)), l = up b + (N : ℤ) • l' := by
  have := NeZero.mk hN
  obtain ⟨r, hr⟩ := zmodZmodDef (m := N) l
  obtain ⟨l', hl⟩ := hr 0
  exact ⟨r, l', by rw [zero_add] at hl; rw [← hl, show up (0 : MatrixLinearNs1568 (Fin g) N) = 0 by ext <;> simp [up], zero_add]⟩

theorem CoreArithmeticNs22.symm (h : CoreArithmeticNs22 N a a') : CoreArithmeticNs22 N a' a := by
  obtain ⟨l, hl⟩ := h
  exact ⟨-l, by rw [core_arithmetic_exists_lem_812, ← hl, neg_sub]⟩

theorem CoreArithmeticNs22.polynomial_rings_eq_lem_88 (hM : M ≠ 0) (hN : N ∣ M) (h : CoreArithmeticNs22 N a a') : CoreArithmeticNs22 M a a' := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hN
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, matrix_linear_eq_zero_lem_1018, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast, inv_mul_cancel_right₀ hk]

theorem core_arithmetic_iff_lem_706 (a : V (Fin g)) (b : MatrixLinearNs1568 (Fin g) N) : CoreArithmeticNs22 N (a + IsConvexMeasureExistsPred2 b) a := by
  exact ⟨up b, by rw [add_sub_cancel_left, witt_eq_of_prime_lem_20, core_arithmetic_eq_lem_118]⟩

theorem core_arithmetic_iff_lem_168 : CoreArithmeticNs22 N a 0 ↔ ∃ l, a = core_arithmetic_eq_lem_118 N l := by
  simp only [CoreArithmeticNs22, sub_zero]

theorem CoreArithmeticNs22.convex_measure_eq_zero_lem_962 (hN : N ≠ 0) (h : CoreArithmeticNs22 N a' a) : ∃ b : MatrixLinearNs1568 (Fin g) N, CoreArithmeticNs22 1 a' (a + IsConvexMeasureExistsPred2 b) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨b, l', rfl⟩ := core_arithmetic_exists_lem_918 hN l
  refine ⟨b, l', ?_⟩
  rw [← sub_sub, hl, witt_eq_of_prime_lem_20, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, smul_add, add_sub_cancel_left, Int.cast_natCast,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 hN), Nat.cast_one, inv_one, one_smul]

theorem CombinatoricsGraphNs704.convex_measure_eq_zero_lem_962 (γ : CombinatoricsGraphNs704 (Fin g)) (a : V (Fin g)) (hN : N ≠ 0) (b : MatrixLinearNs1568 (Fin g) N) :
    ∃ b' : MatrixLinearNs1568 (Fin g) N, CoreArithmeticNs22 1 (γ.map (a + IsConvexMeasureExistsPred2 b')) (γ.map a + IsConvexMeasureExistsPred2 b) := by
  have h : CoreArithmeticNs22 N (γ.map (γ.map.symm (γ.map a + IsConvexMeasureExistsPred2 b))) (γ.map a) := by
    rw [Equiv.apply_symm_apply]
    exact core_arithmetic_iff_lem_706 _ _
  obtain ⟨b', hb⟩ := ((γ.prop_fld_1958 _ _ _).1 h).convex_measure_eq_zero_lem_962 hN
  exact ⟨b', by simpa only [Equiv.apply_symm_apply] using (γ.prop_fld_1958 _ _ _).2 hb.symm⟩

theorem CombinatoricsGraphNs704.core_arithmetic_prop_lem_3702 (γ : CombinatoricsGraphNs704 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (h : CoreArithmeticNs22 M a 0) :
    ∃ b : MatrixLinearNs1568 (Fin g) M, CoreArithmeticNs22 1 (γ.map (IsConvexMeasureExistsPred2 b)) a := by
  have h' : CoreArithmeticNs22 M (γ.map (γ.map.symm a)) (γ.map 0) := by
    rw [Equiv.apply_symm_apply]
    exact h.trans (γ.map_zero.polynomial_rings_eq_lem_88 hM h₂.two_dvd).symm
  obtain ⟨b, hb⟩ := ((γ.prop_fld_1958 _ _ _).1 h').convex_measure_eq_zero_lem_962 hM
  exact ⟨b, by simpa only [Equiv.apply_symm_apply, zero_add] using (γ.prop_fld_1958 _ _ _).2 hb.symm⟩

theorem CoreArithmeticNs22.norm_eq_lem_52 (hP : IsMatrixEqPred60) (h : CoreArithmeticNs22 1 a' a) : ∃ η : ℂ, ‖η‖ = 1 ∧
    (∀ M, CoreArithmeticNs22 M a 0 → η ^ (2 * M) = 1) ∧ ∀ Ω, MatrixLinearNs1282 Ω → ∀ j, mvpoly_poly_ideal_eq_zero_lem_10 Ω a' j = η * mvpoly_poly_ideal_eq_zero_lem_10 Ω a j := by
  obtain ⟨m, hm⟩ := h
  rw [core_arithmetic_eq_lem_118, Nat.cast_one, inv_one, one_smul, sub_eq_iff_eq_add'] at hm
  refine ⟨_, ?_, fun M hM => ?_, fun Ω h_step_hyp_61992 j => hm ▸ (hP g Ω h_step_hyp_61992 a).2 m j⟩
  · rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, ex, mul_right_comm, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  · obtain ⟨l, rfl⟩ := core_arithmetic_iff_lem_168.1 hM
    rcases eq_or_ne M 0 with rfl | h0
    · simp
    have h_deriv_hyp_28 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0
    rw [ex, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I
      (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1 + M * (m.1 ⬝ᵥ m.2)), core_arithmetic_eq_lem_118, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_4696]
    congr 1
    push_cast
    field_simp

theorem norm_eq_lem_152 (hP : IsMatrixEqPred60) (h_step_hyp_61992 : MatrixLinearNs1282 Ω) {A A' : Option (Fin g) → V (Fin g)}
    (h : ∀ i, CoreArithmeticNs22 1 (A i) (A' i)) : ‖detMatrixDef Ω A‖ = ‖detMatrixDef Ω A'‖ := by
  choose η h1 _ h2 using fun i => (h i).norm_eq_lem_52 hP
  have h3 : detMatrixDef Ω A = (∏ i, η i) * detMatrixDef Ω A' := by
    simp only [detMatrixDef, h2 _ Ω h_step_hyp_61992]
    exact det_mul_column η _
  simp [h3, h1]

theorem det_prod_eq_of_matrix_lem_10 (Ω : Matrix (Fin g) (Fin g) ℂ) (η : Option (Fin g) → ℂ) (A : Option (Fin g) → V (Fin g)) :
    (of fun i j => η i * mvpoly_poly_ideal_eq_zero_lem_10 Ω (A i) j).det = (∏ i, η i) * detMatrixDef Ω A := by
  exact det_mul_column η _

theorem norm_exists_lem_202 (t : ℝ) : ‖ex t‖ = 1 := by
  rw [ex, mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem CombinatoricsGraphNs850.core_arithmetic_ne_zero_lem_638 (hP : IsMatrixEqPred60) (hA : IsMatrixExistsPred22) (h : CombinatoricsGraphNs850 N R F) (hN : N ≠ 0)
    (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (a : V (Fin g)) : ∃ I : Option (Fin g) → MatrixLinearNs1568 (Fin g) N, (detMatrixDef Ω fun i => a + IsConvexMeasureExistsPred2 (I i)) ≠ 0 := by
  obtain ⟨Ω', hF, hs⟩ := h.reduce Ω h_step_hyp_61992
  obtain ⟨γ, -, c, hc, -, hw⟩ := hA g Ω Ω' h_step_hyp_61992 hs
  obtain ⟨c', C, s, t, hc', -, hd⟩ := h.decay
  obtain ⟨I, hI⟩ := (hd Ω' hF).1 (γ.map a)
  choose I' hI' using fun i => γ.convex_measure_eq_zero_lem_962 a hN (I i)
  rw [← norm_eq_lem_152 hP (h.absDef_314 Ω' hF) hI'] at hI
  refine ⟨I', fun h0 => ?_⟩
  have h1 := hw fun i => a + IsConvexMeasureExistsPred2 (I' i)
  rw [h0, zero_pow four_ne_zero] at h1
  exact pow_ne_zero 4 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (Finset.prod_ne_zero_iff.2 fun i _ =>
    norm_ne_zero_iff.1 ((γ.matrix_norm_ne_zero_lem _).trans_ne one_ne_zero)))
    (norm_pos_iff.1 ((mul_pos hc' (Real.exp_pos _)).trans_le hI))) h1.symm

theorem CombinatoricsGraphNs850.core_arithmetic_prop_lem_2978 (hP : IsMatrixEqPred60) (hA : IsMatrixExistsPred22) (h : CombinatoricsGraphNs850 N R F) (hN : N ≠ 0) :
    IsMatrixNeZeroPred2 g N := by
  intro Ω h_step_hyp_61992 a h0
  obtain ⟨I, hI⟩ := h.core_arithmetic_ne_zero_lem_638 hP hA hN h_step_hyp_61992 a
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => torus_fourier_ne_zero_lem_4 _) hI
    ((det_prod_eq_of_matrix_lem_10 Ω (fun i => ex (sym (IsConvexMeasureExistsPred2 (I i)) a)) fun i => a + IsConvexMeasureExistsPred2 (I i)).symm.trans (congrFun h0 I))

theorem core_arithmetic_ne_zero_lem_420 (hP : IsMatrixEqPred60) (hC : IsMatrixExistsPred220) (hM : M ≠ 0) (h₄ : 4 ∣ M) (h_step_hyp_61992 : MatrixLinearNs1282 Ω) :
    ∃ χ : MatrixLinearNs1568 (Fin g) 2 → MatrixLinearNs1568 (Fin g) M, PolynomialRingsNs452 χ ∧ ∀ c, CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 (χ c)) ≠ 0 := by
  have key (c : MatrixLinearNs1568 (Fin g) 2) : ∃ b : MatrixLinearNs1568 (Fin g) M, CoreArithmeticNs22 2 (IsConvexMeasureExistsPred2 b) (core_arithmetic_eq_lem_118 4 (up c)) ∧ CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b) ≠ 0 := by
    obtain ⟨a, ha, h0⟩ := hC g Ω h_step_hyp_61992 (core_arithmetic_eq_lem_118 4 (up c))
    obtain ⟨b, hb⟩ := ((ha.polynomial_rings_eq_lem_88 hM (Dvd.dvd.trans (by norm_num) h₄)).trans
      ((core_arithmetic_iff_lem_168.2 ⟨_, rfl⟩).polynomial_rings_eq_lem_88 hM h₄)).convex_measure_eq_zero_lem_962 hM
    rw [zero_add] at hb
    obtain ⟨η, -, -, hη⟩ := hb.norm_eq_lem_52 hP
    refine ⟨b, (hb.symm.polynomial_rings_eq_lem_88 two_ne_zero (one_dvd 2)).trans ha, fun h => h0 ?_⟩
    rw [← (hP g Ω h_step_hyp_61992 a).1, hη Ω h_step_hyp_61992, (hP g Ω h_step_hyp_61992 _).1, h, mul_zero]
  choose χ h1 h2 using key
  refine ⟨χ, fun q hq => ?_, h2⟩
  obtain ⟨l, rfl⟩ := core_arithmetic_iff_lem_168.1 hq
  obtain ⟨c, l', rfl⟩ := core_arithmetic_exists_lem_918 two_ne_zero l
  refine ⟨c, (h1 c).trans (CoreArithmeticNs22.symm ⟨l', ?_⟩)⟩
  rw [polynomial_rings_ne_zero_lem_240, add_sub_cancel_left, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, matrix_linear_eq_zero_lem_1018, smul_smul]
  norm_num

end CoreArithmeticNs2522
