import Proofs.CoreArithmetic.MatrixLinearNs806CoreArithmeticEqPart2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MatrixLinearNs806
open Matrix Module PureShimura.L
variable {D : PolynomialRingsNs280} (T : MatrixLinearNs1490 D) {σ : ℂ ≃+* ℂ} {y y' x x' z z' : IsPolynomialRingsEqPred490 D.n ℝ} {u u' : ℕ → CoreArithmeticNs1920 D.n ℤ} {N : ℕ}

theorem matrix_eq_lem_2002 {n : ℕ} {A B : CoreArithmeticNs1920 n ℤ} (h : MatrixLinearNs774 N (A * B) 1) : MatrixLinearNs774 N (B * A) 1 := by
  rw [matrix_norm_iff_of_prime_lem, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h ⊢
  exact mul_eq_one_comm.1 h
theorem matrix_linear_eq_lem_4446 {n : ℕ} (γ : matrixLinearDef_768 n) (y : IsPolynomialRingsEqPred490 n ℝ) : arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := by
  rw [arithmeticAction, arithmeticAction, mulVec_mulVec, (matrix_linear_eq_lem_8980 γ).2, one_mulVec]
theorem core_arithmetic_le_lem_6248 {M : ℕ} (d : N ∣ M) : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 N := Subgroup.closure_mono fun _ h => ⟨h.1, core_arithmetic_eq_lem_21510 d h.2⟩
namespace MatrixLinearNs1490
theorem one' (h : y ∈ D.X) {γ : matrixLinearDef_768 D.n} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : T.SchemesCurvesNs244 (.refl ℂ) y (arithmeticAction γ y) fun _ => γ.1 :=
  (T.one y h _ _).2 ⟨γ, g, rfl, fun _ _ => artin_galois_eq_lem_6518⟩
theorem polynomial_rings_eq_lem_6668 (p : 0 < N) (e : MatrixLinearNs774 N (u N * u' N) 1) (h : T.IsMatrixLinearExistsPred124 σ u N x x') : T.IsMatrixLinearExistsPred124 σ.symm u' N x' x := by
  obtain ⟨v, m, c⟩ := h
  obtain ⟨v', m', c'⟩ := T.inv _ _ _ _ m
  have a := matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := v' N)) (core_arithmetic_dvd_lem_168 (matrix_dvd_lem_12 c artin_galois_eq_lem_6518) e)
  have b := matrix_dvd_lem_12 (c' N p) (artin_galois_eq_lem_6518 (A := u' N))
  rw [← mul_assoc, mul_one] at a
  rw [one_mul] at b
  exact ⟨v', m', core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 a) b⟩
theorem matrix_linear_eq_lem_120 (m : T.SchemesCurvesNs244 σ y y' u) {γ : matrixLinearDef_768 D.n} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m' : T.SchemesCurvesNs244 σ (arithmeticAction γ y) z u') :
    ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, z = arithmeticAction β y' ∧ ∀ N, 0 < N → MatrixLinearNs774 N (u' N * γ.1) (β.1 * u N) := by
  obtain ⟨v, i, c⟩ := T.inv _ _ _ _ m
  have a := T.mul _ _ _ _ _ _ _ i (T.mul _ _ _ _ _ _ _ (T.one' (T.wf _ _ _ _ m).1 g) m')
  rw [show σ.symm.trans ((RingEquiv.refl ℂ).trans σ) = .refl ℂ from σ.symm_trans_self] at a
  obtain ⟨β, b, e, f⟩ := (T.one _ (T.wf _ _ _ _ m).2.1 _ _).1 a
  refine ⟨β, b, e, fun N p => core_arithmetic_dvd_lem_168 ?_ (matrix_dvd_lem_12 (f N p) artin_galois_eq_lem_6518)⟩
  have := matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := u' N * γ.1)) (c N p)
  rw [mul_one, ← mul_assoc] at this
  exact matrix_eq_lem_450 this
theorem core_arithmetic_mem_lem_432 (p : 0 < N) (d : 3 ∣ N) (e : MatrixLinearNs774 N (u N * u' N) 1) (h : T.IsMatrixLinearExistsPred124 σ u N x x') (h' : T.IsMatrixLinearExistsPred124 σ u N z z')
    (o : z ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 N) {x}) : z' ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 N) {x'} := by
  obtain ⟨γ, g, _, rfl, rfl⟩ := o
  obtain ⟨v, m, c⟩ := h
  obtain ⟨w, m', c'⟩ := h'
  obtain ⟨β, b, rfl, f⟩ := T.matrix_linear_eq_lem_120 m (core_arithmetic_le_lem_6248 d g) m'
  refine ⟨β, Subgroup.subset_closure ⟨(((card_abs_eq_lem_4 D 3).1 β).1 b).1, ?_⟩, _, rfl, rfl⟩
  have a := matrix_dvd_lem_12 (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (core_arithmetic_dvd_lem_168 (f N p) (matrix_dvd_lem_12 artin_galois_eq_lem_6518 c))) (matrix_dvd_lem_12 c' (((card_abs_eq_lem_4 D N).1 γ).1 g).2))
    (artin_galois_eq_lem_6518 (A := u' N))
  have a' := matrix_dvd_lem_12 (artin_galois_eq_lem_6518 (A := β.1)) e
  rw [mul_one, mul_assoc] at a
  rw [mul_one] at a'
  exact core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 a') (core_arithmetic_dvd_lem_168 a e)
end MatrixLinearNs1490

theorem matrix_abs_lt_lem_2 : MatrixLinearNs14 := fun D T σ y y' u m => by
  obtain ⟨u', m', c⟩ := T.inv _ _ _ _ m
  have w := T.wf _ _ _ _ m
  have w' := T.wf _ _ _ _ m'
  refine ⟨⟨u', ⟨fun N N' p d => ⟨w.2.2.2.1 N N' p d, w'.2.2.2.1 N N' p d⟩, fun N p a => ⟨(w.2.2.2.2 N p a).1, (w'.2.2.2.2 N p a).1⟩,
    fun N p => ⟨c N p, matrix_eq_lem_2002 (c N p)⟩⟩, m', fun N p x x' => ⟨T.polynomial_rings_eq_lem_6668 p (matrix_eq_lem_2002 (c N p)), T.polynomial_rings_eq_lem_6668 p (c N p)⟩⟩,
    fun γ g _ _ => T.matrix_linear_eq_lem_120 m g, fun γ g => ⟨T.mul _ _ _ _ _ _ _ m (T.one' w.2.1 g), ?_⟩, fun M x x' p d h =>
      ⟨fun N e => ?_, fun z z' h' => ⟨T.core_arithmetic_mem_lem_432 p d (matrix_eq_lem_2002 (c M p)) h h',
        T.core_arithmetic_mem_lem_432 p d (c M p) (T.polynomial_rings_eq_lem_6668 p (matrix_eq_lem_2002 (c M p)) h) (T.polynomial_rings_eq_lem_6668 p (matrix_eq_lem_2002 (c M p)) h')⟩⟩⟩
  · have := T.one' (T.wf _ _ _ _ (T.one' w.1 g)).2.1 (inv_mem g)
    rw [matrix_linear_eq_lem_4446] at this
    exact T.mul _ _ _ _ _ _ _ this m
  · obtain ⟨v, a, b⟩ := h
    exact ⟨v, a, core_arithmetic_dvd_lem_168 ((T.wf _ _ _ _ a).2.2.2.1 N M p e) (core_arithmetic_dvd_lem_168 (core_arithmetic_eq_lem_21510 e b) (matrix_eq_lem_450 (w.2.2.2.1 N M p e)))⟩

end PureShimura.MatrixLinearNs806
