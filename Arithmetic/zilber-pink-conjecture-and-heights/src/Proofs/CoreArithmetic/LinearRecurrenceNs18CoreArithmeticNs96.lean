import Proofs.PolynomialRings.LinearRecurrenceNs18AbsExistsPred162
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.LinearRecurrenceNs18
open Matrix Finset Polynomial

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {W d : ℕ} {a ψ e e' π π' s s' : Matrix n n ℚ}
  {χ : Matrix n' n' ℚ} {Q j : Matrix n n ℝ} {U U' : Matrix n' n' ℝ}
def CoreArithmeticNs96 (W : ℕ) (ψ e e' : Matrix n n ℚ) (χ : Matrix n' n' ℚ) (j : Matrix n n ℝ) (U U' : Matrix n' n' ℝ) : Prop :=
  ∃ φ φ' : Matrix (n ⊕ n') (n ⊕ n') ℚ, AbelianHeightsNs490 W φ ∧ φ' * φ = fromBlocks e 0 0 1 ∧ φ = fromBlocks e' 0 0 1 * φ * fromBlocks e 0 0 1 ∧
    R φ * fromBlocks j 0 0 U = fromBlocks j 0 0 U' * R φ ∧ ((fromBlocks ψ 0 0 χ)⁻¹ * φᵀ * fromBlocks ψ 0 0 χ * φ).trace ≤ W
theorem core_arithmetic_eq_zero_lem_8 (u : IsUnit ψ.det) (u' : IsUnit χ.det) (CoreArithmeticNs3740 : 2 ≤ W) {A A' : Matrix n n ℚ} {B B' : Matrix n n' ℚ} {C C' : Matrix n' n ℚ}
    {D D' : Matrix n' n' ℚ} (artin_galois_eq_lem_276 : AbelianHeightsNs490 W A) (cont_sum_eq_lem_2 : AbelianHeightsNs490 W B) (supp_coeff_eq_lem_16 : AbelianHeightsNs490 W C) (mvpoly_poly_det_exists_lem_2 : AbelianHeightsNs490 W D)
    (i : A' * A + B' * C = e ∧ A' * B + B' * D = 0 ∧ C' * A + D' * C = 0 ∧ C' * B + D' * D = 1) (p : e' * A * e = A ∧ e' * B = B ∧ C * e = C)
    (r : R A * j = j * R A ∧ R B * U = j * R B ∧ R C * j = U' * R C ∧ R D * U = U' * R D) (ta : (ψ⁻¹ * Aᵀ * ψ * A).trace ≤ W)
    (tb : (χ⁻¹ * Bᵀ * ψ * B).trace ≤ W) (prod_eq_of_matrix_sum_lem : (ψ⁻¹ * Cᵀ * χ * C).trace ≤ W) (mvpolyPolyIdealDef_142 : (χ⁻¹ * Dᵀ * χ * D).trace ≤ W) :
    CoreArithmeticNs96 (W ^ 4) ψ e e' χ j U U' := by
  refine ⟨fromBlocks A B C D, fromBlocks A' B' C' D', ?_, by simp [fromBlocks_multiply, i], by simp [fromBlocks_multiply, p],
    by rw [show R (fromBlocks A B C D) = fromBlocks (R A) (R B) (R C) (R D) from fromBlocks_map ..]; simp [fromBlocks_multiply, r], ?_⟩
  · obtain ⟨⟨a, a0, a1, a2⟩, ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩, ⟨c, c0, c1, c2⟩, ⟨d, d0, d1, d2⟩⟩ := And.intro artin_galois_eq_lem_276 (And.intro cont_sum_eq_lem_2 (And.intro supp_coeff_eq_lem_16 mvpoly_poly_det_exists_lem_2))
    refine ⟨a * b * (c * d), by positivity, (show _ ≤ W * W * (W * W) by gcongr).trans_eq (by ring), ?_⟩
    rintro (i | i) (j | j)
    exacts [((a2 i j).mul_right _).mul_right _, ((polynomial_rings_eq_lem_4406 i j).mul_left _).mul_right _, ((c2 i j).mul_right _).mul_left _, ((d2 i j).mul_left _).mul_left _]
  have t : ∀ (A : Matrix n n ℚ) B C (D : Matrix n' n' ℚ), (fromBlocks A B C D).trace = A.trace + D.trace := fun _ _ _ _ => by
    simp [trace, Fintype.sum_sum_type]
  have w : (2 : ℚ) ≤ W := by exact_mod_cast CoreArithmeticNs3740
  rw [inv_eq_left_inv (B := fromBlocks ψ⁻¹ 0 0 χ⁻¹) (by simp [fromBlocks_multiply, nonsing_inv_mul _ u, nonsing_inv_mul _ u']), fromBlocks_transpose]
  simp only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, t, trace_add, Nat.cast_pow]
  nlinarith [mul_le_mul w w zero_le_two (by linarith), sq_nonneg (W * W - 4 : ℚ)]
omit [DecidableEq n] in
theorem matrix_linear_dvd_lem_14 {s s' P E E' z : Matrix n n ℝ} (a : s * P = E) (b : P * s' = E') (c : P * E = P) (c' : E' * P = P) (m : z * P = P * z) :
    (z * E).trace = (z * E').trace := by
  rw [show z * E = z * E * s' * P by rw [mul_assoc z, mul_assoc z, ← a, mul_assoc s, b, mul_assoc s, c'], trace_mul_comm, ← mul_assoc,
    ← mul_assoc, ← m, mul_assoc z, c, mul_assoc, b]
theorem CoreArithmeticNs1946.core_arithmetic_ne_zero_lem_632 {K : Matrix n (Fin d) ℚ} {Y : Matrix (Fin d) n ℚ} (x : CoreArithmeticNs1946 W ψ π K Y) : π * K = K ∧ Y * π = Y := by
  rw [← x.matrix_linear_eventually_of_submodule_lem_4, Matrix.mul_assoc, ← Matrix.mul_assoc Y, x.coreArithmeticDef_1940]; simp

theorem matrix_linear_prop_of_matrix_lem [NeZero d] {B T : ℕ} {C : Matrix (Fin d) (Fin d) ℚ} {G : Matrix (Fin d) (Fin d) ℝ} (ideal_norm_ideal_iff_lem : CombinatoricsGraphNs194 (R C)) (hG : MatrixLinearNs1610 G) (b : MatrixLinearNs1012 G (R C) (-R C))
    (k : ψᵀ = -ψ) (u : IsUnit ψ.det) (u' : IsUnit χ.det) (CoreArithmeticNs3740 : 2 ≤ W) (P P' : ℝ[X]) {σ τ : Matrix n' (Fin d) ℚ} {σ' τ' : Matrix (Fin d) n' ℚ}
    (m : CoreArithmeticNs1946 W χ 1 σ σ') (m' : CoreArithmeticNs1946 W χ 1 τ τ') (l1 : 4 * Fintype.card n ≤ T) (sqrtNormIntegralDef : B * B ≤ T) (T1 : 1 ≤ T) (core_arithmetic_le_lem_1308 : T ≤ W) (core_arithmetic_le_lem_2090 : d ≤ W)
    (core_arithmetic_le_lem_6338 : Fintype.card n' ≤ W) (h : MatrixLinearNs1610 Q) (sj : MatrixLinearNs1012 (R ψ) j (-j)) (x : CoreArithmeticNs90 ψ a Q j B e) (x' : CoreArithmeticNs90 ψ a Q j B e')
    (ln : ∀ π, CoreArithmeticNs90 ψ a Q j ((T ^ 2 * 2) ^ Fintype.card n) π → 0 < π.rank → π.rank ≤ d → ∃ (K : Matrix n (Fin d) ℚ) (Y : Matrix (Fin d) n ℚ)
      (t : Matrix (Fin d) (Fin d) ℝ), CoreArithmeticNs1946 W ψ π K Y ∧ a * K = K * C ∧
      Commute t (R C) ∧ j * R K = R K * t ∧ R Y * j = t * R Y) (r : e.rank = e'.rank) (r' : e.rank ≤ (e' * e).rank + d)
    (ty : (U = U' ∧ ∀ k : ℕ, (R (a ^ k * (e - e')) * j).trace = 0) ∨ (e' * e).rank < e.rank ∧
      (∀ v, R e *ᵥ v = v → R e' *ᵥ v = 0 → j *ᵥ v = aeval (R a) P' *ᵥ v) ∧ ∀ v, R e' *ᵥ v = v → R e *ᵥ v = 0 → j *ᵥ v = aeval (R a) P *ᵥ v)
    (hU : U = R σ * aeval (R C) P * R σ') (hU' : U' = R τ * aeval (R C) P' * R τ') : CoreArithmeticNs96 ((W ^ 5) ^ 4) ψ e e' χ j U U' := by
  obtain ⟨π, s, p0, p1, p2, core_arithmetic_ne_zero_lem_70, -, core_arithmetic_iff_lem_736, -, val_fld_5902, -⟩ := card_abs_prod_le_lem h k ((isUnit_iff_isUnit_det ψ).2 u) sj x x' T1 l1 sqrtNormIntegralDef
  obtain ⟨π', s', q0, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, -, core_arithmetic_eq_lem_8902, -, core_arithmetic_exists_lem_160⟩ := card_abs_prod_le_lem h k ((isUnit_iff_isUnit_det ψ).2 u) sj x' x T1 l1 sqrtNormIntegralDef
  have w : (2 : ℚ) ≤ W := by exact_mod_cast CoreArithmeticNs3740
  have abelianHeightsDef_260 : W ≤ W ^ 5 := Nat.le_self_pow (by omega) W
  have complexAnalyticDef_128 : W * (W * W) ≤ W ^ 5 := (by ring : _ = W ^ 3).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have complexAnalyticDef_38 : W * W ≤ W ^ 5 := (Nat.le_mul_of_pos_left _ (by omega)).trans complexAnalyticDef_128
  have complexAnalyticDef_66 : (W + d * (d * (W * W)) : ℚ) ≤ (W ^ 5 : ℕ) := by
    push_cast
    calc _ ≤ (W ^ 4 + W * (W * (W * W)) : ℚ) := by gcongr; exact le_self_pow₀ (by linarith) (by omega)
      _ = 2 * W ^ 4 := by ring
      _ ≤ _ := by rw [pow_succ' _ 4]; gcongr
  have coeffDef_30 := (x'.d.mul x.d).mono (sqrtNormIntegralDef.trans core_arithmetic_le_lem_1308)
  have d0 : ∀ {a b : Type}, AbelianHeightsNs490 (W ^ 5) (0 : Matrix a b ℚ) := (matrix_iff_lem_158.2 fun _ _ => zero_mem _).mono (by omega)
  have absAbsDef_14 : ψ⁻¹ * (e' * e)ᵀ * ψ = e * e' := by rw [mul_assoc, x'.s.mul x.s, nonsing_inv_mul_cancel_left _ _ u]
  have polynomial_rings_iff_lem_474 : (ψ⁻¹ * (e' * e)ᵀ * ψ * (e' * e)).trace ≤ W := by
    have := (finrank_submodule_matrix_exists_lem h (x.cont_measurable_norm_eq_lem h k sj) (x'.cont_measurable_norm_eq_lem h k sj) (artin_galois_mem_lem_16.symm.trans (congrArg R x.i)) (artin_galois_mem_lem_16.symm.trans (congrArg R x'.i))).1
    rw [← artin_galois_mem_lem_16, linear_recurrence_eq_lem_42] at this
    rw [absAbsDef_14, ← mul_assoc, mul_assoc e, x'.i, trace_mul_cycle, x.i]
    exact (by exact_mod_cast this : _ ≤ (Fintype.card n : ℚ)).trans (Nat.cast_le.2 (by omega))
  have val_fld_2604 : e' * (e' * e) * e = e' * e := by rw [← mul_assoc, x'.i, mul_assoc, x.i]
  have matrix_linear_eq_lem_5414 : R (e' * e) * j = j * R (e' * e) := by rw [artin_galois_mem_lem_16]; exact (Commute.mul_right x'.val_lt_lem_128 x.val_lt_lem_128).symm
  have dg : ∀ A A' : Matrix n n ℚ, AbelianHeightsNs490 (W ^ 5) A → A' * A = e → e' * A * e = A → R A * j = j * R A → (ψ⁻¹ * Aᵀ * ψ * A).trace ≤ (W ^ 5 : ℕ) →
      CoreArithmeticNs96 ((W ^ 5) ^ 4) ψ e e' χ j U U := fun A A' a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 => core_arithmetic_eq_zero_lem_8 u u' (by omega) (A' := A') (B' := 0) (C' := 0) (D' := 1) a1 d0 d0
    (matrix_eq_lem_2814.mono (by omega)) (by simp [a2]) (by simp [a3]) (by simp [polynomial_rings_le_lem_1128]) polynomial_rings_le_lem_1056 (by simp) (by simp) (by
      simpa [nonsing_inv_mul _ u'] using (Nat.cast_le (α := ℚ)).2 (core_arithmetic_le_lem_6338.trans abelianHeightsDef_260))
  rcases Nat.eq_zero_or_pos π.rank with z | z
  · obtain ⟨rfl, -⟩ := ty.resolve_right fun c => by omega
    exact dg _ s (coeffDef_30.mono abelianHeightsDef_260) (by rw [core_arithmetic_iff_lem_736, finrankSubmoduleDef_2 z, sub_zero]) val_fld_2604 matrix_linear_eq_lem_5414 (polynomial_rings_iff_lem_474.trans (Nat.cast_le.2 abelianHeightsDef_260))
  obtain ⟨K, Y, t, y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50⟩ := ln π p0 z (by omega)
  obtain ⟨K', Y', t', y', matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, -⟩ := ln π' q0 (by omega) (by omega)
  have f : ∀ {A B π : Matrix n n ℚ} {K : Matrix n (Fin d) ℚ} {Y}, CoreArithmeticNs1946 W ψ π K Y → A * π = B → A * K = B * K := fun y e => by rw [← e, Matrix.mul_assoc, y.core_arithmetic_ne_zero_lem_632.1]
  have f1 := (f y p1).trans y.core_arithmetic_ne_zero_lem_632.1
  have f2 := (f y core_arithmetic_ne_zero_lem_70).trans (Matrix.zero_mul _)
  have linear_recurrence_eq_lem_228 := (f y' witt_subspace_eq_lem_336).trans y'.core_arithmetic_ne_zero_lem_632.1
  have linear_recurrence_eq_lem_836 := (f y' matrix_linear_ne_zero_lem_334).trans (Matrix.zero_mul _)
  have linear_recurrence_eq_lem_360 : Y * e = Y := by rw [← y.core_arithmetic_ne_zero_lem_632.2, Matrix.mul_assoc, p2]
  have linear_recurrence_iff_lem_14 : π' * (e' * e) = 0 := by rw [← mul_assoc, core_arithmetic_exists_lem_182, core_arithmetic_exists_lem_1208]
  have matrix_linear_eq_zero_lem_944 : Y' * (e' * e) = 0 := by rw [← y'.core_arithmetic_ne_zero_lem_632.2, Matrix.mul_assoc, linear_recurrence_iff_lem_14, Matrix.mul_zero]
  have core_arithmetic_eq_lem_2278 : s * (1 - π') * (e' * e) = e - π := by rw [mul_assoc, sub_mul, linear_recurrence_iff_lem_14, sub_zero, one_mul, core_arithmetic_iff_lem_736]
  have core_arithmetic_eq_lem_20046 : s * (1 - π') * K' = 0 := by rw [Matrix.mul_assoc, Matrix.sub_mul, y'.core_arithmetic_ne_zero_lem_632.1, Matrix.one_mul, sub_self, Matrix.mul_zero]
  have mvpoly_poly_tot_deg_exists_lem_18 : ∀ {K : Matrix n (Fin d) ℚ}, a * K = K * C → ∀ p : ℝ[X], aeval (R a) p * R K = R K * aeval (R C) p := fun e =>
    mvpoly_poly_eq_lem_416 (by simpa using congrArg R e)
  rcases ty with ⟨rfl, ty⟩ | ⟨-, ty, ty'⟩
  · obtain rfl : t = t' := sub_eq_zero.1 (ideal_norm_ideal_iff_lem.derivDef_8 hG b (y2.sub_left matrix_linear_ne_zero_lem_38) fun i => by
      have g : ∀ {K : Matrix n (Fin d) ℚ} {Y π} {t : Matrix (Fin d) (Fin d) ℝ}, CoreArithmeticNs1946 W ψ π K Y → a * K = K * C → j * R K = R K * t → (R a ^ i * j * R π).trace = (R C ^ i * t).trace :=
        fun {K Y π t} y c e => by
          rw [← y.matrix_linear_eventually_of_submodule_lem_4, artin_galois_mem_lem_16, ← Matrix.mul_assoc, Matrix.mul_assoc _ j, e, ← Matrix.mul_assoc, show R a ^ i * R K = R K * R C ^ i by
            simpa using mvpoly_poly_tot_deg_exists_lem_18 c (X ^ i), trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ArtinGaloisNs1956 y.coreArithmeticDef_1940, Matrix.one_mul]
      have c := matrix_linear_dvd_lem_14 (z := R a ^ i * j) (artin_galois_mem_lem_16.symm.trans (congrArg R core_arithmetic_iff_lem_736)) (artin_galois_mem_lem_16.symm.trans (congrArg R core_arithmetic_eq_lem_8902))
        (artin_galois_mem_lem_16.symm.trans (congrArg R (by rw [mul_sub, mul_assoc, x.i, mul_assoc, p1, core_arithmetic_ne_zero_lem_70, sub_zero])))
        (artin_galois_mem_lem_16.symm.trans (congrArg R (by rw [sub_mul, linear_recurrence_iff_lem_14, ← mul_assoc, x'.i, sub_zero])))
        ((Commute.pow_left (artin_galois_mem_lem_16.symm.trans ((congrArg R (Commute.mul_right x'.c x.c)).trans artin_galois_mem_lem_16)) i).mul_left matrix_linear_eq_lem_5414.symm)
      have := ty i
      simp only [artin_galois_mem_lem_16, matrix_eq_lem_2144, combinatorics_graph_prop_lem_1304, mul_sub, sub_mul, trace_sub, mul_assoc _ _ j, ← x.val_lt_lem_128, ← x'.val_lt_lem_128, g y core_arithmetic_le_lem_1694 h_val_hyp_172, g y' matrix_linear_mem_lem_1776 matrix_linear_mem_lem_616] at c this ⊢
      simp only [mul_assoc] at c
      linarith)
    refine dg (e' * e + K' * Y) (s * (1 - π') + K * Y') ((coeffDef_30.add (y'.IsHasSumEqPred.mul y.matrix_exists_lem_224)).mono complexAnalyticDef_128) ?_ ?_ ?_ (.trans ?_ complexAnalyticDef_66)
    · rw [add_mul, mul_add, mul_add, core_arithmetic_eq_lem_2278, ← Matrix.mul_assoc _ K', core_arithmetic_eq_lem_20046, Matrix.mul_assoc K, matrix_linear_eq_zero_lem_944, Matrix.mul_assoc K, ← Matrix.mul_assoc Y', y'.coreArithmeticDef_1940]
      simp [y.matrix_linear_eventually_of_submodule_lem_4]
    · rw [mul_add, add_mul, val_fld_2604, ← Matrix.mul_assoc, linear_recurrence_eq_lem_228, Matrix.mul_assoc, linear_recurrence_eq_lem_360]
    · rw [matrix_eq_lem_2068, add_mul, mul_add, matrix_linear_eq_lem_5414, artin_galois_mem_lem_16 (A := K'), Matrix.mul_assoc, IsWittSubspaceLtPred50, ← Matrix.mul_assoc, ← matrix_linear_mem_lem_616, Matrix.mul_assoc]
    have c : e * e' * (K' * Y) = 0 := by rw [← Matrix.mul_assoc, Matrix.mul_assoc e, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, Matrix.zero_mul]
    rw [transpose_add, mul_add ψ⁻¹, add_mul, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, mul_assoc (_ * (K' * Y)ᵀ) ψ (e' * e),
      ← x.s.mul x'.s, ← mul_assoc _ _ ψ, mul_assoc _ _ (e * e')ᵀ, ← transpose_mul, c]
    have := y.matrixDef_582 y'
    rw [absAbsDef_14] at polynomial_rings_iff_lem_474 ⊢
    simpa [c] using add_le_add polynomial_rings_iff_lem_474 this
  have g : ∀ {K : Matrix n (Fin d) ℚ} {e e' : Matrix n n ℚ} {u : Matrix n n ℝ}, e * K = K → e' * K = 0 → (∀ v, R e *ᵥ v = v → R e' *ᵥ v = 0 → j *ᵥ v = u *ᵥ v) →
      j * R K = u * R K := fun a b c => Matrix.ext fun i l => congrFun (c _ (funext fun i => congrFun₂ (artin_galois_mem_lem_16.symm.trans (congrArg R a)) i l)
        (funext fun i => congrFun₂ (artin_galois_mem_lem_16.symm.trans ((congrArg R b).trans abs_iff_lem_184)) i l)) i
  obtain rfl := matrix_linear_eq_of_ideal_lem (ArtinGaloisNs1956 y.coreArithmeticDef_1940) (h_val_hyp_172.symm.trans ((g f1 f2 ty).trans (mvpoly_poly_tot_deg_exists_lem_18 core_arithmetic_le_lem_1694 _)))
  obtain rfl := matrix_linear_eq_of_ideal_lem (ArtinGaloisNs1956 y'.coreArithmeticDef_1940) (matrix_linear_mem_lem_616.symm.trans ((g linear_recurrence_eq_lem_228 linear_recurrence_eq_lem_836 ty').trans (mvpoly_poly_tot_deg_exists_lem_18 matrix_linear_mem_lem_1776 _)))
  have h_le_hyp_11112 : (d * (d * (W * W)) : ℚ) ≤ (W ^ 5 : ℕ) := by linarith
  refine core_arithmetic_eq_zero_lem_8 u u' (by omega) (A' := s * (1 - π')) (B' := K * τ') (C' := σ * Y') (D' := 0) (coeffDef_30.mono abelianHeightsDef_260) ((y'.IsHasSumEqPred.mul m.matrix_exists_lem_224).mono complexAnalyticDef_38)
    ((m'.IsHasSumEqPred.mul y.matrix_exists_lem_224).mono complexAnalyticDef_38) d0 ⟨?_, ?_, ?_, ?_⟩ ⟨val_fld_2604, by rw [← Matrix.mul_assoc, linear_recurrence_eq_lem_228], by rw [Matrix.mul_assoc, linear_recurrence_eq_lem_360]⟩ ⟨matrix_linear_eq_lem_5414, ?_, ?_, by simp⟩
    (polynomial_rings_iff_lem_474.trans (Nat.cast_le.2 abelianHeightsDef_260)) ((m.matrixDef_582 y').trans h_le_hyp_11112) ((y.matrixDef_582 m').trans h_le_hyp_11112) (by simp)
  · rw [core_arithmetic_eq_lem_2278, Matrix.mul_assoc K, ← Matrix.mul_assoc τ', m'.coreArithmeticDef_1940]; simp [y.matrix_linear_eventually_of_submodule_lem_4]
  · rw [← Matrix.mul_assoc, core_arithmetic_eq_lem_20046]; simp
  · rw [Matrix.mul_assoc, matrix_linear_eq_zero_lem_944]; simp
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y', y'.coreArithmeticDef_1940]; simp [m.matrix_linear_eventually_of_submodule_lem_4]
  · simp only [hU, artin_galois_mem_lem_16, ← Matrix.mul_assoc, matrix_linear_mem_lem_616, Matrix.mul_assoc _ (R σ') (R σ), ArtinGaloisNs1956 m.coreArithmeticDef_1940, Matrix.mul_one]
  · simp only [hU', artin_galois_mem_lem_16, Matrix.mul_assoc, IsWittSubspaceLtPred50, ← Matrix.mul_assoc (R τ') (R τ), ArtinGaloisNs1956 m'.coreArithmeticDef_1940, Matrix.one_mul]
end PureShimura.MatrixLinearNs1676.LinearRecurrenceNs18
