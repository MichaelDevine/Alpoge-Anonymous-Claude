import Proofs.LinearRecurrence.LinearRecurrenceNs18AbelianHeightsNs490
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.LinearRecurrenceNs18
open Matrix Finset Polynomial

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {T T' B d : ℕ} {a π ψ e e' : Matrix n n ℚ} {Q j : Matrix n n ℝ}
theorem finrank_submodule_matrix_exists_lem {p p' : Matrix n n ℝ} (h : MatrixLinearNs1610 Q) (s : MatrixLinearNs1012 Q p p) (s' : MatrixLinearNs1012 Q p' p') (i : p * p = p) (i' : p' * p' = p') :
    (p * p').trace ≤ Fintype.card n ∧ ((1 - p + p') * (1 - p + p')).trace ≤ 4 * Fintype.card n := by
  have a := (h.mvpoly_poly_lin_indep_le_lem (MatrixLinearNs1012.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 s)).1
  have b := (h.mvpoly_poly_lin_indep_le_lem (MatrixLinearNs1012.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 s')).1
  have c := (h.mvpoly_poly_lin_indep_le_lem (s.core_arithmetic_prop_lem_12 s')).1
  have d := (h.mvpoly_poly_lin_indep_le_lem ((MatrixLinearNs1012.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 s).core_arithmetic_prop_lem_12 s')).1
  have f := (h.mvpoly_poly_lin_indep_le_lem s).1
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, i, i', trace_sub, trace_add, trace_one, trace_mul_comm p' p] at *
  constructor <;> linarith
structure CoreArithmeticNs90 (ψ a : Matrix n n ℚ) (Q j : Matrix n n ℝ) (B : ℕ) (e : Matrix n n ℚ) : Prop where
  i : e * e = e
  s : MatrixLinearNs1012 ψ e e
  c : a * e = e * a
  d : AbelianHeightsNs490 B e
  val_lt_lem_128 : j * R e = R e * j
  combinatoricsGraphDef_306 : j ^ 2 * R e = -R e
  matrix_linear_exists_lem_1350 : Q * R e = R ψ * j * R e
theorem CoreArithmeticNs90.cont_measurable_norm_eq_lem (x : CoreArithmeticNs90 ψ a Q j B e) (h : MatrixLinearNs1610 Q) (k : ψᵀ = -ψ) (s : MatrixLinearNs1012 (R ψ) j (-j)) : MatrixLinearNs1012 Q (R e) (R e) := by
  have := congrArg transpose x.matrix_linear_exists_lem_1350
  rw [transpose_mul, h.1, transpose_mul, transpose_mul, ← linear_recurrence_eq_lem_688 (A := ψ), k, matrix_eq_zero_lem_28, mul_neg, s, mul_neg (R ψ), neg_neg, ← mul_assoc, x.s.R,
    mul_assoc, ← x.val_lt_lem_128, ← mul_assoc, ← x.matrix_linear_exists_lem_1350] at this
  exact this
theorem card_abs_prod_le_lem (h : MatrixLinearNs1610 Q) (k : ψᵀ = -ψ) (u : IsUnit ψ) (s : MatrixLinearNs1012 (R ψ) j (-j)) (x : CoreArithmeticNs90 ψ a Q j B e) (x' : CoreArithmeticNs90 ψ a Q j B e') (T1 : 1 ≤ T)
    (l : 4 * Fintype.card n ≤ T) (l' : B * B ≤ T) : ∃ π s, CoreArithmeticNs90 ψ a Q j ((T ^ 2 * 2) ^ Fintype.card n) π ∧ e * π = π ∧ π * e = π ∧ e' * π = 0 ∧
      π * e' = 0 ∧ s * (e' * e) = e - π ∧ e * e' * s = e - π ∧ π.rank + (e' * e).rank = e.rank ∧ π.rank + (e * e').rank = e.rank := by
  obtain ⟨q, q0, polynomialRingsDef_220, d⟩ := ((matrix_eq_lem_2814.add x.d.mvpoly_poly_eq_lem_14).add x'.d).matrix_eq_lem_1402
  rw [← sub_eq_add_neg] at d
  have i : R e * R e = R e := artin_galois_mem_lem_16.symm.trans (congrArg R x.i)
  have i' : R e' * R e' = R e' := artin_galois_mem_lem_16.symm.trans (congrArg R x'.i)
  have t := x.cont_measurable_norm_eq_lem h k s
  have t' := x'.cont_measurable_norm_eq_lem h k s
  obtain ⟨p, p1, p2⟩ := absDef_564 (T := T ^ 2) h (by simpa using ((MatrixLinearNs1012.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 t).add t').smul (q : ℝ)) d (one_le_pow₀ T1) (by
    have a : (q : ℝ) ≤ T := by exact_mod_cast polynomialRingsDef_220.trans (by rwa [one_mul])
    have b : (4 * Fintype.card n : ℝ) ≤ T * T := by exact_mod_cast l.trans (Nat.le_mul_self T)
    simp only [matrix_eq_lem_2270, matrix_eq_lem_2068, matrix_eq_lem_2144, combinatorics_graph_mem_lem_94, smul_mul_smul_comm, trace_smul, smul_eq_mul, Rat.cast_natCast]
    calc _ ≤ (q * q : ℝ) * (T * T) := by gcongr; exact (finrank_submodule_matrix_exists_lem h t t' i i').2.trans b
      _ ≤ T * T * (T * T) := by gcongr
      _ = _ := by push_cast; ring)
  have H1 := ((MatrixLinearNs1012.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 x.s).add x'.s).smul (q : ℚ)
  have H2 : Commute a ((q : ℚ) • (1 - e + e')) := (((Commute.one_right a).sub_right x.c).add_right x'.c).smul_right _
  have MatrixLinearNs1458 : Commute j (R ((q : ℚ) • (1 - e + e'))) := by
    simpa using (((Commute.one_right j).sub_right x.val_lt_lem_128).add_right x'.val_lt_lem_128).smul_right (q : ℝ)
  have ArtinGaloisNs2688 : (q : ℚ) • (1 - e + e') * e = (q : ℚ) • (e' * e) := by simp [add_mul, sub_mul, x.i]
  have PolynomialRingsNs1640 : e * (q : ℚ) • (1 - e + e') = (q : ℚ) • (e * e') := by simp [mul_add, mul_sub, x.i]
  have z : (1 - R e + R e') * R (1 - aeval ((q : ℚ) • (1 - e + e')) p * (q : ℚ) • (1 - e + e')) = 0 := by
    rw [smul_mul_assoc, smul_eq_zero_iff_right (by positivity)] at p1
    simpa only [matrix_eq_lem_2068, matrix_eq_lem_2144, combinatorics_graph_mem_lem_94, abs_iff_lem_184, artin_galois_mem_lem_16] using congrArg R p1
  generalize (q : ℚ) • (1 - e + e') = H at *
  have c : aeval H p * H = H * aeval H p := mvpoly_poly_eq_lem_416 rfl p
  have c2 : Commute a (aeval H p) := (mvpoly_poly_eq_lem_416 H2.symm p).symm
  have matrix_linear_eq_lem_12938 : Commute j (R (aeval H p)) := by rw [matrix_eq_lem_2138]; exact (mvpoly_poly_eq_lem_416 MatrixLinearNs1458.symm _).symm
  have s1 := MatrixLinearNs1012.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 ((H1.matrix_linear_eq_of_mvpoly_poly_lem_274 p).mul H1)
  rw [← c] at s1
  have combinatoricsGraphDef_634 := (Commute.one_right a).sub_right (c2.mul_right H2)
  have combinatoricsGraphDef_290 : Commute j (R (1 - aeval H p * H)) := by simpa using (Commute.one_right j).sub_right (matrix_linear_eq_lem_12938.mul_right MatrixLinearNs1458)
  have f1 : (q : ℚ) • aeval H p * (e' * e) = e - (1 - aeval H p * H) * e := by simp [sub_mul, mul_assoc, ArtinGaloisNs2688]
  have f2 : e * e' * (q : ℚ) • aeval H p = e - e * (1 - aeval H p * H) := by simp [mul_sub, c, ← mul_assoc, PolynomialRingsNs1640]
  have ii : (1 - aeval H p * H) * (1 - aeval H p * H) = 1 - aeval H p * H := by rw [sub_mul, mul_assoc, p1]; simp
  generalize 1 - aeval H p * H = π, (q : ℚ) • aeval H p = σ at *
  have i0 : (1 - R e) * (1 - R e) = 1 - R e := by simp [mul_sub, sub_mul, i]
  have e1 : e * π = π := matrix_linear_eq_lem_1200 (Eq.symm (by simpa [sub_mul, sub_eq_zero] using h.IsCoreArithmeticEqPred2 (MatrixLinearNs1012.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 t) t' i0 i' z))
  have e2 : e' * π = 0 := matrix_linear_eq_lem_1200 (by simpa using h.IsCoreArithmeticEqPred2 t' (MatrixLinearNs1012.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 t) i' i0 (add_comm _ (R e') ▸ z))
  have matrix_linear_eq_lem_9940 : π * e = π := u.mul_left_cancel ((Eq.symm (x.s.mul s1)).trans (e1.symm ▸ s1))
  have matrix_linear_eq_lem_662 : π * e' = 0 := u.mul_left_cancel ((Eq.symm (x'.s.mul s1)).trans (by simp [e2]))
  have r1 : R e * R π = R π := artin_galois_mem_lem_16.symm.trans (congrArg R e1)
  rw [matrix_linear_eq_lem_9940] at f1
  rw [e1] at f2
  have r : π.rank + (e - π).rank = e.rank := by
    have := artinGaloisDef_56 (π := e - π) (by simp [mul_sub, sub_mul, x.i, e1, matrix_linear_eq_lem_9940, ii])
    rw [trace_sub, artinGaloisDef_56 ii, artinGaloisDef_56 x.i, sub_eq_iff_eq_add'] at this
    exact_mod_cast this.symm
  refine ⟨π, σ, ⟨ii, s1, combinatoricsGraphDef_634, p2, combinatoricsGraphDef_290, by rw [← r1, ← mul_assoc, x.combinatoricsGraphDef_306, neg_mul], by rw [← r1, ← mul_assoc, x.matrix_linear_exists_lem_1350, mul_assoc]⟩, e1, matrix_linear_eq_lem_9940, e2, matrix_linear_eq_lem_662,
    f1, f2, r ▸ congrArg _ (le_antisymm ?_ (f1 ▸ rank_mul_le_right _ _)), r ▸ congrArg _ (le_antisymm ?_ (f2 ▸ rank_mul_le_left _ _))⟩
  · simpa [mul_sub, e2] using rank_mul_le_right e' (e - π)
  · simpa [sub_mul, matrix_linear_eq_lem_662] using rank_mul_le_left (e - π) e'

structure CoreArithmeticNs1946 (T : ℕ) (ψ π : Matrix n n ℚ) (K : Matrix n (Fin d) ℚ) (Y : Matrix (Fin d) n ℚ) : Prop where
  coreArithmeticDef_1940 : Y * K = 1
  matrix_linear_eventually_of_submodule_lem_4 : K * Y = π
  IsHasSumEqPred : AbelianHeightsNs490 T K
  matrix_exists_lem_224 : AbelianHeightsNs490 T Y
  g : ∀ i j, |(Kᵀ * ψ * K) i j| ≤ T
  g' : ∀ i j, |(Y * ψ⁻¹ * Yᵀ) i j| ≤ T
variable {K : Matrix n (Fin d) ℚ} {Y : Matrix (Fin d) n ℚ}
theorem CoreArithmeticNs1946.mono (x : CoreArithmeticNs1946 T ψ π K Y) (l : T ≤ T') : CoreArithmeticNs1946 T' ψ π K Y :=
  ⟨x.coreArithmeticDef_1940, x.matrix_linear_eventually_of_submodule_lem_4, x.IsHasSumEqPred.mono l, x.matrix_exists_lem_224.mono l, fun i j => (x.g i j).trans (Nat.cast_le.2 l), fun i j => (x.g' i j).trans (Nat.cast_le.2 l)⟩
theorem core_arithmetic_prop_of_abs_lem_30 (u : IsUnit ψ) (s : MatrixLinearNs1012 ψ π π) (coreArithmeticDef_1940 : Y * K = 1) (matrix_linear_eventually_of_submodule_lem_4 : K * Y = π) (h_eq_hyp_6418 : AbelianHeightsNs490 T ψ) (IsHasSumEqPred : AbelianHeightsNs490 T K) (g : ∀ i j, |(Kᵀ * ψ * K) i j| ≤ T)
    (f : d.factorial ≤ T) : CoreArithmeticNs1946 (T ^ (6 * d + 8)) ψ π K Y := by
  have T1 : 1 ≤ T := d.factorial_pos.trans_le f
  have l : T ≤ T * T * T := (Nat.le_mul_self T).trans (Nat.le_mul_of_pos_right _ T1)
  have a : Kᵀ * ψ * K * Y = Kᵀ * ψ := by
    rw [Matrix.mul_assoc, matrix_linear_eventually_of_submodule_lem_4, Matrix.mul_assoc, ← s, ← Matrix.mul_assoc, ← transpose_mul, ← matrix_linear_eventually_of_submodule_lem_4, Matrix.mul_assoc K, coreArithmeticDef_1940, Matrix.mul_one]
  have b : Kᵀ * ψ * K * (Y * ψ⁻¹ * Yᵀ) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det ψ).1 u), ← transpose_mul, coreArithmeticDef_1940, transpose_one]
  obtain ⟨c, c'⟩ := ((IsHasSumEqPred.submoduleDef_184.mul h_eq_hyp_6418).mul IsHasSumEqPred).core_arithmetic_eq_lem_90 b (fun i j => (g i j).trans (Nat.cast_le.2 l)) (by simpa using f.trans l)
  have e : (T * T * T) ^ (2 * Fintype.card (Fin d) + 2) * (T * T) = T ^ (6 * d + 8) := by rw [Fintype.card_fin]; ring
  have l' : T ≤ T ^ (6 * d + 8) := Nat.le_self_pow (by omega) T
  refine ⟨coreArithmeticDef_1940, matrix_linear_eventually_of_submodule_lem_4, IsHasSumEqPred.mono l', ?_, fun i j => (g i j).trans (Nat.cast_le.2 l'), fun i j => (c' i j).trans (Nat.cast_le.2
    (e ▸ Nat.le_mul_of_pos_right _ (mul_pos T1 T1)))⟩
  have := c.mul (IsHasSumEqPred.submoduleDef_184.mul h_eq_hyp_6418)
  rwa [← a, ← Matrix.mul_assoc, mul_eq_one_comm.1 b, Matrix.one_mul, e] at this
theorem CoreArithmeticNs1946.matrixDef_582 {ψ' π' : Matrix n' n' ℚ} {K' : Matrix n' (Fin d) ℚ} {Y'} (x : CoreArithmeticNs1946 T ψ π K Y) (x' : CoreArithmeticNs1946 T ψ' π' K' Y') :
    (ψ⁻¹ * (K' * Y)ᵀ * ψ' * (K' * Y)).trace ≤ d * (d * (T * T)) := by
  rw [← Matrix.mul_assoc, trace_mul_comm, show Y * (ψ⁻¹ * (K' * Y)ᵀ * ψ' * K') = Y * ψ⁻¹ * Yᵀ * (K'ᵀ * ψ' * K') by
    simp only [transpose_mul, Matrix.mul_assoc]]
  simp only [trace, diag_apply, mul_apply (M := Y * ψ⁻¹ * Yᵀ)]
  refine le_trans (sum_le_card_nsmul _ _ (d * (T * T) : ℚ) fun i _ => le_trans (sum_le_card_nsmul _ _ (T * T : ℚ) fun l _ =>
    (le_abs_self _).trans ?_) (by simp)) (by simp)
  rw [abs_mul]
  exact mul_le_mul (x.g' _ _) (x'.g _ _) (abs_nonneg _) T.cast_nonneg
theorem CoreArithmeticNs90.tensor_liouville_le_lem_2 (x : CoreArithmeticNs90 ψ a Q j B π) {K : Matrix n n' ℚ} {Y : Matrix n' n ℚ} (coreArithmeticDef_1940 : Y * K = 1) (matrix_linear_eventually_of_submodule_lem_4 : K * Y = π) :
    ∃ t : Matrix n' n' ℝ, t * t = -1 ∧ (R K)ᵀ * Q * R K = R (Kᵀ * ψ * K) * t ∧ j * R K = R K * t ∧ R Y * j = t * R Y := by
  obtain ⟨-, -, -, -, a, b, c⟩ := x
  replace coreArithmeticDef_1940 := congrArg R coreArithmeticDef_1940
  simp only [← matrix_linear_eventually_of_submodule_lem_4, artin_galois_mem_lem_16, combinatorics_graph_mem_lem_94, linear_recurrence_eq_lem_688] at *
  generalize R K = K, R Y = Y at *
  have k : K * Y * K = K := by rw [Matrix.mul_assoc, coreArithmeticDef_1940, Matrix.mul_one]
  have e : j * K = K * (Y * j * K) := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← a, Matrix.mul_assoc j, k]
  refine ⟨Y * j * K, ?_, ?_, e, ?_⟩
  · rw [Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc j, ← _root_.sq, ← k, ← Matrix.mul_assoc (j ^ 2), b, Matrix.neg_mul, k,
      Matrix.mul_neg, coreArithmeticDef_1940]
  · rw [Matrix.mul_assoc _ K, ← e, Matrix.mul_assoc, Matrix.mul_assoc, ← k, ← Matrix.mul_assoc Q, c, k, Matrix.mul_assoc, k, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, a, ← Matrix.mul_assoc, ← Matrix.mul_assoc, coreArithmeticDef_1940, Matrix.one_mul]
end PureShimura.MatrixLinearNs1676.LinearRecurrenceNs18
