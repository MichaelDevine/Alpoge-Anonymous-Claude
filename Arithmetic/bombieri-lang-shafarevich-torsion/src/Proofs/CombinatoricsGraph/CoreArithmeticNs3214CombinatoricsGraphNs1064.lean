import Proofs.ConvexMeasure.CoreArithmeticNs3214CoreArithmeticNs1920

noncomputable section
open Complex Polynomial
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace CombinatoricsGraphNs1000
section
variable {A : Type} [Ring A] [Algebra ℂ A] {x y z : A}
def CombinatoricsGraphNs1064 (x y : A) : Prop := x * y + y * x = 0
omit [Algebra ℂ A] in
theorem CombinatoricsGraphNs1064.symm (h : CombinatoricsGraphNs1064 x y) : CombinatoricsGraphNs1064 y x := (add_comm _ _).trans h
theorem CombinatoricsGraphNs1064.matrix_linear_mem_lem_244 (h : CombinatoricsGraphNs1064 x z) (k : CombinatoricsGraphNs1064 y z) (c d : ℂ) : CombinatoricsGraphNs1064 (c • (x + d • y)) z ∧ CombinatoricsGraphNs1064 (c • (x - d • y)) z := by
  unfold CombinatoricsGraphNs1064 at *
  constructor <;> simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, eq_neg_of_add_eq_zero_left h, eq_neg_of_add_eq_zero_left k] <;> module
omit [Algebra ℂ A] in
theorem CombinatoricsGraphNs1064.polynomialRingsDef_124 (h : CombinatoricsGraphNs1064 x z) (k : CombinatoricsGraphNs1064 y z) : Commute (x * y) z := by
  rw [Commute, SemiconjBy, mul_assoc, eq_neg_of_add_eq_zero_left k, mul_neg, ← mul_assoc, eq_neg_of_add_eq_zero_left h, neg_mul, neg_neg, mul_assoc]
theorem CombinatoricsGraphNs1064.cont_measurable_norm_eq_lem (h : CombinatoricsGraphNs1064 x x) : x * x = 0 := (smul_eq_zero_iff_right (two_ne_zero (α := ℂ))).1 ((two_smul ℂ _).trans h)
end
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} {u : V} {v : ℕ → ℂ}
theorem CombinatoricsGraphNs1064.MatrixLinearNs98 {x y : V →L[ℂ] V} (h : CombinatoricsGraphNs1064 x y) (u : V) : x (y u) = -y (x u) := eq_neg_of_add_eq_zero_left (DFunLike.congr_fun h u)
theorem polynomial_rings_exists_lem_12 {T : V →L[ℂ] V} {μ : ℂ} (h : T u = μ • u) (p : ℂ[X]) : aeval T p u = p.eval μ • u := by
  induction p using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q a b => simp [a, b, add_smul]
  | monomial k a e => rw [pow_succ, ← mul_assoc, map_mul, aeval_X, mul_apply_eq_comp, h, map_smul, e, eval_mul (q := X), eval_X, smul_smul, mul_comm]
theorem polynomial_rings_exists_lem (core_arithmetic_eq_lem_15176 : ∀ j, v j = n - 2 * j) {T : V →L[ℂ] V} {k : ℕ} (l : k ≤ n) (h : T u = v k • u) : aeval T (Lagrange.basis (Finset.range (n + 1)) v k) u = u := by
  rw [polynomial_rings_exists_lem_12 h, Lagrange.eval_basis_self (fun a _ b _ e => by simpa [core_arithmetic_eq_lem_15176] using e) (Finset.mem_range_succ_iff.2 l), one_smul]
theorem matrix_linear_exists_lem_22 {P : Fin n → V →L[ℂ] V} (i : ∀ j, P j * P j = P j) (c : ∀ j k, Commute (P j) (P k)) {F : V →L[ℂ] V} (h : ∀ u, (∀ j, P j u = u ∨ P j u = 0) → F u = 0) : F = 0 := by
  have a : ∀ (s : Finset (Fin n)) u, (∀ j ∉ s, P j u = u ∨ P j u = 0) → F u = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun u q => h u fun j => q j (by simp)
    | insert a s _ ih =>
      intro u q
      have e : ∀ j, P j (P a u) = P a (P j u) := fun j => DFunLike.congr_fun (c j a) u
      have f : P a (P a u) = P a u := DFunLike.congr_fun (i a) u
      rw [← add_sub_cancel (P a u) u, map_add, ih, ih, add_zero] <;> intro j m <;> rcases eq_or_ne j a with rfl | t
      · simp [f]
      · rcases q j (by simp [m, t]) with w | w <;> simp [e, w]
      · simp [f]
      · rcases q j (by simp [m, t]) with w | w <;> simp [e, w]
  exact ContinuousLinearMap.ext fun u => a Finset.univ u (by simp)
theorem matrix_linear_le_lem_378 (core_arithmetic_eq_lem_15176 : ∀ j, v j = n - 2 * j) {c d : Fin n → V →L[ℂ] V} (cc : ∀ j k, CombinatoricsGraphNs1064 (c j) (c k)) (mvpoly_poly_det_exists_lem_2 : ∀ j k, CombinatoricsGraphNs1064 (d j) (d k)) (cd : ∀ j k, j ≠ k → CombinatoricsGraphNs1064 (c j) (d k)) (one : ∀ j, c j * d j + d j * c j = 1)
    {T : V →L[ℂ] V} (hT : ∀ u, T u = (n : ℂ) • u - (2 : ℂ) • ∑ j, c j (d j u)) :
    aeval T (Lagrange.nodal (Finset.range (n + 1)) v) = 0 ∧ ∀ u, aeval T (Lagrange.basis (Finset.range (n + 1)) v 0) u = u ↔ ∀ j, d j u = 0 := by
  classical
  have e : ∀ j, d j * (c j * d j) = d j := fun j => by rw [← mul_assoc, eq_sub_of_add_eq' (one j), sub_mul, one_mul, mul_assoc, (mvpoly_poly_det_exists_lem_2 j j).cont_measurable_norm_eq_lem, mul_zero, sub_zero]
  have k := fun F => matrix_linear_exists_lem_22 (F := F) (P := fun j => c j * d j) (fun j => by rw [mul_assoc, e]) fun j k => (eq_or_ne j k).elim (fun e => e ▸ .refl _) fun t =>
    ((cc j k).polynomialRingsDef_124 (cd k j t.symm).symm).mul_right ((cd j k t).polynomialRingsDef_124 (mvpoly_poly_det_exists_lem_2 j k))
  have g : ∀ u, (∀ j, c j (d j u) = u ∨ c j (d j u) = 0) → ∃ m ≤ n, T u = v m • u ∧ (m = 0 → ∀ j, d j u = 0) := fun u q =>
    ⟨(Finset.univ.filter fun j => c j (d j u) ≠ 0).card, (Finset.card_filter_le _ _).trans (by simp), by
      rw [hT, ← Finset.sum_filter_ne_zero, Finset.sum_congr rfl fun j m => (q j).resolve_right (Finset.mem_filter.1 m).2, Finset.sum_const, core_arithmetic_eq_lem_15176, sub_smul, mul_smul,
        Nat.cast_smul_eq_nsmul ℂ (Finset.card _)], fun z j => (DFunLike.congr_fun (e j) u).symm.trans (by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, not_not.1 (Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 z) (Finset.mem_univ j)), map_zero])⟩
  refine ⟨k _ fun u q => ?_, fun u => ⟨fun h j => ?_, fun h => polynomial_rings_exists_lem core_arithmetic_eq_lem_15176 n.zero_le (by simp [hT, h, core_arithmetic_eq_lem_15176])⟩⟩
  · obtain ⟨m, l, a, -⟩ := g u q
    rw [polynomial_rings_exists_lem_12 a, Lagrange.eval_nodal_at_node (Finset.mem_range_succ_iff.2 l), zero_smul]
  rw [← h]
  refine DFunLike.congr_fun (k (d j * aeval T (Lagrange.basis (Finset.range (n + 1)) v 0)) fun u q => ?_) u
  obtain ⟨m, l, a, b⟩ := g u q
  rw [mul_apply_eq_comp, polynomial_rings_exists_lem_12 a, map_smul]
  rcases eq_or_ne 0 m with z | z
  · rw [b z.symm, smul_zero]
  · rw [Lagrange.eval_basis_of_ne z (Finset.mem_range_succ_iff.2 l), zero_smul]
theorem wt {T Y : V →L[ℂ] V} {c : ℂ} (h : T * Y - Y * T = c • Y) (u : V) : T (Y u) = Y (T u) + c • Y u := eq_add_of_sub_eq' (DFunLike.congr_fun h u)
theorem matrix_linear_eq_of_mvpoly_poly_lem {Y : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} (h : ∀ k, Y (Pi.single k 1) = 0 ∧ Y (I • Pi.single k 1) = 0) : Y = 0 := ContinuousLinearMap.ext fun w => by
  have e : w = ∑ k, ((w k).re • (Pi.single k 1 : (Fin n → ℂ)) + (w k).im • I • (Pi.single k 1 : (Fin n → ℂ))) := funext fun j => by simp [Pi.single_apply, Finset.sum_add_distrib]
  rw [e]
  simp only [map_sum, map_add, map_smul, h, smul_zero, add_zero, Finset.sum_const_zero, zero_apply]
end CombinatoricsGraphNs1000
theorem CombinatoricsGraphNs1000.combinatorics_graph_eq_lem_1464 {n : ℕ} (Y : E n →L[ℝ] E n) (w : E n) : norm_sum_le_lem Y (I • w) = -I • norm_sum_le_lem Y w := by
  ext j
  simp [norm_sum_le_lem, MatrixLinearNs1444, smul_smul]
  linear_combination (2⁻¹ * Y (I • w) j) * I_mul_I
open CombinatoricsGraphNs1000

theorem combinatorics_graph_eq_lem_2234 : TensorLiouvilleStruct28 → IsSumEqZeroPred20 → IsConvexMeasureIffPred20 := by
  intro pl dl n V _ _ _ G
  obtain ⟨d1, d2, -, -, -, matrix_eq_zero_lem_198, h_eq_hyp_9174, -, h_step_hyp_29284, h_eq_hyp_6890, h_dvd_hyp_244, polynomial_rings_eq_lem_5398, h_step_hyp_6212⟩ := dl n V G
  have ii : ∀ w w', CombinatoricsGraphNs1064 (G.core_arithmetic_iff_lem_206 w) (G.core_arithmetic_iff_lem_206 w') ∧ CombinatoricsGraphNs1064 (G.convexMeasureDef_82 w) (G.core_arithmetic_iff_lem_206 w') ∧ CombinatoricsGraphNs1064 (G.convexMeasureDef_82 w) (G.convexMeasureDef_82 w') := fun w w' =>
    have p := fun X => CombinatoricsGraphNs1064.matrix_linear_mem_lem_244 (G.ii w' X) (G.ii (I • w') X) (1 / 2) I
    ⟨(CombinatoricsGraphNs1064.matrix_linear_mem_lem_244 (p w).2.symm (p _).2.symm _ _).2, (CombinatoricsGraphNs1064.matrix_linear_mem_lem_244 (p w).2.symm (p _).2.symm _ _).1, (CombinatoricsGraphNs1064.matrix_linear_mem_lem_244 (p w).1.symm (p _).1.symm _ _).1⟩
  have matrix_linear_eq_lem_2192 : ∀ j w, G.a j * G.core_arithmetic_iff_lem_206 w + G.core_arithmetic_iff_lem_206 w * G.a j = w j • 1 := fun j w => (d1 _ w).1.trans (congrArg (· • 1) (by
    show 1 / 2 * (w j - I * (I * w j)) = w j
    linear_combination (-1 / 2 * w j) * I_mul_I))
  have matrix_det_ne_zero_of_lin_indep_lem_4 : ∀ j k, G.b j * G.b' k + G.b' k * G.b j = (Pi.single k 1 : E n) j • 1 := fun j k => (d1 _ _).2.1.trans (congrArg (· • 1) (by
    by_cases e : j = k <;> simp [val_lt_lem_128, mvpoly_poly_tot_deg_le_lem_236, e]
    norm_num))
  have matrixLinearDef_184 : ∀ j k, CombinatoricsGraphNs1064 (G.a j) (G.b' k) := fun j k => (d1 _ _).2.1.trans (by
    by_cases e : j = k <;> simp [mvpoly_poly_tot_deg_le_lem_236, e])
  have a1 : ∀ j, G.a' j * G.a j + G.a j * G.a' j = 1 := fun j => (add_comm _ _).trans ((matrix_linear_eq_lem_2192 j _).trans (by simp))
  have t2 : ∀ u, (G.N + G.h) u = (n : ℂ) • u - (2 : ℂ) • ∑ j, G.a' j (G.a j u) := fun u => by
    simp [ConvexMeasureNs1070.N, ConvexMeasureNs1070.h, eq_sub_of_add_eq' (a1 _), Finset.sum_add_distrib, Nat.cast_smul_eq_nsmul, two_smul]
    abel
  obtain ⟨g1, coreArithmeticDef_2204⟩ := matrix_linear_le_lem_378 (v := coreArithmeticDef_22 n) (fun _ => rfl) (c := G.b) (d := G.b') (T := G.N - G.h) (fun _ _ => G.complexAnalyticDef_42 _ _) (fun _ _ => (ii _ _).2.2) (fun j k t => (matrix_det_ne_zero_of_lin_indep_lem_4 j k).trans (by simp [t]))
    (fun j => (matrix_det_ne_zero_of_lin_indep_lem_4 j j).trans (by simp)) fun u => by
      simp [ConvexMeasureNs1070.N, ConvexMeasureNs1070.h, Finset.sum_add_distrib, Nat.cast_smul_eq_nsmul, two_smul]
      abel
  obtain ⟨g2, artin_galois_eq_lem_10278⟩ := matrix_linear_le_lem_378 (v := coreArithmeticDef_22 n) (fun _ => rfl) (c := G.a') (d := G.a) (fun _ _ => (ii _ _).1) (fun _ _ => G.complexAnalyticDef_42 _ _) (fun j k t => CombinatoricsGraphNs1064.symm ((matrix_linear_eq_lem_2192 k _).trans (by simp [t.symm]))) a1 t2
  have core_arithmetic_eq_lem_856 : G.q G.top G.top = 1 := G.convex_measure_eq_lem_2000
  have artin_galois_eq_lem_4184 : ∀ w j, G.a j (G.core_arithmetic_iff_lem_206 w G.top) = w j • G.top := fun w j => by simpa [(h_dvd_hyp_244 j).1] using DFunLike.congr_fun (matrix_linear_eq_lem_2192 j w) G.top
  refine ⟨g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, fun u h p => ?_, fun w j => ⟨artin_galois_eq_lem_4184 w j, ((ii _ w).2.1.MatrixLinearNs98 _).trans (by rw [show G.convexMeasureDef_82 _ G.top = 0 from (h_dvd_hyp_244 j).2, map_zero, neg_zero])⟩, fun Y => ?_, fun g w => ?_⟩
  · obtain ⟨-, -, -, matrix_linear_le_lem_512, -, -, -, core_arithmetic_le_lem_5828, -⟩ := (pl _ n _).2.2.1 g2
    have s : (G.N + G.h) (card_abs_prod_le_lem n 1 (G.N + G.h) u) = coreArithmeticDef_22 n 1 • card_abs_prod_le_lem n 1 (G.N + G.h) u := DFunLike.congr_fun (matrix_linear_le_lem_512 1) u
    rw [p, t2, coreArithmeticDef_22, sub_smul, Nat.cast_one, mul_one, sub_right_inj, smul_right_inj two_ne_zero] at s
    rw [(d1 0 _).2.2.2, sum_apply]
    refine s.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    have w : ConvexMeasureNs1494 (G.N + G.h) (G.a j) 2 := by
      rw [ConvexMeasureNs1494, add_mul, mul_add, add_sub_add_comm, (h_eq_hyp_9174 j).1, (h_eq_hyp_9174 j).2.2.2.2.1, ← add_smul, one_add_one_eq_two]
    have f : G.a j (card_abs_prod_le_lem n 1 (G.N + G.h) u) = card_abs_prod_le_lem n 0 (G.N + G.h) (G.a j u) := DFunLike.congr_fun ((core_arithmetic_le_lem_5828 _ w).2.1 0) u
    rw [p] at f
    obtain ⟨c, e⟩ := polynomial_rings_eq_lem_5398 (G.a j u) fun k => ⟨(artin_galois_eq_lem_10278 _).1 f.symm k, by rw [(matrixLinearDef_184 j k).symm.MatrixLinearNs98, h, map_zero, neg_zero]⟩
    simp [e, core_arithmetic_eq_lem_856]
  · have k : G.sumDef_80 Y G.top = ∑ j, G.e (mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem Y) (G.a' j G.top) := sum_apply _ _ _
    have core_arithmetic_eq_lem_15206 : ∀ ξ, ConvexMeasureNs1494 G.h (G.e ξ) 1 := fun ξ => by
      rw [ConvexMeasureNs1494, matrix_eq_zero_lem_198, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_sub_sub_cancel_right, d2, one_smul, ContinuousLinearMap.comp_id]
    have h0 : G.h (G.sumDef_80 Y G.top) = 0 := by
      rw [k, map_sum]
      exact Finset.sum_eq_zero fun j _ => by simp [wt (core_arithmetic_eq_lem_15206 _), wt (h_eq_hyp_9174 j).2.2.2.2.2.2.1, h_eq_hyp_6890]
    have n1 : G.N (G.sumDef_80 Y G.top) = coreArithmeticDef_22 n 1 • G.sumDef_80 Y G.top := by rw [wt (h_step_hyp_6212 Y).1, h_step_hyp_29284, map_smul, ← add_smul, coreArithmeticDef_22, Nat.cast_one, mul_one, sub_eq_add_neg]
    refine and_assoc.1 ⟨?_, fun z => matrix_linear_eq_of_mvpoly_poly_lem fun l => ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | n0
      · simp [k]
      · exact ⟨polynomial_rings_exists_lem (v := coreArithmeticDef_22 n) (fun _ => rfl) n0 (by simp [h0, n1]), polynomial_rings_exists_lem (v := coreArithmeticDef_22 n) (fun _ => rfl) n0 (by simp [h0, n1])⟩
    suffices e : norm_sum_le_lem Y (Pi.single l 1) = 0 from ⟨e, by rw [combinatorics_graph_eq_lem_1464, e, smul_zero]⟩
    ext j
    have e : G.e (mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem Y) G.top = 0 := by
      have := congrArg (G.a j) (k.symm.trans z)
      simpa [CombinatoricsGraphNs1064.MatrixLinearNs98 (x := G.a j) (G.complexAnalyticDef_42 _ _), ConvexMeasureNs1070.a', artin_galois_eq_lem_4184, Pi.single_apply, apply_ite (G.e _)] using this
    have f := congrArg (G.q G.top) (DFunLike.congr_fun (d1 (mvpoly_poly_tot_deg_le_lem_236 j ∘L norm_sum_le_lem Y) (Pi.single l 1)).2.1 G.top)
    rw [add_apply, mul_apply_eq_comp, mul_apply_eq_comp, e, show G.convexMeasureDef_82 _ G.top = 0 from (h_dvd_hyp_244 l).2] at f
    simp only [map_zero, add_zero, smul_apply, one_apply_eq_self, map_smul, core_arithmetic_eq_lem_856, smul_eq_mul, mul_one, ContinuousLinearMap.comp_apply, combinatorics_graph_eq_lem_1464] at f
    replace f : 0 = 1 / 2 * (norm_sum_le_lem Y (Pi.single l 1) j + I * (-I * norm_sum_le_lem Y (Pi.single l 1) j)) := f
    show norm_sum_le_lem Y (Pi.single l 1) j = 0
    linear_combination -f + (1 / 2 * norm_sum_le_lem Y (Pi.single l 1) j) * I_mul_I
  have e : ∀ j k, G.a j (G.b k (G.core_arithmetic_iff_lem_206 w G.top)) = -(w j • G.b k G.top) := fun j k => by rw [CombinatoricsGraphNs1064.MatrixLinearNs98 (x := G.a j) (y := G.b k) (G.complexAnalyticDef_42 _ _), artin_galois_eq_lem_4184, map_smul]
  simp only [ConvexMeasureNs1070.L, smul_apply, sum_apply, mul_apply_eq_comp, e, smul_neg, Finset.sum_neg_distrib, neg_smul,
    Finset.sum_smul, smul_smul, mul_comm (w _)]
  rw [Finset.sum_comm]
end ProjectiveVarieties.CoreArithmeticNs3214
