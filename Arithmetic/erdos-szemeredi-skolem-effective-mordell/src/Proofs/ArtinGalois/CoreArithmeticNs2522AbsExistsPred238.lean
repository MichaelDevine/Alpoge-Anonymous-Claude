import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticSum
import Proofs.ComplexAnalytic.CoreArithmeticNs2522AnalyticEqDiff

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix Complex Topology

def IsAbsExistsPred238 : Prop := ∀ g M, M ≠ 0 → 2 ∣ M →
  (∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (WittSubspaceNs800 g M L)) ∧ (g ≠ 0 → Set.Infinite
    {u | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : WittSubspaceNs800 g M L), ∃ b b', u = z.i (z.y b / z.y b')})

def det_eq_lem_278 (s t : Fin 2) : MatrixLinearNs1568 Unit 2 := (fun _ => s, fun _ => t)

noncomputable def matrixDef_832 (s t : Fin 2) (τ : ℂ) : ℂ := CoreArithmeticNs1748 (diagonal fun _ : Unit => τ) (IsConvexMeasureExistsPred2 (det_eq_lem_278 s t))

variable {τ : ℂ}

theorem artin_galois_eq_of_matrix_lem_26 {Ω : Matrix Unit Unit ℂ} (h : MatrixLinearNs1282 Ω) (x : V Unit) :
    core_arithmetic_nonempty_lem 2 Ω (-x) (det_eq_lem_278 1 1) = -core_arithmetic_nonempty_lem 2 Ω x (det_eq_lem_278 1 1) := by
  have e : x + IsConvexMeasureExistsPred2 (det_eq_lem_278 1 1) = -(-x + IsConvexMeasureExistsPred2 (det_eq_lem_278 1 1)) + polynomial_rings_ne_zero_of_matrix_abs_lem (1, 1) := by ext <;> simp [det_eq_lem_278, IsConvexMeasureExistsPred2, polynomial_rings_ne_zero_of_matrix_abs_lem] <;> ring
  rw [witt_subspace_ne_zero_lem_248 h, witt_subspace_ne_zero_lem_248 h, mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, e, complex_analytic_eq_lem_492 h, complex_analytic_eq_lem_968, ← artin_galois_ne_zero_lem_124, ← artin_galois_eq_lem_10166, ← mul_assoc, ← artin_galois_eq_lem_10166,
    ← neg_mul, ← neg_one_mul (ex _), ← zpow_one (-1 : ℂ), ← artin_galois_ne_zero_lem_124, ← artin_galois_eq_lem_10166, complex_analytic_exists_lem_2 (-1)]
  simp [sym, det_eq_lem_278, IsConvexMeasureExistsPred2, polynomial_rings_ne_zero_of_matrix_abs_lem, dotProduct]
  ring

theorem artin_galois_eq_zero_lem_288 (h : 0 < τ.im) : matrixDef_832 1 1 τ = 0 ∧ matrixDef_832 0 0 τ ^ 4 = matrixDef_832 1 0 τ ^ 4 + matrixDef_832 0 1 τ ^ 4 := by
  have h₁ := polynomial_rings_eq_lem_6646 (ν := Unit) h
  have e : matrixDef_832 1 1 τ = 0 := by
    have := artin_galois_eq_of_matrix_lem_26 h₁ 0
    rw [neg_zero, witt_subspace_ne_zero_lem_248 h₁, mvpoly_poly_eq_lem_4, zero_add, CharZero.eq_neg_self_iff, mul_eq_zero_iff_left (torus_fourier_ne_zero_lem_4 _)] at this
    exact this
  obtain ⟨c, -, hc⟩ := core_arithmetic_prop_of_card_sum_lem h₁
  have e₁ := hc (det_eq_lem_278 1 1)
  rw [← ((Equiv.funUnique Unit (Fin 2)).prodCongr (Equiv.funUnique Unit (Fin 2))).symm.sum_comp,
    Fintype.sum_prod_type] at e₁
  change c _ * matrixDef_832 1 1 τ = ∑ s, ∑ t, ex (-2 * sym (IsConvexMeasureExistsPred2 (det_eq_lem_278 1 1)) (polynomial_rings_ne_zero_of_matrix_abs_lem (up (det_eq_lem_278 s t)))) *
    (ex ((up (det_eq_lem_278 s t)).1 ⬝ᵥ (up (det_eq_lem_278 s t)).2 : ℤ) * matrixDef_832 s t τ ^ 4) at e₁
  have p : ex 1 = -1 := by simpa using artin_galois_ne_zero_lem_124 1
  have m : ex (-1) = -1 := by simpa using artin_galois_ne_zero_lem_124 (-1)
  simp [e, sym, det_eq_lem_278, IsConvexMeasureExistsPred2, polynomial_rings_ne_zero_of_matrix_abs_lem, up, dotProduct, torus_fourier_ne_zero_lem, p, m] at e₁
  exact ⟨e, by linear_combination -e₁⟩

theorem artin_galois_eq_of_sum_lem_8 (s : Fin 2) : matrixDef_832 s 0 τ = ∑' l : Unit → ℤ, ex ((l () + (s : ℕ) / 2) ^ 2 * τ) := by
  rw [matrixDef_832, ← matrix_linear_eq_lem_10374 (isSymm_diagonal _), mvpoly_poly_ideal_eq_zero_lem_10]
  refine tsum_congr fun l => ?_
  rw [Option.elim, one_mul]
  congr 1
  simp [det_eq_lem_278, IsConvexMeasureExistsPred2, artinGaloisDef_132, dotProduct, mulVec]
  ring

theorem artin_galois_ne_zero_lem_686 (s : Fin 2) : matrixDef_832 s 0 (τ + 2) = ex ((s : ℕ) ^ 2 / 2) * matrixDef_832 s 0 τ := by
  rw [artin_galois_eq_of_sum_lem_8, artin_galois_eq_of_sum_lem_8, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← artin_galois_eq_lem_10166]
  exact complex_analytic_exists_lem_2 (l () ^ 2 + l () * (s : ℕ)) (by push_cast; ring)

theorem artin_galois_ne_zero_lem_322 (s : Fin 2) : matrixDef_832 s 0 I ≠ 0 := by
  have h := norm_eq_lem_54 (polynomial_rings_eq_lem_6646 (ν := Unit) (τ := I) (by simp)).2 (IsConvexMeasureExistsPred2 (det_eq_lem_278 s 0)) none
  simp only [Option.elim, one_mul, exp_norm_eq_lem_48] at h
  refine ne_of_eq_of_ne ?_ (ofReal_ne_zero.2 (h.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne')
  rw [artin_galois_eq_of_sum_lem_8, ofReal_tsum]
  refine tsum_congr fun l => ?_
  rw [ex, ofReal_exp]
  congr 1
  simp [det_eq_lem_278, IsConvexMeasureExistsPred2, dotProduct, mulVec]
  linear_combination Real.pi * (l () + (s : ℕ) / 2) ^ 2 * I_sq

theorem analytic_abs_lt_lem_6 (s t : Fin 2) : AnalyticOnNhd ℂ (matrixDef_832 s t) {τ | 0 < τ.im} := by
  have := analytic_eq_of_diff_on_diff_lem_8 (W := fun τ : ℂ => diagonal fun _ : Unit => τ) (isOpen_lt continuous_const continuous_im)
    (fun _ _ => differentiableOn_id) (fun _ h => (polynomial_rings_eq_lem_6646 h).2) (IsConvexMeasureExistsPred2 (det_eq_lem_278 s t)) none
  simp only [matrix_linear_eq_lem_10374 (isSymm_diagonal _)] at this
  exact this

theorem abs_lt_lem_264 : (fun τ => matrixDef_832 1 0 τ / matrixDef_832 0 0 τ) '' {τ | 0 < τ.im} ∈ 𝓝 (matrixDef_832 1 0 I / matrixDef_832 0 0 I) := by
  have m : I ∈ {τ : ℂ | 0 < τ.im} := by simp
  have a := analytic_abs_lt_lem_6
  have n := artin_galois_ne_zero_lem_322
  refine ((a 1 0 I m).fun_div (a 0 0 I m) (n 0)).eventually_constant_or_nhds_le_map_nhds.resolve_left (fun e => ?_)
    (Filter.image_mem_map ((isOpen_lt continuous_const continuous_im).mem_nhds m))
  have e₁ := (a 1 0).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_const (v := matrixDef_832 1 0 I / matrixDef_832 0 0 I)).mul (a 0 0)) (convex_halfSpace_im_gt 0).isPreconnected m
    (by
      filter_upwards [e, (a 0 0 I m).continuousAt.eventually_ne (n 0)] with τ h h₀
      rw [← h, div_mul_cancel₀ _ h₀]) (show I + 2 ∈ _ by simp)
  simp only [artin_galois_ne_zero_lem_686] at e₁
  obtain ⟨k, hk⟩ := complex_analytic_eq_lem_458 (r := 1 / 4) (mul_right_cancel₀ (n 1) (by
    convert e₁ using 1
    · norm_num
    · simp [torus_fourier_ne_zero_lem, n 0]))
  have : (1 : ℝ) = 4 * k := by linarith
  have : (1 : ℤ) = 4 * k := by exact_mod_cast this
  omega

theorem abs_eq_lem_1194 : Dense {u : ℂ | IsAlgebraic ℚ u} := by
  have i : IsAlgebraic ℚ I := .of_pow two_pos (I_sq ▸ isAlgebraic_one.neg)
  refine (equivRealProdCLM.symm.surjective.denseRange.comp
    ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap Rat.denseRange_cast) equivRealProdCLM.symm.continuous).mono ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simpa [equivRealProdCLM_symm_apply] using (isAlgebraic_ratCast ℚ a).add ((isAlgebraic_ratCast ℚ b).mul i)

theorem ArtinGaloisStruct292 (h : 0 < τ.im) (alg : IsAlgebraic ℚ (matrixDef_832 1 0 τ / matrixDef_832 0 0 τ))
    (ne : (matrixDef_832 1 0 τ / matrixDef_832 0 0 τ) ^ 5 ≠ matrixDef_832 1 0 τ / matrixDef_832 0 0 τ) (g : ℕ) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : WittSubspaceNs800 g M L), z.Ω = diagonal fun _ => τ := by
  have h₁ := polynomial_rings_eq_lem_6646 (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := artin_galois_eq_zero_lem_288 h
  obtain ⟨n₁, n₀⟩ : matrixDef_832 1 0 τ ≠ 0 ∧ matrixDef_832 0 0 τ ≠ 0 := div_ne_zero_iff.1 fun e => ne (by simp [e])
  have e₃ : (matrixDef_832 0 1 τ / matrixDef_832 0 0 τ) ^ 4 = 1 - (matrixDef_832 1 0 τ / matrixDef_832 0 0 τ) ^ 4 := by
    field_simp
    linear_combination -e₂
  have all : ∀ s t, IsAlgebraic ℚ (matrixDef_832 s t τ / matrixDef_832 0 0 τ) ∧ (matrixDef_832 s t τ = 0 → det_eq_lem_278 s t = det_eq_lem_278 1 1) := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨⟨div_self n₀ ▸ isAlgebraic_one, (absurd · n₀)⟩,
      .of_pow (n := 4) (by norm_num) (e₃ ▸ isAlgebraic_one.sub (alg.pow 4)), fun e => (ne (by
        rw [e] at e₃
        linear_combination matrixDef_832 1 0 τ / matrixDef_832 0 0 τ * e₃)).elim⟩,
      ⟨alg, (absurd · n₁)⟩, by simpa [e₁] using isAlgebraic_zero, fun _ => trivial⟩
  have one := core_arithmetic_prop_lem_1910 h₁ n₀ (fun d => (all (d.1 ()) (d.2 ())).1)
    (fun b e => (show b = det_eq_lem_278 1 1 from (all (b.1 ()) (b.2 ())).2 e) ▸ artin_galois_eq_of_matrix_lem_26 h₁) M₀ hM
  obtain ⟨c, c₀, hc⟩ := prod_eq_lem_236 (ν := Fin g) h
  let y := fun b : MatrixLinearNs1568 (Fin g) M => ∏ i, matrixMatrixDef_44 M (diagonal fun _ => τ) (fun _ : Unit => b.1 i, fun _ => b.2 i) / matrixDef_832 0 0 τ
  let L := IntermediateField.adjoin ℚ (insert (ex (1 / M ^ 2)) (Set.range y))
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | ⟨b, rfl⟩)
    · simpa using (matrix_linear_eq_lem_9814 (1 / M ^ (2 : ℕ))).isIntegral
    · exact IsIntegral.prod _ fun i _ => (one _).isIntegral)
  refine ⟨L, inferInstance, {}, ⟨_, algebraMap L ℂ, fun b => ⟨y b, IntermediateField.subset_adjoin _ _ (by simp)⟩,
    polynomial_rings_eq_lem_6646 h, ⟨⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩, rfl⟩,
    c * ∏ _ : Fin g, matrixDef_832 0 0 τ, mul_ne_zero c₀ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀), funext fun b => ?_⟩, rfl⟩
  change _ = _ * y b
  rw [matrixMatrixDef_44, hc, mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ n₀).symm)

theorem artin_galois_exists_lem_716 {S : Set ℂ} (hS : S.Finite) : ∃ τ, 0 < τ.im ∧ matrixDef_832 0 0 τ ≠ 0 ∧
    matrixDef_832 1 0 τ / matrixDef_832 0 0 τ ∉ S ∧ ∀ g M, M ≠ 0 → 2 ∣ M →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : WittSubspaceNs800 g M L), z.Ω = diagonal fun _ => τ := by
  have schemes_curves_prop_lem_1272 : {u : ℂ | u ^ 5 = u}.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot (p := .X ^ 5 - .X) fun e => ?_).subset fun u hu => by simpa [sub_eq_zero]
    simpa [Polynomial.coeff_X] using congrArg (·.coeff 5) e
  obtain ⟨_, ⟨⟨alg, ne⟩, hS⟩, τ, h, rfl⟩ :=
    ((abs_eq_lem_1194.sdiff_finite schemes_curves_prop_lem_1272).sdiff_finite hS).inter_nhds_nonempty abs_lt_lem_264
  exact ⟨τ, h, fun e => ne (by simp [e]), hS, fun g _ => ArtinGaloisStruct292 h alg ne g⟩

theorem artin_galois_eq_lem_2828 : IsAbsExistsPred238 := by
  intro g M M₀ hM
  refine ⟨?_, fun g₀ hS => ?_⟩
  · obtain ⟨_, -, -, -, key⟩ := artin_galois_exists_lem_716 Set.finite_empty
    obtain ⟨L, _, _, z, -⟩ := key g M M₀ hM
    exact ⟨L, _, ‹_›, ⟨z⟩⟩
  obtain ⟨τ, h, n₀, hS, key⟩ := artin_galois_exists_lem_716 hS
  obtain ⟨L, _, _, z, hz⟩ := key g M M₀ hM
  obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero g₀
  obtain ⟨j, rfl⟩ := hM
  have := NeZero.mk M₀
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  obtain ⟨κ, inf_place_fld_8, hκ⟩ := z.core_arithmetic_prop_of_matrix_lem_110
  obtain ⟨c, c₀, hc⟩ := prod_eq_lem_236 (ν := Fin (g + 1)) h
  have e : ∀ s : Fin 2, κ * z.i (z.y (Fin.cons ⟨s * j, by fin_cases s <;> simp <;> omega⟩ 0, 0)) =
      c * (matrixDef_832 s 0 τ * ∏ _ : Fin g, matrixDef_832 0 0 τ) := fun s => by
    refine (congrFun hκ _).symm.trans ?_
    rw [hz, matrixMatrixDef_44, hc, Fin.prod_univ_succ]
    simp [matrixDef_832, IsConvexMeasureExistsPred2, det_eq_lem_278, mul_div_mul_right _ _ j₀]
  have e' := congrArg₂ (· / ·) (e 1) (e 0)
  simp only [mul_div_mul_left _ _ inf_place_fld_8, mul_div_mul_left _ _ c₀, ← map_div₀] at e'
  rw [mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀)] at e'
  exact hS ⟨L, _, ‹_›, z, _, _, e'.symm⟩

end CoreArithmeticNs2522
