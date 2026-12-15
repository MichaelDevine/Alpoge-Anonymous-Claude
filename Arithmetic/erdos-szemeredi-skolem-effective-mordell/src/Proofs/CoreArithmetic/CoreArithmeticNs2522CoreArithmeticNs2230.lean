import Proofs.WittSubspace.CoreArithmeticNs2522AbelianHeightsNs520

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N M k m : ℕ} {F G G' : V ν → ℂ}

structure CoreArithmeticNs2230 (m : ℕ) (Ω : Matrix ν ν ℂ) (G : V ν → ℂ) : Prop where
  artin_galois_prop_lem_1672 : ComplexAnalyticNs154 Ω 1 G
  period : ∀ l, mvpoly_poly_eq_lem_4 1 ((m : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) G = G
  prop_fld_1674 : ∀ u, mvpoly_poly_eq_lem_4 1 (polynomial_rings_ne_zero_of_matrix_abs_lem (u, 0)) G = G

theorem core_arithmetic_eq_lem_1126 (l l' : (ν → ℤ) × (ν → ℤ)) (G : V ν → ℂ) :
    mvpoly_poly_eq_lem_4 1 (polynomial_rings_ne_zero_of_matrix_abs_lem l) (mvpoly_poly_eq_lem_4 1 (polynomial_rings_ne_zero_of_matrix_abs_lem l') G) = mvpoly_poly_eq_lem_4 1 (polynomial_rings_ne_zero_of_matrix_abs_lem l') (mvpoly_poly_eq_lem_4 1 (polynomial_rings_ne_zero_of_matrix_abs_lem l) G) := by
  rw [core_arithmetic_eq_of_matrix_lem_796, core_arithmetic_eq_of_matrix_lem_796, add_comm, matrix_linear_eq_zero_lem_214 (polynomial_rings_ne_zero_of_matrix_abs_lem l), matrix_linear_eq_lem_4696, complex_analytic_exists_lem_2 (l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1)]
  push_cast
  ring

theorem CoreArithmeticNs2230.core_arithmetic_eq_zero_lem_1010 [NeZero m] (hG : CoreArithmeticNs2230 m Ω G) (h : MatrixLinearNs1282 Ω) (hm : Even m) {b : MatrixLinearNs1568 ν m}
    (hb : P b G ≠ 0) : b.2 = 0 := by
  obtain ⟨c, hc⟩ := matrix_linear_eq_lem_6592 h hm hG.artin_galois_prop_lem_1672 hG.period b
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hb
  funext i
  have e : mvpoly_poly_eq_lem_4 1 (polynomial_rings_ne_zero_of_matrix_abs_lem (Pi.single i 1, 0)) (P b G) = P b G := by
    rw [P, sum_mem_lem_1646]
    exact Finset.sum_congr rfl fun c _ => by rw [S, sum_mem_lem_46, sum_mem_lem_46, core_arithmetic_eq_lem_1126, hG.prop_fld_1674]
  have e₁ := congrFun e w
  rw [hc] at hw e₁
  rw [mvpoly_poly_eq_lem_4, Pi.smul_apply, complex_analytic_eq_lem_326 h, smul_eq_mul, Pi.smul_apply, smul_eq_mul] at e₁
  have e₂ : ex ((1 : ℝ) * sym (polynomial_rings_ne_zero_of_matrix_abs_lem (Pi.single i 1, 0)) w) * ex (-(sym (polynomial_rings_ne_zero_of_matrix_abs_lem (Pi.single i 1, 0)) w : ℝ)) = 1 := by
    rw [← artin_galois_eq_lem_10166, Complex.ofReal_one, one_mul, add_neg_cancel, torus_fourier_ne_zero_lem]
  obtain ⟨z, hz⟩ := complex_analytic_eq_lem_458 (r := sym (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem (Pi.single i 1, 0))) (mul_right_cancel₀ hw (by
    simp only [dotProduct_zero, zpow_zero, one_mul, Pi.smul_apply, smul_eq_mul] at e₁ ⊢
    linear_combination e₁ - ex ((2 * sym (IsConvexMeasureExistsPred2 b) (polynomial_rings_ne_zero_of_matrix_abs_lem (Pi.single i 1, 0)) : ℝ) : ℂ) * c * mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) w * e₂))
  rw [complex_analytic_eq_lem_60] at hz
  simp only [sym, dotProduct_zero, dotProduct_single, mul_one, zero_sub, IsConvexMeasureExistsPred2] at hz
  have m₀ : (m : ℝ) ≠ 0 := NeZero.ne _
  have e₃ : ((b.2 i : ℕ) : ℝ) = m * -z := by
    field_simp at hz
    linear_combination -hz
  have e₄ : ((b.2 i : ℕ) : ℤ) = m * -z := by exact_mod_cast e₃
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e₄⟩) (b.2 i).2)

theorem CoreArithmeticNs2230.core_arithmetic_eq_zero_lem_4 (hG : CoreArithmeticNs2230 m Ω G) (hG' : CoreArithmeticNs2230 m Ω G') (h : MatrixLinearNs1282 Ω) (hm : Even m)
    (m₀ : m ≠ 0) (G₀ : G ≠ 0) (hz : ∀ u v : ν → ℤ, G (fun i => u i / m, fun i => v i) = 0) : G' 0 = 0 := by
  have := NeZero.mk m₀
  have m₁ : (m : ℝ) ≠ 0 := NeZero.ne _
  have card : (Fintype.card (MatrixLinearNs1568 ν m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((card_eq_zero_of_sum_lem (m := m) (F := G)).trans_ne (smul_ne_zero card G₀))
  obtain ⟨c, hc⟩ := matrix_linear_eq_lem_6592 h hm hG.artin_galois_prop_lem_1672 hG.period b
  have hP : ∀ u : ν → ℤ, P b G (fun i => u i / m, 0) = 0 := fun u => by
    rw [P, Finset.sum_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    have e : ((fun i => u i / m, 0) : V ν) + polynomial_rings_ne_zero_of_matrix_abs_lem (up d) =
        (fun i => (((u + (m : ℤ) • (up d).1) i : ℤ) : ℝ) / m, fun i => ((up d).2 i : ℝ)) := by
      ext i
      · simp only [polynomial_rings_ne_zero_of_matrix_abs_lem, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
      · simp [polynomial_rings_ne_zero_of_matrix_abs_lem]
    simp only [S, mvpoly_poly_eq_lem_4, Pi.smul_apply, e, hz, mul_zero, smul_zero]
  refine (smul_eq_zero.1 ((congrFun (card_eq_zero_of_sum_lem (m := m) (F := G')) 0).symm.trans ?_)).resolve_left card
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun b' _ => by_contra fun hb' => hb' ?_
  obtain ⟨c', hc'⟩ := matrix_linear_eq_lem_6592 h hm hG'.artin_galois_prop_lem_1672 hG'.period b'
  have e : ((fun i => ((up b').1 - (up b).1) i / m, 0) : V ν) + IsConvexMeasureExistsPred2 b = 0 + IsConvexMeasureExistsPred2 b' := by
    ext i
    · simp [IsConvexMeasureExistsPred2, up, sub_div]
    · simp [IsConvexMeasureExistsPred2, hG.core_arithmetic_eq_zero_lem_1010 h hm hb, hG'.core_arithmetic_eq_zero_lem_1010 h hm (Function.ne_iff.2 ⟨0, hb'⟩)]
  have e' := hP ((up b').1 - (up b).1)
  rw [hc] at hb e'
  rw [Pi.smul_apply, mvpoly_poly_eq_lem_4, e, smul_eq_zero_iff_right (left_ne_zero_of_smul hb), mul_eq_zero_iff_left (torus_fourier_ne_zero_lem_4 _)] at e'
  rw [hc', Pi.smul_apply, mvpoly_poly_eq_lem_4, e', mul_zero, smul_zero]

omit [DecidableEq ν] in
theorem AbelianHeightsNs520.core_arithmetic_eq_lem_5744 (hF : AbelianHeightsNs520 N Ω k F) (N₀ : N ≠ 0) (k₀ : k ≠ 0) :
    CoreArithmeticNs2230 (k * N ^ 2) ((k * N ^ 2 : ℂ) • Ω) fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) := by
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₁ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have key : ∀ (y : V ν) l, ((N : ℝ) • y.1, (k * N : ℝ)⁻¹ • y.2) = (N : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l →
      (mvpoly_poly_eq_lem_4 1 y fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2)) = fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) :=
    fun y l e => funext fun a => by
      rw [← congrFun (hF.period l) _, ← e]
      simp only [mvpoly_poly_eq_lem_4, sym, Prod.fst_add, Prod.snd_add, smul_add, Prod.mk_add_mk, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      push_cast
      congr 2
      field_simp
  obtain ⟨f, f₁, f₂⟩ := hF.artin_galois_prop_lem_1672
  refine ⟨⟨fun z => f ((k * N : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩,
    fun l => key _ (((k * N ^ 2 : ℕ) : ℤ) • l.1, l.2) ?_, fun u => key _ (u, 0) ?_⟩
  · have e : convex_measure_exists_lem_240 Ω ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) = (k * N : ℂ)⁻¹ • convex_measure_exists_lem_240 ((k * N ^ 2 : ℂ) • Ω) a := by
      simp only [convex_measure_exists_lem_240, matrix_linear_eq_lem_558, mulVec_smul, smul_mulVec, smul_add, smul_smul]
      push_cast
      congr 2
      field_simp
    simp only [f₂, e, matrix_linear_eq_lem_558, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · ext i
    · simp [polynomial_rings_ne_zero_of_matrix_abs_lem]
    · simp only [polynomial_rings_ne_zero_of_matrix_abs_lem, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
  · ext i <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]

theorem AbelianHeightsNs520.polynomial_rings_exists_of_mvpoly_poly_lem_20 (hF : AbelianHeightsNs520 N Ω k F) (h : MatrixLinearNs1282 Ω) (hN : Even N) (M₀ : M ≠ 0) (hM : N * k ∣ M)
    (F₀ : F ≠ 0) : ∃ l, F (core_arithmetic_eq_lem_118 M l) ≠ 0 := by
  obtain ⟨j, rfl⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have k₀ : k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have j₂ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have h' : MatrixLinearNs1282 ((k * N ^ 2 : ℂ) • Ω) := ⟨h.1.smul _, by
    convert h.2.smul (a := (k * N ^ 2 : ℝ)) (by positivity) using 1
    ext u v
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, ← Complex.im_ofReal_mul]
    push_cast
    rfl⟩
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 h hN N₀ 0)
  have hF' := (witt_subspace_eq_lem_2652 h hN b).pow k
  rw [mul_one] at hF'
  by_contra! hz
  have e := (hF.core_arithmetic_eq_lem_5744 N₀ k₀).core_arithmetic_eq_zero_lem_4 (hF'.core_arithmetic_eq_lem_5744 N₀ k₀) h'
    ((hN.pow_of_ne_zero two_ne_zero).mul_left _) (by positivity)
    (fun e => F₀ (funext fun a => by
      simpa only [smul_inv_smul₀ N₂, inv_smul_smul₀ (mul_ne_zero k₂ N₂), Pi.zero_apply] using
        congrFun e ((N : ℝ)⁻¹ • a.1, (k * N : ℝ) • a.2)))
    fun u v => (congrArg F (by
      ext i <;> simp only [core_arithmetic_eq_lem_118, polynomial_rings_ne_zero_of_matrix_abs_lem, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] <;> push_cast <;>
        field_simp)).trans (hz ((j : ℤ) • (u, v)))
  simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, Pi.pow_apply] at e
  exact pow_ne_zero k hb e

theorem AbelianHeightsNs520.core_arithmetic_exists_lem_790 (hF : AbelianHeightsNs520 N Ω k F) (h : MatrixLinearNs1282 Ω) (hN : Even N) (M₀ : M ≠ 0) {K : ℕ}
    (hM : N * K.factorial ∣ M) (hk : k ≤ K) (F₀ : F ≠ 0) : ∃ l, F (core_arithmetic_eq_lem_118 M l) ≠ 0 := by
  obtain rfl | k₀ := k.eq_zero_or_pos
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 h hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) 0)
    have hb' := witt_subspace_eq_lem_2652 h hN b
    exact ((hF.mul hb').polynomial_rings_exists_of_mvpoly_poly_lem_20 h hN M₀ ((mul_dvd_mul_left N (one_dvd _)).trans hM)
      (hF.artin_galois_prop_lem_1672.core_arithmetic_ne_zero_lem_12 h hb'.artin_galois_prop_lem_1672 F₀ (Function.ne_iff.2 ⟨0, hb⟩))).imp fun l => left_ne_zero_of_mul
  · exact hF.polynomial_rings_exists_of_mvpoly_poly_lem_20 h hN M₀ ((mul_dvd_mul_left N (Nat.dvd_factorial k₀ hk)).trans hM) F₀

end CoreArithmeticNs2522
