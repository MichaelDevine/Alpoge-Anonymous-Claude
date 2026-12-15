import Proofs.AbelianHeights.CoreArithmeticNs2522DerivEqMvpoly

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix

theorem core_arithmetic_prop_of_sum_lem_98 {ι α : Type} [Finite ι] [Fintype α] {y : ι → ℂ}
    (h : ∀ i, ∃ (c : α → ℂ) (r : α → ι), (∀ a, IsAlgebraic ℚ (c a)) ∧ y i ^ 4 = ∑ a,
      c a * y (r a)) (i : ι) :
    IsAlgebraic ℚ (y i) := by
  by_contra hi
  obtain ⟨W, hW, hy⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure ℚ ℂ).toSubring) (x := y i) fun h => hi (IsIntegral.isAlgebraic h)
  have := Nonempty.intro i
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => W.valuation (y j)
  have lt : 1 < W.valuation (y j) := (not_le.1 (mt (W.valuation_le_one_iff _).1 hy)).trans_le (hj i)
  obtain ⟨c, r, hc, e⟩ := h j
  have le : W.valuation (y j ^ 4) ≤ W.valuation (y j) := by
    rw [e]
    refine Valuation.map_sum_le _ fun a _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 (hW (hc a).isIntegral))).trans
      (hj _)
  rw [map_pow] at le
  exact le.not_gt (by simpa using pow_lt_pow_right₀ lt (show 1 < 4 by norm_num))

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ}

theorem core_arithmetic_prop_of_card_sum_lem (h : ComplexAnalyticNs12 Ω) : ∃ c : CoreArithmeticStruct10 ν 2 → ℂ,
    (∀ x, Fintype.card (CoreArithmeticStruct10 ν 2) * matrixDef_518 Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b,
      c b * core_arithmetic_nonempty_lem 2 Ω x b) ∧
      ∀ b, c b * matrixDef_518 Ω (matrixDef_680 b) = ∑ d : CoreArithmeticStruct10 ν 2,
        wittSubspaceDef_304 (-2 * wittSubspaceDef_82 (matrixDef_680 b) (wittSubspaceDef_170 (coreArithmeticDef_2590 d))) *
          (wittSubspaceDef_304 ((coreArithmeticDef_2590 d).1 ⬝ᵥ (coreArithmeticDef_2590 d).2 : ℤ) * matrixDef_518 Ω
          (matrixDef_680 d) ^ 4) := by
  have artin_galois_prop_lem_1672 : ComplexAnalyticNs112 Ω 1 fun x => matrixDef_518 Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using complex_analytic_eq_lem_34 h (a := 0)
      (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using core_arithmetic_eq_lem_20392 (m := 2) h even_two artin_galois_prop_lem_1672 fun l => funext fun x => by
    rw [complex_analytic_prop_lem_48, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero,
      one_smul, complex_analytic_eq_lem_534 h, ← core_arithmetic_eq_lem_17550,
      ← matrix_linear_eq_lem_13108, mul_pow, ← mul_assoc, ← zpow_natCast (wittSubspaceDef_304 _), ← matrix_exists_lem_98, ← matrix_linear_eq_lem_13108,
      core_arithmetic_eq_lem_5658 (t := 0) (2 * (l.1 ⬝ᵥ l.2)), matrix_linear_ne_zero_lem_794, one_mul]
    rw [core_arithmetic_eq_lem_12668, core_arithmetic_eq_lem_21946]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b => ?_⟩
  · exact (congrFun (card_eq_of_sum_lem_8 (m := 2) (F := fun x => matrixDef_518 Ω ((1 / 2 : ℝ) • x) ^ 4))
      x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ =>
        witt_subspace_eq_lem_3402 h x b ▸ congrFun (hc b) x))
  · simpa [IsSubmoduleIffPred22, coreArithmeticDef_124, complex_analytic_prop_lem_48, complex_analytic_eq_zero_lem_40, matrix_linear_ne_zero_lem_794,
      core_arithmetic_eq_lem_22874] using (congrFun (hc b) 0).symm

theorem core_arithmetic_prop_lem_1910 (h : ComplexAnalyticNs12 Ω) {κ : ℂ} (inf_place_fld_8 : κ ≠ 0) (alg : ∀ d : CoreArithmeticStruct10 ν 2,
    IsAlgebraic ℚ (matrixDef_518 Ω (matrixDef_680 d) / κ))
    (odd : ∀ b : CoreArithmeticStruct10 ν 2, matrixDef_518 Ω (matrixDef_680 b) = 0 → ∀ x,
      core_arithmetic_nonempty_lem 2 Ω (-x) b = -core_arithmetic_nonempty_lem 2 Ω x b) {M : ℕ} (M₀ : M ≠ 0) (hM : 2 ∣ M)
    (r : CoreArithmeticStruct10 ν M) : IsAlgebraic ℚ (matrixMatrixDef_44 M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := core_arithmetic_prop_of_card_sum_lem h
  have card : (Fintype.card (CoreArithmeticStruct10 ν 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let c' := fun b => c b * matrixDef_518 Ω (matrixDef_680 b) / κ ^ 4 /
    (matrixDef_518 Ω (matrixDef_680 b) / κ) / ((2 * Fintype.card (CoreArithmeticStruct10 ν 2) : ℕ) : ℂ)
  have matrix_linear_eq_lem_9748 : ∀ b (n : ℤ), IsAlgebraic ℚ (c' b * wittSubspaceDef_304 (1 / M ^ 2) ^ n) := fun b n => by
    refine ((IsAlgebraic.mul ?_ (alg b).inv).mul (isAlgebraic_natCast _).inv).mul ?_
    · rw [hc', Finset.sum_div]
      refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun d _ => ?_
      rw [mul_div_assoc, mul_div_assoc, ← div_pow]
      exact IsAlgebraic.mul (by
        simpa using core_arithmetic_prop_lem_2220 (core_arithmetic_prop_lem_3350 b)
          (core_arithmetic_prop_lem_2208 (coreArithmeticDef_2590 d)) (-2))
        (IsAlgebraic.mul (by
          simpa using core_arithmetic_eq_lem_13028 ((coreArithmeticDef_2590 d).1 ⬝ᵥ (coreArithmeticDef_2590 d).2 : ℤ))
            ((alg d).pow 4))
    · rw [← matrix_exists_lem_98]
      simpa using core_arithmetic_eq_lem_13028 (n * (1 / M ^ (2 : ℕ)))
  refine core_arithmetic_prop_of_sum_lem_98 (α := CoreArithmeticStruct10 ν 2 ⊕ CoreArithmeticStruct10 ν 2) (y := fun r =>
    matrixMatrixDef_44 M Ω r / κ) (fun r => ?_) r
  choose n₁ r₁ h₁ using abelian_heights_exists_of_matrix_lem h M₀ hM ((2 : ℤ) • coreArithmeticDef_2590 r)
  choose n₂ r₂ h₂ using abelian_heights_exists_of_matrix_lem h M₀ hM ((-2 : ℤ) • coreArithmeticDef_2590 r)
  rw [core_arithmetic_eq_lem_118, core_arithmetic_eq_zero_lem_986, smul_comm, ← core_arithmetic_eq_lem_22874] at h₁ h₂
  rw [Int.cast_neg, neg_smul] at h₂
  have e₁ := hc (((2 : ℤ) : ℝ) • matrixDef_680 r)
  have e₂ := hc (-(((2 : ℤ) : ℝ) • matrixDef_680 r))
  rw [smul_neg, complex_analytic_eq_lem_130] at e₂
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁ e₂
  refine ⟨Sum.elim (fun b => c' b * wittSubspaceDef_304 (1 / M ^ 2) ^ n₁ b) fun b =>
    c' b * wittSubspaceDef_304 (1 / M ^ 2) ^ n₂ b, Sum.elim r₁ r₂,
    fun a => a.rec (fun b => matrix_linear_eq_lem_9748 b _) fun b => matrix_linear_eq_lem_9748 b _, ?_⟩
  have e : (matrixMatrixDef_44 M Ω r / κ) ^ 4 = (Fintype.card (CoreArithmeticStruct10 ν 2) * matrixDef_518 Ω
    (matrixDef_680 r) ^ 4 + Fintype.card (CoreArithmeticStruct10 ν 2) * matrixDef_518 Ω
    (matrixDef_680 r) ^ 4) /
      (κ ^ 4 * (2 * Fintype.card (CoreArithmeticStruct10 ν 2))) := by
    rw [matrixMatrixDef_44]
    field_simp
    ring
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [e, congrArg₂ (· + ·) e₁ e₂, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : matrixDef_518 Ω (matrixDef_680 b) = 0
  · rw [odd b hb]
    simp [c', hb]
  · simp only [c', h₁, h₂]
    push_cast
    field_simp

omit [Fintype ν] in
theorem polynomial_rings_eq_lem_6646 [Finite ν] {τ : ℂ} (h : 0 < τ.im) :
    ComplexAnalyticNs12 (diagonal fun _ : ν => τ) :=
  ⟨isSymm_diagonal _, by
    rw [diagonal_map Complex.zero_im]
    exact posDef_diagonal_iff.2 fun _ => h⟩

theorem prod_eq_lem_236 {τ : ℂ} (h : 0 < τ.im) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a : MatrixStruct42 ν, matrixDef_518 (diagonal fun _ => τ) a =
    c * ∏ i, matrixDef_518 (diagonal fun _ : Unit => τ) (fun _ => a.1 i, fun _ => a.2 i) := by
  have h₁ := polynomial_rings_eq_lem_6646 (ν := Unit) h
  have h₂ := polynomial_rings_eq_lem_6646 (ν := ν) h
  let T : ν → MatrixStruct42 ν →ₗ[ℝ] MatrixStruct42 Unit := fun i =>
    { toFun a := (fun _ => a.1 i, fun _ => a.2 i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hs : ∀ a b, ∑ i, wittSubspaceDef_82 (T i a) (T i b) = wittSubspaceDef_82 a b :=
    fun a b => by simp [T, wittSubspaceDef_82, dotProduct]
  obtain ⟨c, hc⟩ :=
    h₂.complex_analytic_eq_lem_884 (ComplexAnalyticNs112.sum_prod_mem_of_mvpoly_poly_lem h₂ (k := 1) (fun _ => h₁) (fun _ =>
    h₁.complex_analytic_prop_lem_72) T
    (fun i => of fun _ => Pi.single i 1) (fun i a => by
      ext; simp [T, matrixDef_640, matrixDef_856, mulVec])
    (by simpa using hs)) fun l => funext fun a => by
      have e : ∀ i, T i (wittSubspaceDef_170 l) = wittSubspaceDef_170 (fun _ => l.1 i, fun _ => l.2 i) :=
        fun i => rfl
      simp only [complex_analytic_prop_lem_48, map_add, e, complex_analytic_eq_lem_534 h₁, ← core_arithmetic_eq_lem_17550,
        ← matrix_linear_eq_lem_13108, Finset.prod_mul_distrib, ← sum_prod_mem_lem_238,
        ← mul_assoc, Pi.smul_apply, smul_eq_mul, ← hs (wittSubspaceDef_170 l)]
      congr 2
      simp [Finset.sum_add_distrib, dotProduct]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h₁.complex_analytic_ne_zero_lem_10
  have c₀ : c ≠ 0 :=
    left_ne_zero_of_mul ((congrFun hc (fun _ => x.1 (), fun _ => x.2 ())).symm.trans_ne
    (Finset.prod_ne_zero_iff.2 fun _ _ => hx))
  exact ⟨c⁻¹, inv_ne_zero c₀, fun a => (eq_inv_mul_iff_mul_eq₀ c₀).2 (congrFun hc a).symm⟩

end CoreArithmeticNs2522

end

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix Complex Topology

def IsAbsExistsPred238 : Prop := ∀ g M, M ≠ 0 → 2 ∣ M →
  (∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (WittSubspaceNs800 g M L)) ∧
    (g ≠ 0 → Set.Infinite
    {u | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : WittSubspaceNs800 g M L), ∃ b b',
      u = z.i (z.y b / z.y b')})

def det_eq_lem_278 (s t : Fin 2) : CoreArithmeticStruct10 Unit 2 := (fun _ => s, fun _ => t)

noncomputable def matrixDef_832 (s t : Fin 2) (τ : ℂ) : ℂ :=
  matrixDef_518 (diagonal fun _ : Unit => τ) (matrixDef_680 (det_eq_lem_278 s t))

variable {τ : ℂ}

theorem artin_galois_eq_of_matrix_lem_26 {Ω : Matrix Unit Unit ℂ} (h : ComplexAnalyticNs12 Ω) (x : MatrixStruct42 Unit) :
    core_arithmetic_nonempty_lem 2 Ω (-x) (det_eq_lem_278 1 1) = -core_arithmetic_nonempty_lem 2 Ω x (det_eq_lem_278 1 1) := by
  have e : x + matrixDef_680 (det_eq_lem_278 1 1) = -(-x + matrixDef_680 (det_eq_lem_278 1 1)) + wittSubspaceDef_170
    (1, 1) := by ext <;> simp [det_eq_lem_278, matrixDef_680, wittSubspaceDef_170] <;> ring
  rw [witt_subspace_eq_lem_3402 h, witt_subspace_eq_lem_3402 h, complex_analytic_prop_lem_48, complex_analytic_prop_lem_48, e,
    complex_analytic_eq_lem_534 h, complex_analytic_eq_lem_130, ← core_arithmetic_eq_lem_17550, ← matrix_linear_eq_lem_13108, ← mul_assoc,
    ← matrix_linear_eq_lem_13108,
    ← neg_mul, ← neg_one_mul (wittSubspaceDef_304 _), ← zpow_one (-1 : ℂ), ← core_arithmetic_eq_lem_17550,
      ← matrix_linear_eq_lem_13108, core_arithmetic_eq_lem_5658 (-1)]
  simp [wittSubspaceDef_82, det_eq_lem_278, matrixDef_680, wittSubspaceDef_170, dotProduct]
  ring

theorem artin_galois_eq_zero_lem_288 (h : 0 < τ.im) :
    matrixDef_832 1 1 τ = 0 ∧ matrixDef_832 0 0 τ ^ 4 = matrixDef_832 1 0 τ ^ 4 + matrixDef_832 0 1 τ ^ 4 := by
  have h₁ := polynomial_rings_eq_lem_6646 (ν := Unit) h
  have e : matrixDef_832 1 1 τ = 0 := by
    have := artin_galois_eq_of_matrix_lem_26 h₁ 0
    rw [neg_zero, witt_subspace_eq_lem_3402 h₁, complex_analytic_prop_lem_48, zero_add, CharZero.eq_neg_self_iff,
      mul_eq_zero_iff_left (matrix_linear_ne_zero_lem_250 _)] at this
    exact this
  obtain ⟨c, -, hc⟩ := core_arithmetic_prop_of_card_sum_lem h₁
  have e₁ := hc (det_eq_lem_278 1 1)
  rw [← ((Equiv.funUnique Unit (Fin 2)).prodCongr (Equiv.funUnique Unit (Fin 2))).symm.sum_comp,
    Fintype.sum_prod_type] at e₁
  change c _ * matrixDef_832 1 1 τ = ∑ s, ∑ t,
    wittSubspaceDef_304 (-2 * wittSubspaceDef_82 (matrixDef_680 (det_eq_lem_278 1 1))
    (wittSubspaceDef_170 (coreArithmeticDef_2590 (det_eq_lem_278 s t)))) *
    (wittSubspaceDef_304 ((coreArithmeticDef_2590 (det_eq_lem_278 s t)).1 ⬝ᵥ (coreArithmeticDef_2590 (det_eq_lem_278 s t)).2 : ℤ) * matrixDef_832 s t
      τ ^ 4) at e₁
  have p : wittSubspaceDef_304 1 = -1 := by simpa using core_arithmetic_eq_lem_17550 1
  have m : wittSubspaceDef_304 (-1) = -1 := by simpa using core_arithmetic_eq_lem_17550 (-1)
  simp [e, wittSubspaceDef_82, det_eq_lem_278, matrixDef_680, wittSubspaceDef_170, coreArithmeticDef_2590, dotProduct,
    matrix_linear_ne_zero_lem_794, p, m] at e₁
  exact ⟨e, by linear_combination -e₁⟩

private theorem artin_galois_eq_of_sum_lem_8 (s : Fin 2) : matrixDef_832 s 0 τ = ∑' l :
    Unit → ℤ, wittSubspaceDef_304 ((l () + (s : ℕ) / 2) ^ 2 * τ) := by
  rw [matrixDef_832, ← witt_subspace_eq_lem_2744 (isSymm_diagonal _), matrixSumMatrixDef_26]
  refine tsum_congr fun l => ?_
  rw [Option.elim, one_mul]
  congr 1
  simp [det_eq_lem_278, matrixDef_680, matrixDef_856, dotProduct, mulVec]
  ring

private theorem artin_galois_ne_zero_lem_686 (s : Fin 2) :
    matrixDef_832 s 0 (τ + 2) = wittSubspaceDef_304 ((s : ℕ) ^ 2 / 2) * matrixDef_832 s 0 τ := by
  rw [artin_galois_eq_of_sum_lem_8, artin_galois_eq_of_sum_lem_8, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [← matrix_linear_eq_lem_13108]
  exact core_arithmetic_eq_lem_5658 (l () ^ 2 + l () * (s : ℕ)) (by push_cast; ring)

private theorem artin_galois_ne_zero_lem_322 (s : Fin 2) : matrixDef_832 s 0 I ≠ 0 := by
  have h := norm_eq_lem_266 (polynomial_rings_eq_lem_6646 (ν := Unit) (τ := I) (by
    simp)).2 (matrixDef_680 (det_eq_lem_278 s 0)) none
  simp only [Option.elim, one_mul, exp_norm_eq_lem_48] at h
  refine ne_of_eq_of_ne ?_ (ofReal_ne_zero.2 (h.tsum_pos (fun _ =>
    (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne')
  rw [artin_galois_eq_of_sum_lem_8, ofReal_tsum]
  refine tsum_congr fun l => ?_
  rw [wittSubspaceDef_304, ofReal_exp]
  congr 1
  simp [det_eq_lem_278, matrixDef_680, dotProduct, mulVec]
  linear_combination Real.pi * (l () + (s : ℕ) / 2) ^ 2 * I_sq

private theorem analytic_abs_lt_lem_6 (s t : Fin 2) :
    AnalyticOnNhd ℂ (matrixDef_832 s t) {τ | 0 < τ.im} := by
  have := analytic_eq_of_diff_on_diff_lem_2 (W := fun τ : ℂ => diagonal fun _ : Unit =>
    τ) (isOpen_lt continuous_const continuous_im)
    (fun _ _ => differentiableOn_id) (fun _ h =>
      (polynomial_rings_eq_lem_6646 h).2) (matrixDef_680 (det_eq_lem_278 s t)) none
  simp only [witt_subspace_eq_lem_2744 (isSymm_diagonal _)] at this
  exact this

theorem abs_lt_lem_264 :
    (fun τ => matrixDef_832 1 0 τ / matrixDef_832 0 0 τ) '' {τ | 0 < τ.im} ∈ 𝓝 (matrixDef_832 1 0 I / matrixDef_832 0 0 I) := by
  have m : I ∈ {τ : ℂ | 0 < τ.im} := by simp
  have a := analytic_abs_lt_lem_6
  have n := artin_galois_ne_zero_lem_322
  refine ((a 1 0 I m).fun_div (a 0 0 I m)
    (n 0)).eventually_constant_or_nhds_le_map_nhds.resolve_left (fun e => ?_)
    (Filter.image_mem_map ((isOpen_lt continuous_const continuous_im).mem_nhds m))
  have e₁ := (a 1 0).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_const (v := matrixDef_832 1 0 I / matrixDef_832 0 0 I)).mul (a 0 0))
      (convex_halfSpace_im_gt 0).isPreconnected m
    (by
      filter_upwards [e, (a 0 0 I m).continuousAt.eventually_ne (n 0)] with τ h h₀
      rw [← h, div_mul_cancel₀ _ h₀]) (show I + 2 ∈ _ by simp)
  simp only [artin_galois_ne_zero_lem_686] at e₁
  obtain ⟨k, hk⟩ := complex_analytic_eq_lem_766 (r := 1 / 4) (mul_right_cancel₀ (n 1) (by
    convert e₁ using 1
    · norm_num
    · simp [matrix_linear_ne_zero_lem_794, n 0]))
  have : (1 : ℝ) = 4 * k := by linarith
  have : (1 : ℤ) = 4 * k := by exact_mod_cast this
  omega

theorem abs_eq_lem_1194 : Dense {u : ℂ | IsAlgebraic ℚ u} := by
  have i : IsAlgebraic ℚ I := .of_pow two_pos (I_sq ▸ isAlgebraic_one.neg)
  refine (equivRealProdCLM.symm.surjective.denseRange.comp
    ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap Rat.denseRange_cast)
      equivRealProdCLM.symm.continuous).mono ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  simpa [equivRealProdCLM_symm_apply] using (isAlgebraic_ratCast ℚ a).add
    ((isAlgebraic_ratCast ℚ b).mul i)

theorem ArtinGaloisStruct292 (h : 0 < τ.im) (alg : IsAlgebraic ℚ (matrixDef_832 1 0 τ / matrixDef_832 0 0 τ))
    (ne : (matrixDef_832 1 0 τ / matrixDef_832 0 0 τ) ^ 5 ≠ matrixDef_832 1 0 τ / matrixDef_832 0 0 τ) (g : ℕ) {M : ℕ}
      (M₀ : M ≠ 0) (hM : 2 ∣ M) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : WittSubspaceNs800 g M L), z.Ω = diagonal fun _ =>
      τ := by
  have h₁ := polynomial_rings_eq_lem_6646 (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := artin_galois_eq_zero_lem_288 h
  obtain ⟨n₁, n₀⟩ : matrixDef_832 1 0 τ ≠ 0 ∧ matrixDef_832 0 0 τ ≠ 0 :=
    div_ne_zero_iff.1 fun e => ne (by simp [e])
  have e₃ : (matrixDef_832 0 1 τ / matrixDef_832 0 0 τ) ^ 4 = 1 - (matrixDef_832 1 0 τ / matrixDef_832 0 0 τ) ^ 4 := by
    field_simp
    linear_combination -e₂
  have all : ∀ s t, IsAlgebraic ℚ (matrixDef_832 s t τ / matrixDef_832 0 0 τ) ∧
    (matrixDef_832 s t τ = 0 → det_eq_lem_278 s t = det_eq_lem_278 1 1) := by
    simp only [Fin.forall_fin_two]
    exact ⟨⟨⟨div_self n₀ ▸ isAlgebraic_one, (absurd · n₀)⟩,
      .of_pow (n := 4) (by norm_num) (e₃ ▸ isAlgebraic_one.sub (alg.pow 4)), fun e => (ne (by
        rw [e] at e₃
        linear_combination matrixDef_832 1 0 τ / matrixDef_832 0 0 τ * e₃)).elim⟩,
      ⟨alg, (absurd · n₁)⟩, by simpa [e₁] using isAlgebraic_zero, fun _ => trivial⟩
  have one := core_arithmetic_prop_lem_1910 h₁ n₀ (fun d => (all (d.1 ()) (d.2 ())).1)
    (fun b e => (show b = det_eq_lem_278 1 1 from (all (b.1 ()) (b.2 ())).2 e) ▸ artin_galois_eq_of_matrix_lem_26 h₁) M₀ hM
  obtain ⟨c, c₀, hc⟩ := prod_eq_lem_236 (ν := Fin g) h
  let y := fun b : CoreArithmeticStruct10 (Fin g) M => ∏ i, matrixMatrixDef_44 M (diagonal fun _ => τ) (fun _ : Unit =>
    b.1 i, fun _ => b.2 i) / matrixDef_832 0 0 τ
  let L := IntermediateField.adjoin ℚ (insert (wittSubspaceDef_304 (1 / M ^ 2)) (Set.range y))
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | ⟨b, rfl⟩)
    · simpa using (core_arithmetic_eq_lem_13028 (1 / M ^ (2 : ℕ))).isIntegral
    · exact IsIntegral.prod _ fun i _ => (one _).isIntegral)
  refine ⟨L, inferInstance, {}, ⟨_, algebraMap L ℂ, fun b =>
    ⟨y b, IntermediateField.subset_adjoin _ _ (by simp)⟩,
    polynomial_rings_eq_lem_6646 h, ⟨⟨_, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩, rfl⟩,
    c * ∏ _ : Fin g, matrixDef_832 0 0 τ, mul_ne_zero c₀ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀),
      funext fun b => ?_⟩, rfl⟩
  change _ = _ * y b
  rw [matrixMatrixDef_44, hc, mul_assoc, ← Finset.prod_mul_distrib]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ n₀).symm)

theorem artin_galois_exists_lem_716 {S : Set ℂ} (hS : S.Finite) : ∃ τ, 0 < τ.im ∧ matrixDef_832 0 0 τ ≠ 0 ∧
    matrixDef_832 1 0 τ / matrixDef_832 0 0 τ ∉ S ∧ ∀ g M, M ≠ 0 → 2 ∣ M →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : WittSubspaceNs800 g M L), z.Ω = diagonal fun _ =>
        τ := by
  have schemes_curves_prop_lem_1272 : {u : ℂ | u ^ 5 = u}.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot (p := .X ^ 5 - .X) fun e => ?_).subset fun u hu => by
      simpa [sub_eq_zero]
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
    simp [matrixDef_832, matrixDef_680, det_eq_lem_278, mul_div_mul_right _ _ j₀]
  have e' := congrArg₂ (· / ·) (e 1) (e 0)
  simp only [mul_div_mul_left _ _ inf_place_fld_8, mul_div_mul_left _ _ c₀, ← map_div₀] at e'
  rw [mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.2 fun _ _ => n₀)] at e'
  exact hS ⟨L, _, ‹_›, z, _, _, e'.symm⟩

end CoreArithmeticNs2522

end
