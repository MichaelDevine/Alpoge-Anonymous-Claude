import Proofs.AbelianHeights.CoreArithmeticNs2522ArtinGaloisNs2794
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisMem
import Proofs.CoreArithmetic.CoreArithmeticNs2522CombinatoricsGraph1286

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Height Module Matrix PolynomialRingsNs410

variable {g N : ℕ} {L : Type} [Field L] [NumberField L] {o : ArtinGaloisNs2794 g N L} {η : ℝ}

theorem log_height_finrank_le_of_sum_lem {α β δ : Type} [Fintype α] [Fintype β] [Fintype δ] [Nonempty δ] (i : L →+* ℂ)
    {X : α → L} {Y : β → L} (hY : Y ≠ 0) {c : ℂ} (c₀ : c ≠ 0)
    (h : ∀ a, ∃ (u : δ → ℂ) (t : δ → β), (∀ d, IsOfFinOrder (u d)) ∧ c * i (X a) = ∑ d, u d * i (Y (t d))) :
    logHeight X ≤ logHeight Y + Fintype.card δ * finrank ℚ L := by
  rcases eq_or_ne X 0 with rfl | hX
  · rw [logHeight_zero]
    positivity
  choose u t hu h using h
  obtain ⟨K, _, _, j, f, -, z, hf, -, hz⟩ := artin_galois_mem_lem_324 i i (x := Function.uncurry u) fun ⟨a, d⟩ => by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hu a d)
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  have k := log_height_finrank_le_of_sum_prod_lem_2 (θ := fun b => f (Y b)) (n := 1)
    (fun e => hY (funext fun b => (map_eq_zero f).1 (congrFun e b))) (u := fun a d => z (a, d))
    (fun a d => (Function.Injective.isOfFinOrder_iff (f := j.toMonoidHom) j.injective).1 (hz _ ▸ hu a d :
      IsOfFinOrder (j (z (a, d))))) (s := fun a d _ => t a d) fun _ => rfl
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hX
  obtain ⟨c, rfl⟩ : ∃ b, j b = c := ⟨(∑ d, z (a, d) * f (Y (t a d))) / f (X a), by
    rw [map_div₀, hf, div_eq_iff ((map_ne_zero i).2 ha), h]
    simp [hz, hf]⟩
  rw [show (fun a => ∑ d, z (a, d) * ∏ _ : Fin 1, f (Y (t a d))) = c • fun a => f (X a) from
    funext fun a => j.injective (by simpa [hz, hf] using (h a).symm),
    logHeight_smul_eq_logHeight _ ((map_ne_zero j).1 c₀), Nat.cast_one, one_mul] at k
  have d₀ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have d₁ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  rw [← div_le_div_iff_of_pos_right d₁, add_div, mul_div_cancel_right₀ _ d₁.ne', ← LinearRecurrenceNs142.AbelianHeightsNs252.log_height_finrank_eq_lem_24 f, ← LinearRecurrenceNs142.AbelianHeightsNs252.log_height_finrank_eq_lem_24 f,
    div_le_iff₀ d₀, add_mul, div_mul_cancel₀ _ d₀.ne']
  linarith

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem sum_eq_of_matrix_lem_296 (h : MatrixLinearNs1282 Ω) : ∃ c : MatrixLinearNs1568 (Fin g) 2 → ℚ, ∀ x, 2 ^ g * CoreArithmeticNs1748 Ω x ^ 4 =
    ∑ b, ex (c b) * (mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) (x + x) * CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b) ^ 3) := by
  obtain ⟨c, hc⟩ : ∃ c : MatrixLinearNs1568 (Fin g) 2 → ℚ, ∀ a : Fin 4 → PolynomialRingsStruct384 (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (∑ j, a j) : ℚ) * ∏ i, CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (a i + polynomialRingsDef_1072 b)) := (polynomial_rings_eq_lem_4538 h two_ne_zero).norm_sum_exists_of_card_lem
  have dense : DenseRange (linear_recurrence_eq_of_computable_lem : PolynomialRingsStruct384 (Fin g) → V (Fin g)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast)
  refine ⟨c, fun x => dense.induction_on x (isClosed_eq ?_ (continuous_finsetSum _ fun b _ => ?_)) fun y => ?_⟩
  · exact (h.artin_galois_prop_lem_1672.cont_eq_lem_16.pow 4).const_mul _
  · exact (((h.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 h _).cont_eq_lem_16.comp (continuous_id.add continuous_id)).mul_const _).const_mul _
  have e := hc ![y + y, 0, 0, 0]
  have det_eq_lem_278 : (2 : ℚ)⁻¹ • (y + y) = y := by rw [← two_smul ℚ, inv_smul_smul₀ two_ne_zero]
  have even : CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (-y)) = CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem y) := (polynomial_rings_eq_lem_4538 h two_ne_zero).even _
  have real (b : MatrixLinearNs1568 (Fin g) 2) : linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b) = IsConvexMeasureExistsPred2 b := by ext <;> simp [linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072, IsConvexMeasureExistsPred2]
  have sum (b : MatrixLinearNs1568 (Fin g) 2) : linear_recurrence_eq_of_computable_lem (y + y + polynomialRingsDef_1072 b) = linear_recurrence_eq_of_computable_lem y + linear_recurrence_eq_of_computable_lem y + IsConvexMeasureExistsPred2 b := by ext <;> simp [linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072, IsConvexMeasureExistsPred2]
  have form (b : MatrixLinearNs1568 (Fin g) 2) : ((IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (y + y) : ℚ) : ℂ) = sym (IsConvexMeasureExistsPred2 b) (linear_recurrence_eq_of_computable_lem y + linear_recurrence_eq_of_computable_lem y) := by
    simp [IsMatrixSumEqPred2, sym, linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072, IsConvexMeasureExistsPred2, dotProduct]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, cons_val, add_zero, det_eq_lem_278, add_sub_cancel_right, zero_sub, even,
    zero_add, real, sum, Fintype.card_fin, Rat.cast_add, form, artin_galois_eq_lem_10166, Nat.cast_ofNat] at e
  refine (Eq.trans (by ring) e).trans (Finset.sum_congr rfl fun d _ => ?_)
  simp only [mvpoly_poly_eq_lem_4, Complex.ofReal_one, one_mul]
  ring

theorem abelian_heights_exists_lem_100 (h : MatrixLinearNs1282 Ω) (N₀ : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (u : ℂ) (r : MatrixLinearNs1568 (Fin g) N), IsOfFinOrder u ∧ ∀ a, mvpoly_poly_eq_lem_4 1 (core_arithmetic_eq_lem_118 N l) (CoreArithmeticNs1748 Ω) a = u * core_arithmetic_nonempty_lem N Ω a r := by
  have := NeZero.mk N₀
  obtain ⟨r, hr⟩ := zmodZmodDef (m := N) l
  obtain ⟨q, hq⟩ := hr 0
  rw [show up (0 : MatrixLinearNs1568 (Fin g) N) = 0 from rfl, zero_add, zero_add] at hq
  have e : core_arithmetic_eq_lem_118 N l = IsConvexMeasureExistsPred2 r + polynomial_rings_ne_zero_of_matrix_abs_lem q := by
    rw [core_arithmetic_eq_lem_118, hq, matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _), ← witt_eq_of_prime_lem_20]
  refine ⟨ex ((-1 : ℤ) * sym (polynomial_rings_ne_zero_of_matrix_abs_lem q) (IsConvexMeasureExistsPred2 r)) * ex ((q.1 ⬝ᵥ q.2 : ℤ) : ℚ), r,
    (core_arithmetic_prop_lem_2496 (matrix_linear_eq_lem_1662 q) (matrix_linear_exists_lem_354 r) _).mul (combinatorics_graph_prop_lem_1286 _), fun a => ?_⟩
  have k := congrFun (core_arithmetic_eq_of_matrix_lem_796 1 (IsConvexMeasureExistsPred2 r) (polynomial_rings_ne_zero_of_matrix_abs_lem q) (CoreArithmeticNs1748 Ω)) a
  rw [h.complex_analytic_eq_lem_544, sum_mem_lem_46, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← artin_galois_ne_zero_lem_124] at k
  rw [witt_subspace_ne_zero_lem_248 h, e, Rat.cast_intCast, mul_assoc, k, ← mul_assoc, ← artin_galois_eq_lem_10166]
  simp [torus_fourier_ne_zero_lem]

theorem sum_exists_lem_234 (h : MatrixLinearNs1282 Ω) (N₀ : N ≠ 0) (hN : Even N) (a : V (Fin g)) (r : MatrixLinearNs1568 (Fin g) N) :
    ∃ (u : MatrixLinearNs1568 (Fin g) 2 → ℂ) (t : _ → MatrixLinearNs1568 (Fin g) N × MatrixLinearNs1568 (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧
      2 ^ g * core_arithmetic_nonempty_lem N Ω a r ^ 4 = ∑ d, u d * (core_arithmetic_nonempty_lem N Ω (2 • a) (t d).1 * core_arithmetic_nonempty_lem N Ω 0 (t d).2 ^ 3) := by
  obtain ⟨c, hc⟩ := sum_eq_of_matrix_lem_296 h
  obtain ⟨j, hj⟩ := even_iff_two_dvd.1 hN
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ N₀))
  have det_eq_lem_278 (b : MatrixLinearNs1568 (Fin g) 2) : core_arithmetic_eq_lem_118 N ((j : ℤ) • up b) = IsConvexMeasureExistsPred2 b := by
    rw [core_arithmetic_eq_lem_118, witt_eq_of_prime_lem_20, matrix_linear_eq_zero_lem_1018, smul_smul, hj]
    congr 1
    push_cast
    field_simp
  have sum (b : MatrixLinearNs1568 (Fin g) 2) : core_arithmetic_eq_lem_118 N (up r + up r + (j : ℤ) • up b) = IsConvexMeasureExistsPred2 r + IsConvexMeasureExistsPred2 r + IsConvexMeasureExistsPred2 b := by
    rw [← det_eq_lem_278, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118, matrix_linear_lt_lem_124, matrix_linear_lt_lem_124, smul_add, smul_add, ← witt_eq_of_prime_lem_20]
  choose u s hu k using fun b : MatrixLinearNs1568 (Fin g) 2 => abelian_heights_exists_lem_100 h N₀ (up r + up r + (j : ℤ) • up b)
  choose u' t hu' k' using fun b : MatrixLinearNs1568 (Fin g) 2 => abelian_heights_exists_lem_100 h N₀ ((j : ℤ) • up b)
  refine ⟨fun d => ex (c d) * ex ((2 : ℤ) * sym (IsConvexMeasureExistsPred2 d) (IsConvexMeasureExistsPred2 r)) * u d * u' d ^ 3, fun d => (s d, t d), fun d =>
    (((combinatorics_graph_prop_lem_1286 _).mul (core_arithmetic_prop_lem_2496 (matrix_linear_exists_lem_354 d) (matrix_linear_exists_lem_354 r) 2)).mul (hu d)).mul (hu' d).pow, ?_⟩
  rw [witt_subspace_ne_zero_lem_248 h, mvpoly_poly_eq_lem_4, mul_pow, mul_left_comm, hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e₁ := k d (2 • a)
  have e₂ := k' d 0
  simp only [sum, det_eq_lem_278, mvpoly_poly_eq_lem_4, complex_analytic_eq_zero_lem_28, zero_add, Complex.ofReal_zero, mul_zero, torus_fourier_ne_zero_lem, one_mul,
    Complex.ofReal_one] at e₁ e₂
  have phase : ex (sym (IsConvexMeasureExistsPred2 r) a) ^ 4 * ex (sym (IsConvexMeasureExistsPred2 d) (a + IsConvexMeasureExistsPred2 r + (a + IsConvexMeasureExistsPred2 r))) =
      ex ((2 : ℤ) * sym (IsConvexMeasureExistsPred2 d) (IsConvexMeasureExistsPred2 r)) * ex (sym (IsConvexMeasureExistsPred2 r + IsConvexMeasureExistsPred2 r + IsConvexMeasureExistsPred2 d) (2 • a)) := by
    rw [← zpow_natCast, ← matrix_exists_lem_124, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166, two_smul]
    simp only [matrix_linear_eq_lem_10454, matrix_linear_eq_lem_9632]
    push_cast
    ring_nf
  rw [mvpoly_poly_eq_lem_4, Complex.ofReal_one, one_mul, one_mul, e₂,
    show a + IsConvexMeasureExistsPred2 r + (a + IsConvexMeasureExistsPred2 r) + IsConvexMeasureExistsPred2 d = 2 • a + (IsConvexMeasureExistsPred2 r + IsConvexMeasureExistsPred2 r + IsConvexMeasureExistsPred2 d) by rw [two_smul]; abel]
  linear_combination ex (c d) * (u' d * core_arithmetic_nonempty_lem N Ω 0 (t d)) ^ 3 *
    (CoreArithmeticNs1748 Ω (2 • a + (IsConvexMeasureExistsPred2 r + IsConvexMeasureExistsPred2 r + IsConvexMeasureExistsPred2 d)) * phase + ex ((2 : ℤ) * sym (IsConvexMeasureExistsPred2 d) (IsConvexMeasureExistsPred2 r)) * e₁)

end

theorem log_height_finrank_le_of_matrix_lem {Ω : Matrix (Fin g) (Fin g) ℂ} (h : MatrixLinearNs1282 Ω) (N₀ : N ≠ 0) (hN : Even N) {i : L →+* ℂ}
    {a : V (Fin g)} {x x' w : MatrixLinearNs1568 (Fin g) N → L} (hx : PolynomialRingsRepresentsNs i x (core_arithmetic_nonempty_lem N Ω a))
    (hx' : PolynomialRingsRepresentsNs i x' (core_arithmetic_nonempty_lem N Ω (2 • a))) (hw : PolynomialRingsRepresentsNs i w (core_arithmetic_nonempty_lem N Ω 0)) :
    4 * logHeight x ≤ logHeight x' + 3 * logHeight w + 4 ^ g * finrank ℚ L := by
  have ne : ∀ {y : MatrixLinearNs1568 (Fin g) N → L} {b}, PolynomialRingsRepresentsNs i y (core_arithmetic_nonempty_lem N Ω b) → ∃ r, y r ≠ 0 := fun ⟨κ, _, e⟩ =>
    Function.ne_iff.1 fun z => abs_ne_zero_lem_314 h hN N₀ _ (e.trans (by ext; simp [z]))
  obtain ⟨r, hr⟩ := ne hx'
  obtain ⟨r', hr'⟩ := ne hw
  obtain ⟨κ, inf_place_fld_8, e⟩ := hx
  obtain ⟨μ, μ₀, e'⟩ := hx'
  obtain ⟨ν, h_step_hyp_23374, e''⟩ := hw
  have k := log_height_finrank_le_of_sum_lem (δ := MatrixLinearNs1568 (Fin g) 2) i (X := x ^ 4) (Y := fun p : _ × _ => x' p.1 * (w ^ 3) p.2)
    (Function.ne_iff.2 ⟨(r, r'), mul_ne_zero hr (pow_ne_zero 3 hr')⟩) (c := 2 ^ g * κ ^ 4 / (μ * ν ^ 3))
    (div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ inf_place_fld_8)) (mul_ne_zero μ₀ (pow_ne_zero _ h_step_hyp_23374)))
    fun b => by
      obtain ⟨u, t, hu, k⟩ := sum_exists_lem_234 h N₀ hN a b
      refine ⟨u, t, hu, ?_⟩
      rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero μ₀ (pow_ne_zero _ h_step_hyp_23374)), Finset.sum_mul]
      simp only [e, e', e'', Pi.smul_apply, Function.comp_apply, smul_eq_mul] at k
      simp only [Pi.pow_apply, map_mul, map_pow]
      exact (Eq.trans (by ring) k).trans (Finset.sum_congr rfl fun d _ => by ring)
  rw [logHeight_fun_mul_eq (Function.ne_iff.2 ⟨r, hr⟩) (Function.ne_iff.2 ⟨r', pow_ne_zero 3 hr'⟩), logHeight_pow,
    logHeight_pow] at k
  simpa [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num] using k

theorem ArtinGaloisNs2794.AbelianHeightsNs536.tensor_liouville_le_lem_6 (h : o.AbelianHeightsNs536 η) : 0 ≤ η := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨j, k, j₀⟩ := ((h ε hε).and (Filter.eventually_gt_atTop 0)).exists
  exact nonneg_of_mul_nonneg_left ((logHeight_nonneg _).trans k) (by positivity)

theorem ArtinGaloisNs2794.AbelianHeightsNs536.log_height_le_of_discr_finrank_lem (h : o.AbelianHeightsNs536 η) (N₀ : N ≠ 0) (hN : Even N) (j : ℕ) :
    logHeight (o.y j) ≤ η * j ^ 2 + logHeight (o.y 0) + 4 ^ g * finrank ℚ L := by
  have c₀ : (0 : ℝ) ≤ 4 ^ g * finrank ℚ L := by positivity
  rcases j.eq_zero_or_pos with rfl | j₀
  · simp
  have step (n : ℕ) := log_height_finrank_le_of_matrix_lem o.absDef_314 N₀ hN (o.core_arithmetic_prop_of_matrix_lem_110 n) (mul_smul 2 n o.a ▸ o.core_arithmetic_prop_of_matrix_lem_110 (2 * n))
    (zero_smul ℕ o.a ▸ o.core_arithmetic_prop_of_matrix_lem_110 0)
  generalize (4 : ℝ) ^ g * finrank ℚ L = c at *
  have iterate (i : ℕ) : 4 ^ i * (logHeight (o.y j) - logHeight (o.y 0) - c) ≤
      logHeight (o.y (2 ^ i * j)) - logHeight (o.y 0) - c := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      linarith [step (2 ^ i * j)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have j₁ : (0 : ℝ) < j ^ 2 := by positivity
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (h (ε / j ^ 2) (by positivity))
  have k := hn (2 ^ n * j) (n.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ j₀))
  rw [Nat.cast_mul, mul_pow, Nat.cast_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_left_comm, add_mul,
    div_mul_cancel₀ _ j₁.ne', show ((2 : ℕ) : ℝ) ^ 2 = 4 by norm_num] at k
  have := le_of_mul_le_mul_left ((iterate n).trans (by linarith [logHeight_nonneg (o.y 0)] : _ ≤ 4 ^ n * (η * j ^ 2 + ε)))
    (by positivity)
  linarith

end CoreArithmeticNs2522
