import Proofs.AbelianHeights.CoreArithmeticNs2522LogHeightFinrankPart2

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Height Module PolynomialRingsNs410

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem sum_prod_eq_lem_16 (h : MatrixLinearNs1282 Ω) : ∃ c : MatrixLinearNs1568 (Fin g) 2 → ℚ, ∀ a : Fin 4 → V (Fin g),
    (2 : ℂ) ^ g * ∏ i, CoreArithmeticNs1748 Ω (a i - (2 : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, ex (c b + sym (IsConvexMeasureExistsPred2 b) (∑ j, a j)) * ∏ i, CoreArithmeticNs1748 Ω (a i + IsConvexMeasureExistsPred2 b) := by
  obtain ⟨c, hc⟩ : ∃ c : MatrixLinearNs1568 (Fin g) 2 → ℚ, ∀ a : Fin 4 → PolynomialRingsStruct384 (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (∑ j, a j) : ℚ) * ∏ i, CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (a i + polynomialRingsDef_1072 b)) := (polynomial_rings_eq_lem_4538 h two_ne_zero).norm_sum_exists_of_card_lem
  have one : DenseRange fun (x : Fin g → ℚ) i => (x i : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  have dense : DenseRange fun (a : Fin 4 → PolynomialRingsStruct384 (Fin g)) i => linear_recurrence_eq_of_computable_lem (a i) := DenseRange.piMap fun _ => one.prodMap one
  have hT := h.artin_galois_prop_lem_1672.cont_eq_lem_16
  have hE := diff_eq_lem_84.continuous
  refine ⟨c, fun a => dense.induction_on a (isClosed_eq (by fun_prop) ?_) fun a => ?_⟩
  · unfold sym
    fun_prop
  · have e₁ (i) : linear_recurrence_eq_of_computable_lem (a i - (2 : ℚ)⁻¹ • ∑ j, a j) = linear_recurrence_eq_of_computable_lem (a i) - (2 : ℝ)⁻¹ • ∑ j, linear_recurrence_eq_of_computable_lem (a j) := by
      ext <;> simp [linear_recurrence_eq_of_computable_lem, Fin.sum_univ_four]
    have e₂ (i) (b : MatrixLinearNs1568 (Fin g) 2) : linear_recurrence_eq_of_computable_lem (a i + polynomialRingsDef_1072 b) = linear_recurrence_eq_of_computable_lem (a i) + IsConvexMeasureExistsPred2 b := by ext <;> simp [linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072, IsConvexMeasureExistsPred2]
    have e₃ (b : MatrixLinearNs1568 (Fin g) 2) : ((IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (∑ j, a j) : ℚ) : ℂ) = sym (IsConvexMeasureExistsPred2 b) (∑ j, linear_recurrence_eq_of_computable_lem (a j)) := by
      simp [IsMatrixSumEqPred2, sym, linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072, IsConvexMeasureExistsPred2, dotProduct, Fin.sum_univ_four]
    simpa only [e₁, e₂, e₃, Rat.cast_add, Nat.cast_ofNat, Fintype.card_fin] using hc a

private theorem sum_eq_lem_364 (h : MatrixLinearNs1282 Ω) : ∃ c : MatrixLinearNs1568 (Fin g) 2 → ℚ, ∀ x y β₁ β₂ β₃ h_step_hyp_50476 σ : V (Fin g),
    β₁ + β₂ + β₃ + h_step_hyp_50476 = σ + σ →
      (2 : ℂ) ^ g * (mvpoly_poly_eq_lem_4 1 β₁ (CoreArithmeticNs1748 Ω) (x + y) * mvpoly_poly_eq_lem_4 1 β₂ (CoreArithmeticNs1748 Ω) (x - y) * (CoreArithmeticNs1748 Ω β₃ * CoreArithmeticNs1748 Ω h_step_hyp_50476)) =
        ∑ b, ex (c b) * ex ((-2 : ℤ) * sym (IsConvexMeasureExistsPred2 b) σ) *
          (mvpoly_poly_eq_lem_4 1 (β₁ - σ + IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) y * mvpoly_poly_eq_lem_4 1 (-(β₂ - σ + IsConvexMeasureExistsPred2 b)) (CoreArithmeticNs1748 Ω) y *
            (mvpoly_poly_eq_lem_4 1 (-(β₃ - σ + IsConvexMeasureExistsPred2 b)) (CoreArithmeticNs1748 Ω) x * mvpoly_poly_eq_lem_4 1 (-(h_step_hyp_50476 - σ + IsConvexMeasureExistsPred2 b)) (CoreArithmeticNs1748 Ω) x)) := by
  obtain ⟨c, hc⟩ := sum_prod_eq_lem_16 h
  refine ⟨c, fun x y β₁ β₂ β₃ h_step_hyp_50476 σ hσ => ?_⟩
  obtain rfl : h_step_hyp_50476 = σ + σ - β₁ - β₂ - β₃ := by rw [← hσ]; abel
  have e := hc ![y + β₁ - σ, -y + β₂ - σ, -x + β₃ - σ, -x + (σ + σ - β₁ - β₂ - β₃) - σ]
  have sum : y + β₁ - σ + (-y + β₂ - σ) + (-x + β₃ - σ) + (-x + (σ + σ - β₁ - β₂ - β₃) - σ) =
      (2 : ℝ) • (-x - σ) := by module
  have neg (u γ : V (Fin g)) (b : MatrixLinearNs1568 (Fin g) 2) : CoreArithmeticNs1748 Ω (-u + γ - σ + IsConvexMeasureExistsPred2 b) = CoreArithmeticNs1748 Ω (u + -(γ - σ + IsConvexMeasureExistsPred2 b)) := by
    rw [← complex_analytic_eq_lem_968]
    congr 1
    abel
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, Matrix.cons_val, sum, inv_smul_smul₀ (two_ne_zero (α := ℝ)),
    neg] at e
  rw [show y + β₁ - σ - (-x - σ) = x + y + β₁ by abel, show -y + β₂ - σ - (-x - σ) = x - y + β₂ by abel,
    show -x + β₃ - σ - (-x - σ) = β₃ by abel,
    show -x + (σ + σ - β₁ - β₂ - β₃) - σ - (-x - σ) = σ + σ - β₁ - β₂ - β₃ by abel] at e
  simp only [mvpoly_poly_eq_lem_4, Complex.ofReal_one, one_mul]
  refine Eq.trans (b := ex (sym β₁ (x + y)) * ex (sym β₂ (x - y)) * _) ?_ ((congrArg _ e).trans ?_)
  · ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have minus (u v : V (Fin g)) : sym u (-v) = -sym u v := by rw [matrix_linear_eq_zero_lem_214, matrix_linear_eq_lem_13944, ← matrix_linear_eq_zero_lem_214, matrix_linear_eq_zero_lem_214]
  have phase : ex (sym β₁ (x + y)) * ex (sym β₂ (x - y)) * ex (c b + sym (IsConvexMeasureExistsPred2 b) ((2 : ℝ) • (-x - σ))) =
      ex (c b) * ex ((-2 : ℤ) * sym (IsConvexMeasureExistsPred2 b) σ) * (ex (sym (β₁ - σ + IsConvexMeasureExistsPred2 b) y) * ex (sym (-(β₂ - σ + IsConvexMeasureExistsPred2 b)) y) *
        (ex (sym (-(β₃ - σ + IsConvexMeasureExistsPred2 b)) x) * ex (sym (-(σ + σ - β₁ - β₂ - β₃ - σ + IsConvexMeasureExistsPred2 b)) x))) := by
    simp only [← artin_galois_eq_lem_10166]
    congr 1
    simp only [sub_eq_add_neg, matrix_linear_eq_lem_10454, matrix_linear_eq_lem_9632, matrix_linear_eq_lem_13944, matrix_linear_eq_lem_7888, minus]
    push_cast
    ring
  rw [← mul_assoc, phase, show y + β₁ - σ + IsConvexMeasureExistsPred2 b = y + (β₁ - σ + IsConvexMeasureExistsPred2 b) by abel]
  ring

private theorem abelian_heights_ne_zero_lem_16 (h : MatrixLinearNs1282 Ω) (β : V (Fin g)) : ∃ p : MatrixLinearNs1568 (Fin g) 2, CoreArithmeticNs1748 Ω (β + IsConvexMeasureExistsPred2 p) ≠ 0 := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 h even_two two_ne_zero β)
  rw [witt_subspace_ne_zero_lem_248 h, mvpoly_poly_eq_lem_4] at hp
  exact ⟨p, right_ne_zero_of_mul hp⟩

private theorem sum_exists_lem_92 (h : MatrixLinearNs1282 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ w : MatrixLinearNs1568 (Fin g) N → MatrixLinearNs1568 (Fin g) N,
    (∀ b, core_arithmetic_nonempty_lem N Ω 0 (w b) ≠ 0) ∧ ∀ x y (b : MatrixLinearNs1568 (Fin g) N × MatrixLinearNs1568 (Fin g) N), ∃ (u : MatrixLinearNs1568 (Fin g) 2 → ℂ)
      (t : _ → (MatrixLinearNs1568 (Fin g) N × MatrixLinearNs1568 (Fin g) N) × MatrixLinearNs1568 (Fin g) N × MatrixLinearNs1568 (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧
      2 ^ g * (core_arithmetic_nonempty_lem N Ω (x + y) b.1 * core_arithmetic_nonempty_lem N Ω 0 (w b.1) * (core_arithmetic_nonempty_lem N Ω (x - y) b.2 * core_arithmetic_nonempty_lem N Ω 0 (w b.2))) =
        ∑ d, u d * (core_arithmetic_nonempty_lem N Ω y (t d).1.1 * core_arithmetic_nonempty_lem N Ω y (t d).1.2 *
          (core_arithmetic_nonempty_lem N Ω x (t d).2.1 * core_arithmetic_nonempty_lem N Ω x (t d).2.2)) := by
  obtain ⟨k, hk⟩ := hN
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let S : AddSubgroup (V (Fin g)) :=
    (AddMonoidHom.mk' (core_arithmetic_eq_lem_118 N) fun l l' => by rw [core_arithmetic_eq_lem_118, matrix_linear_lt_lem_124, smul_add, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118]).range
  have mem (b : MatrixLinearNs1568 (Fin g) N) : IsConvexMeasureExistsPred2 b ∈ S := ⟨up b, (witt_eq_of_prime_lem_20 b).symm⟩
  have det_eq_lem_278 (p : MatrixLinearNs1568 (Fin g) 2) : (2 : ℝ)⁻¹ • IsConvexMeasureExistsPred2 p ∈ S := ⟨(k : ℤ) • up p, by
    have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hk ▸ N₀))
    rw [AddMonoidHom.mk'_apply, core_arithmetic_eq_lem_118, matrix_linear_eq_zero_lem_1018, witt_eq_of_prime_lem_20, smul_smul, smul_smul, hk]
    congr 1
    push_cast
    field_simp
    norm_num⟩
  have double (p : MatrixLinearNs1568 (Fin g) 2) : IsConvexMeasureExistsPred2 p = (2 : ℝ)⁻¹ • IsConvexMeasureExistsPred2 p + (2 : ℝ)⁻¹ • IsConvexMeasureExistsPred2 p := by module
  have two (p : MatrixLinearNs1568 (Fin g) 2) : IsConvexMeasureExistsPred2 p ∈ S := double p ▸ add_mem (det_eq_lem_278 p) (det_eq_lem_278 p)
  have coordinate {β} (hβ : β ∈ S) : ∃ (u : ℂ) (r : MatrixLinearNs1568 (Fin g) N), IsOfFinOrder u ∧
      ∀ a, mvpoly_poly_eq_lem_4 1 β (CoreArithmeticNs1748 Ω) a = u * core_arithmetic_nonempty_lem N Ω a r := hβ.elim fun l e => e ▸ abelian_heights_exists_lem_100 h N₀ l
  have rat {β} (hβ : β ∈ S) : IsRat β := hβ.elim fun l e => e ▸ ⟨N, l, N₀, smul_inv_smul₀ N₁ _⟩
  choose p hp using fun b : MatrixLinearNs1568 (Fin g) N => abelian_heights_ne_zero_lem_16 h (IsConvexMeasureExistsPred2 b)
  choose v w core_arithmetic_eq_lem_15176 e using fun b => coordinate (add_mem (mem b) (two (p b)))
  have null (b) : CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b + IsConvexMeasureExistsPred2 (p b)) = v b * core_arithmetic_nonempty_lem N Ω 0 (w b) := by simpa [mvpoly_poly_eq_lem_4, sym, torus_fourier_ne_zero_lem] using e b 0
  have inv (b) : IsOfFinOrder (v b)⁻¹ := by
    obtain ⟨n, n₀, q⟩ := isOfFinOrder_iff_pow_eq_one.1 (core_arithmetic_eq_lem_15176 b)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n₀, by rw [inv_pow, q, inv_one]⟩
  have ne (b) : v b ≠ 0 := left_ne_zero_of_mul (null b ▸ hp b)
  obtain ⟨c, hc⟩ := sum_eq_lem_364 h
  refine ⟨w, fun b => right_ne_zero_of_mul (null b ▸ hp b), fun x y ⟨b₁, b₂⟩ => ?_⟩
  obtain ⟨σ, hσ, sum⟩ : ∃ σ ∈ S, IsConvexMeasureExistsPred2 b₁ + IsConvexMeasureExistsPred2 b₂ + (IsConvexMeasureExistsPred2 b₁ + IsConvexMeasureExistsPred2 (p b₁)) + (IsConvexMeasureExistsPred2 b₂ + IsConvexMeasureExistsPred2 (p b₂)) = σ + σ :=
    ⟨_, add_mem (add_mem (mem b₁) (mem b₂)) (add_mem (det_eq_lem_278 (p b₁)) (det_eq_lem_278 (p b₂))), by module⟩
  have shift {β} (hβ : β ∈ S) (d : MatrixLinearNs1568 (Fin g) 2) : β - σ + IsConvexMeasureExistsPred2 d ∈ S := add_mem (sub_mem hβ hσ) (two d)
  choose u₁ r₁ f₁ e₁ using fun d => coordinate (shift (mem b₁) d)
  choose tensorLiouvilleDef_56 r₂ f₂ e₂ using fun d => coordinate (neg_mem (shift (mem b₂) d))
  choose u₃ r₃ f₃ e₃ using fun d => coordinate (neg_mem (shift (add_mem (mem b₁) (two (p b₁))) d))
  choose u₄ r₄ f₄ e₄ using fun d => coordinate (neg_mem (shift (add_mem (mem b₂) (two (p b₂))) d))
  have key := hc x y _ _ _ _ σ sum
  simp only [e₁, e₂, e₃, e₄, null, ← witt_subspace_ne_zero_lem_248 h] at key
  refine ⟨_, fun d => ((r₁ d, r₂ d), r₃ d, r₄ d), fun d => (((inv b₁).mul (inv b₂)).mul
    ((combinatorics_graph_prop_lem_1286 (c d)).mul (core_arithmetic_prop_lem_2496 (matrix_linear_exists_lem_354 d) (rat hσ) (-2)))).mul
      (((f₁ d).mul (f₂ d)).mul ((f₃ d).mul (f₄ d))), mul_left_cancel₀ (mul_ne_zero (ne b₁) (ne b₂)) ?_⟩
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun d _ => ?_))
  have := ne b₁
  have := ne b₂
  field_simp

private theorem abelian_heights_le_lem_1154 {h : ℕ → ℝ} {C : ℝ} (C₀ : 0 ≤ C) (k : ∀ j, h (j + 2) + h j ≤ 2 * h (j + 1) + C) (j : ℕ) :
    h j ≤ h 0 + (h 1 - h 0) * j + C * j ^ 2 := by
  have step (j : ℕ) : h (j + 1) - h j ≤ h 1 - h 0 + C * j := by
    induction j with
    | zero => simp
    | succ j ih => push_cast; linarith [k j]
  induction j with
  | zero => simp
  | succ j ih => push_cast; nlinarith [step j, mul_nonneg C₀ j.cast_nonneg]

theorem ArtinGaloisNs2794.abelian_heights_exists_lem_112 {L : Type} [Field L] [NumberField L] (o : ArtinGaloisNs2794 g N L)
    (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ η, o.AbelianHeightsNs536 η := by
  obtain ⟨w, hw, rel⟩ := sum_exists_lem_92 o.absDef_314 N₀ hN
  choose κ inf_place_fld_8 hκ using o.core_arithmetic_prop_of_matrix_lem_110
  have val (j b) : core_arithmetic_nonempty_lem N o.Ω (j • o.a) b = κ j * o.i (o.y j b) := congrFun (hκ j) b
  have ne (j) : o.y j ≠ 0 := fun e => abs_ne_zero_lem_314 o.absDef_314 (even_iff_two_dvd.2 (.trans (by decide) hN)) N₀ (j • o.a)
    (funext fun b => by rw [val, e, Pi.zero_apply, map_zero, mul_zero, Pi.zero_apply])
  have zero (b) : core_arithmetic_nonempty_lem N o.Ω 0 b = κ 0 * o.i (o.y 0 b) := by rw [← val, zero_smul]
  let z : MatrixLinearNs1568 (Fin g) N → L := fun b => o.y 0 (w b)
  have z₀ (b) : z b ≠ 0 := fun e => hw b (by rw [zero, show o.y 0 (w b) = 0 from e, map_zero, mul_zero])
  have cancel (j) : o.y j * z * z⁻¹ = o.y j := funext fun b => mul_inv_cancel_right₀ (z₀ b) _
  have ne' (j) : o.y j * z ≠ 0 := fun e => ne j (by rw [← cancel, e, zero_mul])
  have pair (j) : (fun t : MatrixLinearNs1568 (Fin g) N × MatrixLinearNs1568 (Fin g) N => o.y j t.1 * o.y j t.2) ≠ 0 :=
    (Function.ne_iff.1 (ne j)).elim fun b hb => Function.ne_iff.2 ⟨(b, b), mul_ne_zero hb hb⟩
  have step (j : ℕ) : logHeight (o.y (j + 2)) + logHeight (o.y j) ≤ 2 * logHeight (o.y (j + 1)) +
      (2 * logHeight (o.y 1) + 2 * logHeight z⁻¹ + Fintype.card (MatrixLinearNs1568 (Fin g) 2) * finrank ℚ L) := by
    have k := log_height_finrank_le_of_sum_lem (δ := MatrixLinearNs1568 (Fin g) 2) o.i
      (X := fun b : MatrixLinearNs1568 (Fin g) N × MatrixLinearNs1568 (Fin g) N => (o.y (j + 2) * z) b.1 * (o.y j * z) b.2)
      (Y := fun t : (MatrixLinearNs1568 (Fin g) N × MatrixLinearNs1568 (Fin g) N) × MatrixLinearNs1568 (Fin g) N × MatrixLinearNs1568 (Fin g) N =>
        o.y 1 t.1.1 * o.y 1 t.1.2 * (o.y (j + 1) t.2.1 * o.y (j + 1) t.2.2))
      ((Function.ne_iff.1 (pair 1)).elim fun s hs => (Function.ne_iff.1 (pair (j + 1))).elim fun t ht =>
        Function.ne_iff.2 ⟨(s, t), mul_ne_zero hs ht⟩)
      (c := 2 ^ g * (κ (j + 2) * κ 0 * (κ j * κ 0)) / (κ 1 * κ 1 * (κ (j + 1) * κ (j + 1))))
      (by simp [inf_place_fld_8]) fun b => by
        obtain ⟨u, t, hu, e⟩ := rel ((j + 1) • o.a) (1 • o.a) b
        rw [← add_smul, show (j + 1) • o.a - 1 • o.a = j • o.a by rw [add_smul, add_sub_cancel_right]] at e
        simp only [val, zero] at e
        refine ⟨u, t, hu, ?_⟩
        rw [div_mul_eq_mul_div, div_eq_iff (by simp [inf_place_fld_8]), Finset.sum_mul]
        simp only [Pi.mul_apply, map_mul, z]
        exact Eq.trans (by ring) (e.trans (Finset.sum_congr rfl fun d _ => by ring))
    rw [logHeight_fun_mul_eq (ne' _) (ne' _), logHeight_fun_mul_eq (pair 1) (pair (j + 1)),
      logHeight_fun_mul_eq (ne _) (ne _), logHeight_fun_mul_eq (ne _) (ne _)] at k
    have k₁ (j) : logHeight (o.y j) ≤ logHeight (o.y j * z) + logHeight z⁻¹ :=
      (congrArg _ (cancel j).symm).trans_le (logHeight_mul_le _ _)
    linarith [k₁ (j + 2), k₁ j]
  have C₀ := add_nonneg (add_nonneg (mul_nonneg zero_le_two (logHeight_nonneg (o.y 1)))
    (mul_nonneg zero_le_two (logHeight_nonneg z⁻¹)))
    (mul_nonneg (Fintype.card (MatrixLinearNs1568 (Fin g) 2)).cast_nonneg (finrank ℚ L).cast_nonneg)
  have bound := abelian_heights_le_lem_1154 (h := fun j => logHeight (o.y j)) C₀ step
  generalize 2 * logHeight (o.y 1) + _ + _ = C at bound
  refine ⟨logHeight (o.y 0) + logHeight (o.y 1) + C, fun ε hε => (Filter.eventually_ge_atTop 1).mono fun j hj => ?_⟩
  have j₁ : (1 : ℝ) ≤ j := Nat.one_le_cast.2 hj
  have h₀ := logHeight_nonneg (o.y 0)
  have h₁ := logHeight_nonneg (o.y 1)
  have j₂ : (j : ℝ) ≤ j ^ 2 := le_self_pow₀ j₁ two_ne_zero
  nlinarith [bound j, mul_le_mul_of_nonneg_left j₂ h₁, mul_le_mul_of_nonneg_left (j₁.trans j₂) h₀,
    mul_nonneg h₀ j.cast_nonneg, mul_nonneg hε.le (sq_nonneg (j : ℝ))]

end CoreArithmeticNs2522
