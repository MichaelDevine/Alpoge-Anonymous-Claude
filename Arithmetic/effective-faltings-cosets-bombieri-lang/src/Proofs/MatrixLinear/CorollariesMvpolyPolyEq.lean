module
public import Proofs.AbelianHeights.CorollariesLogNormAbs

@[expose] public section

namespace Corollaries

private lemma mvpoly_poly_eq_lem_1358 (A B : ℤ) (w : Fin 2 → ℤ) (p : Fin 2 → MvPolynomial (Fin 2) ℤ) :
    (fun k ↦ MvPolynomial.eval w (wittSubspaceDef_58 A B p k)) =
      wittSubspaceDef_58 A B (fun k ↦ MvPolynomial.eval w (p k)) := by
  funext k
  fin_cases k <;> simp [wittSubspaceDef_58]

private lemma mvpoly_poly_eq_lem_2304 (A B : ℤ) (w : Fin 2 → ℤ) (i : ℕ) :
    (fun k ↦ MvPolynomial.eval w (mvpolyPolyMvpolyDef_292 A B i k)) = (wittSubspaceDef_58 A B)^[i] w := by
  induction i with
  | zero =>
    funext k
    fin_cases k <;> simp [mvpolyPolyMvpolyDef_292]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact mvpoly_poly_eq_lem_1358 A B w (mvpolyPolyMvpolyDef_292 A B i)

private lemma mvpoly_poly_eq_lem_1374 (A B : ℤ) (w : Fin 2 → ℤ) (i : ℕ) (k : Fin 2) :
    MvPolynomial.eval w (mvpolyPolyMvpolyDef_292 A B i k) = (wittSubspaceDef_58 A B)^[i] w k :=
  congrFun (mvpoly_poly_eq_lem_2304 A B w i) k

private lemma matrix_linear_eq_lem_10730 (A B : ℤ) (v : Fin 2 → ℤ) :
    (fun k ↦ ((wittSubspaceDef_58 A B v k : ℤ) : ℝ)) = wittSubspaceDef_58 A B (fun k ↦ (v k : ℝ)) := by
  funext k
  fin_cases k <;> simp [wittSubspaceDef_58]

private lemma matrix_linear_eq_lem_11652 (A B : ℤ) (v : Fin 2 → ℤ) (i : ℕ) :
    (fun k ↦ (((wittSubspaceDef_58 A B)^[i] v k : ℤ) : ℝ)) = (wittSubspaceDef_58 A B)^[i] (fun k ↦ (v k : ℝ)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact matrix_linear_eq_lem_10730 A B _

private lemma matrix_linear_eq_lem_10038 (A B : ℤ) (v : Fin 2 → ℤ) (i : ℕ) (k : Fin 2) :
    (((wittSubspaceDef_58 A B)^[i] v k : ℤ) : ℝ) = (wittSubspaceDef_58 A B)^[i] (fun k ↦ (v k : ℝ)) k :=
  congrFun (matrix_linear_eq_lem_11652 A B v i) k

private lemma matrix_linear_eq_lem_8122 (A B g a b : ℤ) :
    wittSubspaceDef_58 A B ![a * g, b * g] = g ^ 4 • wittSubspaceDef_58 A B ![a, b] := by
  funext k
  fin_cases k <;> simp [wittSubspaceDef_58] <;> ring

private lemma matrix_linear_ne_zero_lem_708 (hC : IsCoprimeNeZeroPred2) {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0)
    {w : Fin 2 → ℤ} (hw : w ≠ 0) : wittSubspaceDef_58 A B w ≠ 0 := by
  have hg : 0 < Int.gcd (w 0) (w 1) := by
    rw [Nat.pos_iff_ne_zero, Ne, Int.gcd_eq_zero_iff]
    rintro ⟨h0, h1⟩
    apply hw
    funext k
    fin_cases k <;> simp [h0, h1]
  obtain ⟨g, a, b, hg0, hab, ha, hb⟩ := Int.exists_gcd_one' hg
  have hwe : w = ![a * g, b * g] := by
    funext k
    fin_cases k <;> simp [ha, hb]
  intro h0
  rw [hwe, matrix_linear_eq_lem_8122] at h0
  have h_le_hyp_7930 : ((g : ℤ)) ^ 4 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hg0.ne')
  have h1 : wittSubspaceDef_58 A B ![a, b] = 0 := by
    funext k
    have h := congrFun h0 k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
    exact (mul_eq_zero.mp h).resolve_left h_le_hyp_7930
  have log_height_le_lem_26 := hC A B hD a b (Int.isCoprime_iff_gcd_eq_one.mpr hab)
  rw [h1] at log_height_le_lem_26
  have h4 : (4 : ℤ) * wittSubspaceDef_222 A B = 0 := by simpa using log_height_le_lem_26
  exact hD (by linarith)

private lemma matrix_linear_ne_zero_lem_442 (hC : IsCoprimeNeZeroPred2) {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0)
    {w : Fin 2 → ℤ} (hw : w ≠ 0) (i : ℕ) : (wittSubspaceDef_58 A B)^[i] w ≠ 0 := by
  induction i with
  | zero => exact hw
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact matrix_linear_ne_zero_lem_708 hC hD ih

private lemma norm_ne_zero_lem_68 (w : Fin 2 → ℤ) : ‖(fun k ↦ (w k : ℝ))‖ = ‖w‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    rw [Int.norm_cast_real]
    exact norm_le_pi_norm w k
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro k
    simpa [Int.norm_eq_abs] using norm_le_pi_norm (fun k ↦ (w k : ℝ)) k

private lemma norm_exists_lem_6 {w : Fin 2 → ℤ} (hw : w ≠ 0) : 1 ≤ ‖(fun k ↦ (w k : ℝ))‖ := by
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra h
    exact hw (funext fun k ↦ not_not.mp fun hk ↦ h ⟨k, hk⟩)
  have h1 : (1 : ℝ) ≤ |(w k : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk
  calc (1 : ℝ) ≤ |(w k : ℝ)| := h1
    _ ≤ _ := by simpa using norm_le_pi_norm (fun k ↦ (w k : ℝ)) k

private lemma abs_le_lem_1584 {L : ℕ → ℝ} {c : ℝ} (h : ∀ i, 4 * L i ≤ L (i + 1) + c) :
    ∀ d i, 4 ^ d * L i ≤ L (i + d) + c * (4 ^ d - 1) / 3
  | 0, i => by simp
  | d + 1, i => by
    have h1 := abs_le_lem_1584 h d (i + 1)
    have h2 := h i
    rw [show i + 1 + d = i + (d + 1) by ring] at h1
    have h4 : (0 : ℝ) ≤ 4 ^ d := by positivity
    calc (4 : ℝ) ^ (d + 1) * L i = 4 ^ d * (4 * L i) := by ring
      _ ≤ 4 ^ d * (L (i + 1) + c) := mul_le_mul_of_nonneg_left h2 h4
      _ = 4 ^ d * L (i + 1) + 4 ^ d * c := by ring
      _ ≤ L (i + (d + 1)) + c * (4 ^ d - 1) / 3 + 4 ^ d * c := by linarith
      _ = L (i + (d + 1)) + c * (4 ^ (d + 1) - 1) / 3 := by ring

private lemma abs_le_lem_410 {L : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, 4 * L i ≤ L (i + 1) + c)
    {i m : ℕ} (core_arithmetic_eq_of_has_deriv_lem : i ≤ m) : 3 * L i ≤ 3 * 4 ^ i / 4 ^ m * L m + c := by
  have key := abs_le_lem_1584 h (m - i) i
  rw [Nat.add_sub_of_le core_arithmetic_eq_of_has_deriv_lem] at key
  have hm : (4 : ℝ) ^ m = 4 ^ i * 4 ^ (m - i) := by rw [← pow_add, Nat.add_sub_of_le core_arithmetic_eq_of_has_deriv_lem]
  have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) < 4 ^ i := by positivity
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < 4 ^ (m - i) := by positivity
  set q : ℝ := 4 ^ (m - i)
  have e : 3 * 4 ^ i / 4 ^ m * L m = 3 * L m / q := by
    rw [hm]
    field_simp
  have h2 : 3 * L i * q ≤ 3 * L m + c * q := by nlinarith
  rw [e, div_add' _ _ _ polynomial_rings_eq_lem_1442.ne', le_div_iff₀ polynomial_rings_eq_lem_1442]
  exact h2

private lemma abs_sum_mem_lem_28 (j : ℕ) : ∑ i : Fin j, (3 : ℝ) * 4 ^ (i : ℕ) = 4 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

private lemma matrix_linear_le_of_sum_lem_6 {L : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, 4 * L i ≤ L (i + 1) + c) {j m : ℕ} (hjm : j ≤ m) :
    ∑ i : Fin j, 3 * L i ≤ ((4 : ℝ) ^ j - 1) / 4 ^ m * L m + j * c := by
  calc ∑ i : Fin j, 3 * L i ≤ ∑ i : Fin j, (3 * 4 ^ (i : ℕ) / 4 ^ m * L m + c) :=
        Finset.sum_le_sum fun i _ ↦ abs_le_lem_410 hc h (by have := i.isLt; omega)
    _ = ((4 : ℝ) ^ j - 1) / 4 ^ m * L m + j * c := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, abs_sum_mem_lem_28]
        simp

private lemma abs_le_lem_2422 (A B : ℤ) (j : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ)
    (a b : Fin j → Fin 4) :
    |((matrixDef_144 A B j v a b : ℤ) : ℝ)| ≤
      ∏ i : Fin j, ‖(wittSubspaceDef_58 A B)^[(i : ℕ)] (fun k ↦ (v b k : ℝ))‖ ^ 3 := by
  have h_step_hyp_1538 : ((matrixDef_144 A B j v a b : ℤ) : ℝ) = ∏ i : Fin j,
      (wittSubspaceDef_58 A B)^[(i : ℕ)] (fun k ↦ (v b k : ℝ)) 0 ^ (a i : ℕ) *
      (wittSubspaceDef_58 A B)^[(i : ℕ)] (fun k ↦ (v b k : ℝ)) 1 ^ (3 - (a i : ℕ)) := by
    simp only [matrixDef_144, Matrix.of_apply, mvpolyPolyProdDef_4, map_prod, map_mul, map_pow,
      Int.cast_prod, Int.cast_mul, Int.cast_pow, mvpoly_poly_eq_lem_1374, matrix_linear_eq_lem_10038]
  rw [h_step_hyp_1538, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ ?_
  set x := (wittSubspaceDef_58 A B)^[(i : ℕ)] (fun k ↦ (v b k : ℝ))
  have h0 : |x 0| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm x 0)
  have h1 : |x 1| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm x 1)
  have ha : (a i : ℕ) + (3 - (a i : ℕ)) = 3 := by have := (a i).isLt; omega
  rw [abs_mul, abs_pow, abs_pow]
  calc |x 0| ^ (a i : ℕ) * |x 1| ^ (3 - (a i : ℕ)) ≤ ‖x‖ ^ (a i : ℕ) * ‖x‖ ^ (3 - (a i : ℕ)) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h0 _) (pow_le_pow_left₀ (abs_nonneg _) h1 _)
          (by positivity) (by positivity)
    _ = ‖x‖ ^ 3 := by rw [← pow_add, ha]

private lemma det_abs_le_of_matrix_lem_4 {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (R : n → ℝ)
    (hM : ∀ a b, |M a b| ≤ R b) : |M.det| ≤ (Fintype.card n).factorial * ∏ b, R b := by
  let abv : AbsoluteValue ℝ ℝ := AbsoluteValue.abs
  calc |M.det| = abv M.det := rfl
    _ = abv (∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ i, M (σ i) i) :=
        congr_arg abv (Matrix.det_apply _)
    _ ≤ ∑ σ : Equiv.Perm n, abv (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := abv.sum_le _ _
    _ = ∑ σ : Equiv.Perm n, ∏ i, abv (M (σ i) i) :=
        Finset.sum_congr rfl fun σ _ ↦ by rw [abv.map_units_int_smul, abv.map_prod]
    _ ≤ ∑ _σ : Equiv.Perm n, ∏ i, R i :=
        Finset.sum_le_sum fun σ _ ↦
          Finset.prod_le_prod₀ (fun i _ ↦ abv.nonneg _) fun i _ ↦ hM (σ i) i
    _ = (Fintype.card n).factorial * ∏ b, R b := by
        simp [Fintype.card_perm]
theorem matrix_linear_eq_lem_8086 : IsAbelianHeightsEqPred1052 := by
  intro val_fld_5594 hC A B hD j m v hjm core_arithmetic_eq_lem_15176
  set C : ℝ := (abelianHeightsDef_254 : ℝ)
  have h_step_hyp_40238 : 0 ≤ C := Nat.cast_nonneg _
  have matrix_eq_zero_lem_168 : 0 ≤ logAbsDef A B := Real.log_nonneg (le_max_of_le_right (by norm_num))
  have hc : 0 ≤ C * logAbsDef A B := mul_nonneg h_step_hyp_40238 matrix_eq_zero_lem_168
  have core_arithmetic_exists_lem_630 : ∀ u : Fin 2 → ℝ, u ≠ 0 →
      4 * Real.log ‖u‖ ≤ Real.log ‖wittSubspaceDef_58 A B u‖ + C * logAbsDef A B := by
    intro u hu
    have h1 := (abs_le.mp (val_fld_5594 A B hD u hu)).1
    linarith
  obtain ⟨x, hx⟩ : ∃ x : (Fin j → Fin 4) → ℕ → Fin 2 → ℝ,
      x = fun b i ↦ (wittSubspaceDef_58 A B)^[i] (fun k ↦ (v b k : ℝ)) := ⟨_, rfl⟩
  have hxe : ∀ b i, x b i = (wittSubspaceDef_58 A B)^[i] (fun k ↦ (v b k : ℝ)) := fun b i ↦ by rw [hx]
  have hx1 : ∀ b i, 1 ≤ ‖x b i‖ := by
    intro b i
    have h := norm_exists_lem_6 (matrix_linear_ne_zero_lem_442 hC hD (core_arithmetic_eq_lem_15176 b) i)
    rwa [matrix_linear_eq_lem_11652, ← hxe] at h
  have hL : ∀ b i, 4 * Real.log ‖x b i‖ ≤
      Real.log ‖x b (i + 1)‖ + C * logAbsDef A B := by
    intro b i
    have coeff_ne_zero_of_val_lem : x b i ≠ 0 := fun h ↦ by
      have h' := hx1 b i
      rw [h, norm_zero] at h'
      norm_num at h'
    have h := core_arithmetic_exists_lem_630 _ coeff_ne_zero_of_val_lem
    rwa [hxe b (i + 1), Function.iterate_succ_apply', ← hxe]
  have hR1 : ∀ b, 1 ≤ ∏ i : Fin j, ‖x b i‖ ^ 3 := fun b ↦ by
    calc (1 : ℝ) = ∏ _i : Fin j, (1 : ℝ) := by simp
      _ ≤ ∏ i : Fin j, ‖x b i‖ ^ 3 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦ one_le_pow₀ (hx1 b i)
  have h_lt_hyp_346 : ∀ b, 0 < ∏ i : Fin j, ‖x b i‖ ^ 3 := fun b ↦ one_pos.trans_le (hR1 b)
  have hcard : Fintype.card (Fin j → Fin 4) = 4 ^ j := by simp
  have diff_det_eq_of_matrix_lem_6 : |((matrixDef_144 A B j v).det : ℝ)| ≤
      ((4 ^ j).factorial : ℝ) * ∏ b, ∏ i : Fin j, ‖x b i‖ ^ 3 := by
    rw [Int.cast_det, ← hcard]
    refine det_abs_le_of_matrix_lem_4 _ (fun b ↦ ∏ i : Fin j, ‖x b i‖ ^ 3) fun a b ↦ ?_
    simp only [Matrix.map_apply, hxe]
    exact abs_le_lem_2422 A B j v a b
  have hk : (1 : ℝ) ≤ ((4 ^ j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have mvpoly_poly_tot_deg_le_lem_206 : (1 : ℝ) ≤ ∏ b, ∏ i : Fin j, ‖x b i‖ ^ 3 := by
    calc (1 : ℝ) = ∏ _b : Fin j → Fin 4, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun b _ ↦ hR1 b
  have diff_on_diff_exists_lem_8 : Real.log |((matrixDef_144 A B j v).det : ℝ)| ≤
      Real.log (((4 ^ j).factorial : ℝ) * ∏ b, ∏ i : Fin j, ‖x b i‖ ^ 3) := by
    rcases eq_or_ne ((matrixDef_144 A B j v).det : ℝ) 0 with h0 | h0
    · rw [h0, abs_zero, Real.log_zero]
      exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hk mvpoly_poly_tot_deg_le_lem_206)
    · exact Real.log_le_log (abs_pos.mpr h0) diff_det_eq_of_matrix_lem_6
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_prod (fun b _ ↦ (h_lt_hyp_346 b).ne')] at diff_on_diff_exists_lem_8
  refine diff_on_diff_exists_lem_8.trans (add_le_add le_rfl (Finset.sum_le_sum fun b _ ↦ ?_))
  rw [Real.log_prod (fun (i : Fin j) _ ↦ pow_ne_zero _ (one_pos.trans_le (hx1 b i)).ne')]
  simp only [Real.log_pow, Nat.cast_ofNat]
  have hs : ∑ i : Fin j, 3 * Real.log ‖x b i‖ ≤
      ((4 : ℝ) ^ j - 1) / 4 ^ m * Real.log ‖x b m‖ + j * (C * logAbsDef A B) :=
    matrix_linear_le_of_sum_lem_6 (L := fun i ↦ Real.log ‖x b i‖) hc (hL b) hjm
  have e : ‖x b m‖ = ‖(wittSubspaceDef_58 A B)^[m] (v b)‖ := by
    rw [hxe, ← matrix_linear_eq_lem_11652, norm_ne_zero_lem_68]
  have hj : (0 : ℝ) ≤ j * (C * logAbsDef A B) := mul_nonneg (Nat.cast_nonneg _) hc
  rw [e] at hs
  linarith

end Corollaries
