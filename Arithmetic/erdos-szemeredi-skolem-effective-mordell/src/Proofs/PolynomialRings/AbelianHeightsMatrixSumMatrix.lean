module
public import Proofs.ConvexMeasure.AbelianHeightsConvexMeasureNs624

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

namespace CombinatoricsGraphNs166

variable {g : ℕ}

def matrixSumMatrixDef_14 (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ) : ℝ :=
  ∑ j, ∑ k, u j * (τ j k).im * u k

theorem polynomial_rings_eq_of_matrix_lem_86 (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ) :
    matrixSumMatrixDef_14 τ u = star u ⬝ᵥ ((τ.map Complex.im) *ᵥ u) := by
  simp only [matrixSumMatrixDef_14, dotProduct, mulVec, Matrix.map_apply, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem polynomial_rings_eq_of_matrix_lem_40 (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) (u : Fin g → ℝ) :
    matrixSumMatrixDef_14 τ (r • u) = r ^ 2 * matrixSumMatrixDef_14 τ u := by
  simp only [matrixSumMatrixDef_14, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem norm_sum_le_lem_16 (u : Fin g → ℝ) : ∑ j, u j ^ 2 ≤ g * ‖u‖ ^ 2 := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin g)), u j ^ 2 ≤ ‖u‖ ^ 2 := by
    intro j _
    have h1 : ‖u j‖ ≤ ‖u‖ := norm_le_pi_norm u j
    rw [Real.norm_eq_abs] at h1
    rw [← sq_abs (u j)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc ∑ j, u j ^ 2 ≤ ∑ _j : Fin g, ‖u‖ ^ 2 := Finset.sum_le_sum h
    _ = g * ‖u‖ ^ 2 := by simp

theorem sum_le_of_matrix_lem_30 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    ∃ l : ℝ, 0 < l ∧ ∀ u : Fin g → ℝ,
      l * ∑ j, u j ^ 2 ≤ ∑ j, ∑ k, u j * (τ j k).im * u k := by
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    exact ⟨1, one_pos, fun u => by simp⟩
  have hpos : ∀ u : Fin g → ℝ, u ≠ 0 → 0 < matrixSumMatrixDef_14 τ u := by
    intro u hu
    rw [polynomial_rings_eq_of_matrix_lem_86]
    exact hτ.2.dotProduct_mulVec_pos hu
  have hcont : Continuous (matrixSumMatrixDef_14 τ) := by
    unfold matrixSumMatrixDef_14
    fun_prop
  have coeff_ne_zero_of_val_lem : (Metric.sphere (0 : Fin g → ℝ) 1).Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
    simp [pi_norm_const]
  obtain ⟨u₀, h_ne_zero_hyp_810, artin_galois_exists_of_submodule_matrix_lem⟩ :=
    (isCompact_sphere (0 : Fin g → ℝ) 1).exists_isMinOn coeff_ne_zero_of_val_lem hcont.continuousOn
  have h_ne_zero_hyp_252 : u₀ ≠ 0 := by
    rintro rfl
    simp at h_ne_zero_hyp_810
  set m := matrixSumMatrixDef_14 τ u₀ with hm
  have h_lt_hyp_344 : 0 < m := hpos u₀ h_ne_zero_hyp_252
  have h_lt_hyp_1018 : (0 : ℝ) < g := by exact_mod_cast hg
  refine ⟨m / g, div_pos h_lt_hyp_344 h_lt_hyp_1018, fun u => ?_⟩
  change m / g * ∑ j, u j ^ 2 ≤ matrixSumMatrixDef_14 τ u
  by_cases hu : u = 0
  · subst hu
    simp [matrixSumMatrixDef_14]
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have core_arithmetic_eq_lem_15176 : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have h1 : m ≤ matrixSumMatrixDef_14 τ (‖u‖⁻¹ • u) := artin_galois_exists_of_submodule_matrix_lem core_arithmetic_eq_lem_15176
  have h2 : matrixSumMatrixDef_14 τ u = ‖u‖ ^ 2 * matrixSumMatrixDef_14 τ (‖u‖⁻¹ • u) := by
    rw [polynomial_rings_eq_of_matrix_lem_40, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]
  have h3 := norm_sum_le_lem_16 u
  rw [h2]
  calc m / g * ∑ j, u j ^ 2 ≤ m / g * (g * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (div_pos h_lt_hyp_344 h_lt_hyp_1018).le
    _ = ‖u‖ ^ 2 * m := by field_simp
    _ ≤ ‖u‖ ^ 2 * matrixSumMatrixDef_14 τ (‖u‖⁻¹ • u) := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem matrix_linear_prop_of_abs_prod_lem {g : ℕ} (h : Fin g → ℤ → ℝ) (h0 : ∀ j n, 0 ≤ h j n)
    (hs : ∀ j, Summable (h j)) : Summable (fun n : Fin g → ℤ => ∏ j, h j (n j)) := by
  induction g with
  | zero => exact (hasSum_fintype _).summable
  | succ g ih =>
    have h_prod_mem_hyp_4 := ih (fun j => h j.succ) (fun j n => h0 _ n) (fun j => hs _)
    have mvpoly_poly_tot_deg_le_lem_206 := Summable.mul_of_nonneg (hs 0) h_prod_mem_hyp_4 (fun n => h0 0 n)
      (fun n => Finset.prod_nonneg fun j _ => h0 _ _)
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    refine mvpoly_poly_tot_deg_le_lem_206.congr fun x => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem exp_eq_lem_18 {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Summable (fun n : ℤ => Real.exp (-(c * ((n : ℝ) + a) ^ 2))) := by
  have hT : 0 < c / Real.pi := div_pos hc Real.pi_pos
  refine (summable_pow_mul_jacobiTheta₂_term_bound (|a| * c / Real.pi) hT 0).of_nonneg_of_le
    (fun n => (Real.exp_pos _).le) fun n => ?_
  simp only [pow_zero, one_mul]
  rw [Real.exp_le_exp, Int.cast_abs]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have key : -Real.pi * (c / Real.pi * (n : ℝ) ^ 2 - 2 * (|a| * c / Real.pi) * |(n : ℝ)|) =
      -(c * ((n : ℝ) ^ 2 - 2 * |a| * |(n : ℝ)|)) := by
    field_simp
  rw [key, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have h1 : -(|a| * |(n : ℝ)|) ≤ a * n := by
    rw [← abs_mul]
    exact neg_abs_le _
  nlinarith [sq_nonneg a]

theorem exp_sum_eq_lem_4 {l : ℝ} (hl : 0 < l) (α : Fin g → ℝ) :
    Summable (fun n : Fin g → ℤ => (1 + ∑ j, ((n j : ℝ) + α j) ^ 2) *
      Real.exp (-(l * ∑ j, ((n j : ℝ) + α j) ^ 2))) := by
  have hbase : Summable (fun n : Fin g → ℤ => ∏ j, Real.exp (-(l / 2 * ((n j : ℝ) + α j) ^ 2))) :=
    matrix_linear_prop_of_abs_prod_lem (fun j n => Real.exp (-(l / 2 * ((n : ℝ) + α j) ^ 2)))
      (fun _ _ => (Real.exp_pos _).le) fun j => exp_eq_lem_18 (half_pos hl) (α j)
  refine (hbase.mul_left (1 + 2 / l)).of_nonneg_of_le (fun n => ?_) fun n => ?_
  · have : 0 ≤ ∑ j, ((n j : ℝ) + α j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  · rw [← Real.exp_sum]
    set s := ∑ j, ((n j : ℝ) + α j) ^ 2 with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum : ∑ j, -(l / 2 * ((n j : ℝ) + α j) ^ 2) = -(l / 2 * s) := by
      rw [hs, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [hsum]
    have e1 : Real.exp (-(l * s)) = Real.exp (-(l / 2 * s)) * Real.exp (-(l / 2 * s)) := by
      rw [← Real.exp_add]
      ring_nf
    have e2 : l / 2 * s ≤ Real.exp (l / 2 * s) := by
      have := Real.add_one_le_exp (l / 2 * s)
      linarith
    have matrix_linear_eq_lem_9940 : s * Real.exp (-(l / 2 * s)) ≤ 2 / l := by
      have hx : Real.exp (l / 2 * s) * Real.exp (-(l / 2 * s)) = 1 := by
        rw [← Real.exp_add]; simp
      have : l / 2 * s * Real.exp (-(l / 2 * s)) ≤ 1 := by
        calc l / 2 * s * Real.exp (-(l / 2 * s))
            ≤ Real.exp (l / 2 * s) * Real.exp (-(l / 2 * s)) :=
              mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
          _ = 1 := hx
      rw [le_div_iff₀ hl]
      nlinarith
    have matrix_linear_eq_lem_662 : Real.exp (-(l / 2 * s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ l / 2 * s := by positivity
      linarith
    rw [e1]
    have hE := Real.exp_pos (-(l / 2 * s))
    nlinarith [mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 hE.le, mul_le_mul_of_nonneg_right matrix_linear_eq_lem_662 hE.le]

def IsSumEqPred28 (p : matrixDef_580 g) : ℤ := if p.1.1 = p.1.2 then 1 else 2

theorem sum_eq_lem_922 {R : Type*} [CommRing R] (f : Fin g → Fin g → R)
    (hf : ∀ j k, f j k = f k j) :
    ∑ p : matrixDef_580 g, (IsSumEqPred28 p : R) * f p.1.1 p.1.2 = ∑ j, ∑ k, f j k := by
  rw [← Fintype.sum_prod_type']
  have h1 : ∑ p : matrixDef_580 g, (IsSumEqPred28 p : R) * f p.1.1 p.1.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 ≤ q.2),
        ((if q.1 = q.2 then 1 else 2 : ℤ) : R) * f q.1 q.2 := by
    rw [Finset.sum_subtype (Finset.univ.filter (fun q : Fin g × Fin g => q.1 ≤ q.2))
      (p := fun q => q.1 ≤ q.2) (by simp)]
    rfl
  rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin g × Fin g => q.1 ≤ q.2)]
  have h2 : ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => ¬ q.1 ≤ q.2), f q.1 q.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 < q.2), f q.1 q.2 := by
    refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;> simp [hf]
  have h3 : ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 < q.2), f q.1 q.2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin g × Fin g => q.1 ≤ q.2),
        (if q.1 = q.2 then 0 else f q.1 q.2) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : q.1 = q.2
    · simp [h]
    · simp [h, lt_iff_le_and_ne]
  rw [h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> push_cast <;> ring

def polynomialRingsDef_1180 {M : ℕ} (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

def polynomialRingsDef_948 {M : ℕ} (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) : matrixDef_580 g → ℤ :=
  fun p => IsSumEqPred28 p * polynomialRingsDef_1180 c n p.1.1 * polynomialRingsDef_1180 c n p.1.2

theorem polynomial_rings_prop_lem_1434 {M : ℕ} (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) :
    ConvexMeasureNs624 (polynomialRingsDef_948 c n) := by
  intro x
  have h := sum_eq_lem_922 (R := ℝ)
    (fun j k => (polynomialRingsDef_1180 c n j : ℝ) * x j * ((polynomialRingsDef_1180 c n k : ℝ) * x k))
    (fun j k => by ring)
  have h2 : ∑ p : matrixDef_580 g, (polynomialRingsDef_948 c n p : ℝ) * x p.1.1 * x p.1.2 =
      (∑ j, (polynomialRingsDef_1180 c n j : ℝ) * x j) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, ← h]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [polynomialRingsDef_948]
    push_cast
    ring
  rw [h2]
  positivity

def matrixDef_408 {M : ℕ} (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) (j : Fin g) : ℝ :=
  n j + ((c.1 j : ℕ) : ℝ) / M

theorem matrix_linear_eq_lem_13964 {M : ℕ} (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) :
    matrixSumDef_22 c n = fun j => ((matrixDef_408 c n j : ℝ) : ℂ) := by
  funext j
  simp [matrixSumDef_22, matrixDef_408]

theorem polynomial_rings_eq_lem_3824 {M : ℕ} (hM : 0 < M) (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ)
    (j : Fin g) : ((polynomialRingsDef_1180 c n j : ℤ) : ℂ) = M * matrixSumDef_22 c n j := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [polynomialRingsDef_1180, matrixSumDef_22]
  push_cast
  field_simp

theorem polynomial_rings_eq_of_matrix_lem_190 {M : ℕ} (hM : 0 < M) (c : CoreArithmeticNs3768 g M)
    (n : Fin g → ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    matrixDef_110 (2 * M ^ 2) (polynomialRingsDef_948 c n) τ =
      exp (Real.pi * I * (matrixSumDef_22 c n ⬝ᵥ τ *ᵥ matrixSumDef_22 c n)) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h := sum_eq_lem_922 (R := ℂ)
    (fun j k => (polynomialRingsDef_1180 c n j : ℂ) * τ j k * polynomialRingsDef_1180 c n k)
    (fun j k => by rw [hτ.apply j k]; ring)
  have hsum : ∑ p : matrixDef_580 g, (polynomialRingsDef_948 c n p : ℂ) * τ p.1.1 p.1.2 =
      (M : ℂ) ^ 2 * (matrixSumDef_22 c n ⬝ᵥ τ *ᵥ matrixSumDef_22 c n) := by
    calc ∑ p : matrixDef_580 g, (polynomialRingsDef_948 c n p : ℂ) * τ p.1.1 p.1.2
        = ∑ p : matrixDef_580 g, (IsSumEqPred28 p : ℂ) * ((polynomialRingsDef_1180 c n p.1.1 : ℂ) *
            τ p.1.1 p.1.2 * polynomialRingsDef_1180 c n p.1.2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [polynomialRingsDef_948]
          push_cast
          ring
      _ = ∑ j, ∑ k, (polynomialRingsDef_1180 c n j : ℂ) * τ j k * polynomialRingsDef_1180 c n k := h
      _ = (M : ℂ) ^ 2 * (matrixSumDef_22 c n ⬝ᵥ τ *ᵥ matrixSumDef_22 c n) := by
          simp only [polynomial_rings_eq_lem_3824 hM, dotProduct, mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          ring
  unfold matrixDef_110
  rw [hsum]
  congr 1
  push_cast
  field_simp

def IsPolynomialRingsLtPred26 {M : ℕ} (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) : ℂ :=
  exp (2 * Real.pi * I * (matrixSumDef_22 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M))

theorem polynomial_rings_prop_lem_1854 {M : ℕ} (hM : 0 < M) (c : CoreArithmeticNs3768 g M)
    (n : Fin g → ℤ) : IsAlgebraic ℚ (IsPolynomialRingsLtPred26 c n) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have key : ((M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I *
      (matrixSumDef_22 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M)) =
      ((∑ j, polynomialRingsDef_1180 c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    simp only [dotProduct, polynomialRingsDef_1180, matrixSumDef_22, Finset.mul_sum]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have deriv_coeff_nat_deg_le_lem_6 : IsPolynomialRingsLtPred26 c n ^ (M ^ 2) = 1 := by
    rw [IsPolynomialRingsLtPred26, ← Complex.exp_nat_mul, key, Complex.exp_int_mul_two_pi_mul_I]
  refine ⟨Polynomial.X ^ (M ^ 2) - Polynomial.C 1,
    Polynomial.X_pow_sub_C_ne_zero (by positivity) 1, ?_⟩
  simp [deriv_coeff_nat_deg_le_lem_6]

theorem norm_eq_lem_132 {M : ℕ} (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) :
    ‖IsPolynomialRingsLtPred26 c n‖ = 1 := by
  have h : (matrixSumDef_22 c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M) =
      ((∑ j, matrixDef_408 c n j * (((c.2 j : ℕ) : ℝ) / M) : ℝ) : ℂ) := by
    rw [matrix_linear_eq_lem_13964]
    simp [dotProduct]
  rw [IsPolynomialRingsLtPred26, h, Complex.norm_exp]
  simp

theorem torus_fourier_eq_of_matrix_lem_12 (τ : Matrix (Fin g) (Fin g) ℂ) (r : Fin g → ℝ) :
    ((fun j => (r j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (r j : ℂ)).im =
      ∑ j, ∑ k, r j * (τ j k).im * r k := by
  simp only [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.mul_im]
  ring

theorem sum_eq_of_matrix_lem_12 {M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c : CoreArithmeticNs3768 g M) :
    matrixDef_668 M τ c = ∑' n : Fin g → ℤ,
      exp (Real.pi * I * (matrixSumDef_22 c n ⬝ᵥ τ *ᵥ matrixSumDef_22 c n)) * IsPolynomialRingsLtPred26 c n := by
  simp only [matrixDef_668, matrixDef_362, IsPolynomialRingsLtPred26, Pi.zero_apply, zero_add,
    ← Complex.exp_add]
  rfl

theorem sum_prop_lem_4 {N : Type*} (hN : Finite N) (d : N → ℂ)
    (hd : ∀ n, IsAlgebraic ℚ (d n)) : IsAlgebraic ℚ (∑' n, d n) := by
  have := Fintype.ofFinite N
  rw [tsum_fintype, convex_measure_iff_lem_336]
  exact Subalgebra.sum_mem _ fun n _ => convex_measure_iff_lem_336.mp (hd n)

theorem abs_eq_lem_958 {M : ℕ} (hM : 0 < M) (c : CoreArithmeticNs3768 g M)
    (T : matrixDef_580 g → ℤ) : Set.Finite {n : Fin g → ℤ | polynomialRingsDef_948 c n = T} := by
  let B : Fin g → ℤ := fun j => T ⟨(j, j), le_rfl⟩
  refine (Fintype.piFinset fun j => Finset.Icc (-B j) (B j)).finite_toSet.subset ?_
  intro n hn
  change polynomialRingsDef_948 c n = T at hn
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_coe]
  intro j
  have hdiag : polynomialRingsDef_1180 c n j * polynomialRingsDef_1180 c n j = B j := by
    simp [B, ← hn, polynomialRingsDef_948, IsSumEqPred28]
  have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := by positivity
  have haM : ((c.1 j : ℕ) : ℤ) < M := by exact_mod_cast (c.1 j).isLt
  have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hM
  have hsq : n j * n j ≤ B j := by
    rw [← hdiag]
    simp only [polynomialRingsDef_1180]
    rcases le_or_gt 0 (n j) with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr hM1) h]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hM1) (show (0 : ℤ) ≤ -n j - 1 by omega)]
  have h1 := Int.le_self_sq (n j)
  have h2 := Int.le_self_sq (-n j)
  constructor <;> nlinarith

theorem exp_norm_le_of_matrix_lem_14 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {l : ℝ}
    (hl : ∀ u : Fin g → ℝ, l * ∑ j, u j ^ 2 ≤ ∑ j, ∑ k, u j * (τ j k).im * u k)
    (c : CoreArithmeticNs3768 g M) (n : Fin g → ℤ) :
    ‖exp (Real.pi * I * (matrixSumDef_22 c n ⬝ᵥ τ *ᵥ matrixSumDef_22 c n))‖ ≤
      Real.exp (-(Real.pi * l * ∑ j, matrixDef_408 c n j ^ 2)) := by
  rw [Complex.norm_exp, matrix_linear_eq_lem_13964]
  refine Real.exp_le_exp.mpr ?_
  have h := hl (matrixDef_408 c n)
  have core_arithmetic_eq_of_has_deriv_lem_2 : (Real.pi * I * ((fun j => (matrixDef_408 c n j : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (matrixDef_408 c n j : ℂ))).re =
      -(Real.pi * ∑ j, ∑ k, matrixDef_408 c n j * (τ j k).im * matrixDef_408 c n k) := by
    rw [← torus_fourier_eq_of_matrix_lem_12]
    simp [Complex.mul_re]
  rw [core_arithmetic_eq_of_has_deriv_lem_2]
  nlinarith [Real.pi_pos]

theorem exp_sum_eq_lem_2 {M : ℕ} {l : ℝ} (hl : 0 < l) (c : CoreArithmeticNs3768 g M) :
    Summable fun n : Fin g → ℤ => (1 + ∑ j, matrixDef_408 c n j ^ 2) *
      Real.exp (-(Real.pi * l * ∑ j, matrixDef_408 c n j ^ 2)) :=
  exp_sum_eq_lem_4 (mul_pos Real.pi_pos hl) (fun j => ((c.1 j : ℕ) : ℝ) / M)

theorem polynomial_rings_exists_lem_326 {M : ℕ} (hM : 0 < M) (c : CoreArithmeticNs3768 g M) :
    ∃ e, PolynomialRingsNs2194 (2 * M ^ 2) e (fun τ => matrixDef_668 M τ c) := by
  refine ⟨fun T => ∑' n : {n // polynomialRingsDef_948 c n = T}, IsPolynomialRingsLtPred26 c n, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨⟨n, hn⟩⟩ : Nonempty {n // polynomialRingsDef_948 c n = T} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hT tsum_empty
    rw [← hn]
    exact polynomial_rings_prop_lem_1434 c n
  · intro T
    exact sum_prop_lem_4 (abs_eq_lem_958 hM c T).to_subtype _
      fun n => polynomial_rings_prop_lem_1854 hM c n
  · intro τ hτ
    obtain ⟨l, h_ne_zero_hyp_608, hl⟩ := sum_le_of_matrix_lem_30 hτ
    have h_abs_hyp_36 : ∀ n, IsPolynomialRingsLtPred26 c n * matrixDef_110 (2 * M ^ 2) (polynomialRingsDef_948 c n) τ =
        exp (Real.pi * I * (matrixSumDef_22 c n ⬝ᵥ τ *ᵥ matrixSumDef_22 c n)) * IsPolynomialRingsLtPred26 c n := by
      intro n
      rw [polynomial_rings_eq_of_matrix_lem_190 hM c n hτ.1, mul_comm]
    have hs : Summable fun n => ‖IsPolynomialRingsLtPred26 c n * matrixDef_110 (2 * M ^ 2)
        (polynomialRingsDef_948 c n) τ‖ := by
      refine (exp_sum_eq_lem_2 h_ne_zero_hyp_608 c).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun n => ?_
      rw [h_abs_hyp_36, norm_mul, norm_eq_lem_132, mul_one]
      refine (exp_norm_le_of_matrix_lem_14 hl c n).trans ?_
      have h0 : 0 ≤ ∑ j, matrixDef_408 c n j ^ 2 := by positivity
      nlinarith [Real.exp_pos (-(Real.pi * l * ∑ j, matrixDef_408 c n j ^ 2))]
    refine has_sum_norm_eq_of_matrix_lem_2 _ _ τ hs ?_
    show HasSum _ (matrixDef_668 M τ c)
    rw [sum_eq_of_matrix_lem_12]
    simp only [h_abs_hyp_36] at hs ⊢
    exact hs.of_norm.hasSum

theorem combinatorics_graph_eq_lem_616 (p : matrixDef_580 g) (u : Fin g → ℂ) :
    u ⬝ᵥ matrixDef_632 p *ᵥ u = 2 * u p.1.1 * u p.1.2 := by
  simp only [matrixDef_632, add_mulVec, dotProduct_add]
  simp [dotProduct, mulVec, Matrix.single_apply, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq]
  ring

theorem polynomial_rings_eq_of_matrix_lem_130 (τ D : Matrix (Fin g) (Fin g) ℂ) (t : ℂ) (u : Fin g → ℂ) :
    u ⬝ᵥ (τ + t • D) *ᵥ u = u ⬝ᵥ τ *ᵥ u + t * (u ⬝ᵥ D *ᵥ u) := by
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem abs_sum_le_lem_206 (r : Fin g → ℝ) (j k : Fin g) : |r j * r k| ≤ ∑ i, r i ^ 2 := by
  have hj : r j ^ 2 ≤ ∑ i, r i ^ 2 :=
    Finset.single_le_sum (f := fun i => r i ^ 2) (fun i _ => sq_nonneg (r i)) (Finset.mem_univ j)
  have hk : r k ^ 2 ≤ ∑ i, r i ^ 2 :=
    Finset.single_le_sum (f := fun i => r i ^ 2) (fun i _ => sq_nonneg (r i)) (Finset.mem_univ k)
  rw [abs_mul]
  nlinarith [sq_nonneg (|r j| - |r k|), sq_abs (r j), sq_abs (r k)]

theorem polynomial_rings_prop_lem_838 {M : ℕ} (hM : 0 < M) (c : CoreArithmeticNs3768 g M)
    (n : Fin g → ℤ) (j k : Fin g) : IsAlgebraic ℚ (matrixSumDef_22 c n j * matrixSumDef_22 c n k) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : algebraMap ℚ ℂ ((M : ℚ) ^ 2)⁻¹ = ((M : ℂ) ^ 2)⁻¹ := by simp
  have h : matrixSumDef_22 c n j * matrixSumDef_22 c n k = ((polynomialRingsDef_1180 c n j * polynomialRingsDef_1180 c n k : ℤ) :
      ℂ) * algebraMap ℚ ℂ ((M : ℚ) ^ 2)⁻¹ := by
    rw [hq]
    push_cast
    rw [polynomial_rings_eq_lem_3824 hM, polynomial_rings_eq_lem_3824 hM]
    field_simp
  rw [h, convex_measure_iff_lem_336]
  exact Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.algebraMap_mem _ _)

theorem has_sum_eq_of_matrix_lem {M : ℕ} (c : CoreArithmeticNs3768 g M) (p : matrixDef_580 g)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    HasSum (fun n : Fin g → ℤ => matrixSumDef_22 c n p.1.1 * matrixSumDef_22 c n p.1.2 *
      (exp (Real.pi * I * (matrixSumDef_22 c n ⬝ᵥ τ *ᵥ matrixSumDef_22 c n)) * IsPolynomialRingsLtPred26 c n))
      (matrixDef_464 M τ c p) := by
  obtain ⟨l, h_ne_zero_hyp_608, hl⟩ := sum_le_of_matrix_lem_30 hτ
  set D := matrixDef_632 p
  let F : (Fin g → ℤ) → ℂ → ℂ := fun n t =>
    exp (Real.pi * I * (matrixSumDef_22 c n ⬝ᵥ (τ + t • D) *ᵥ matrixSumDef_22 c n)) * IsPolynomialRingsLtPred26 c n
  have hF : ∀ n, F n = fun t => exp (Real.pi * I * ((matrixSumDef_22 c n ⬝ᵥ τ *ᵥ matrixSumDef_22 c n) +
      t * (2 * matrixSumDef_22 c n p.1.1 * matrixSumDef_22 c n p.1.2))) * IsPolynomialRingsLtPred26 c n := by
    intro n
    funext t
    simp only [F, polynomial_rings_eq_of_matrix_lem_130, D, combinatorics_graph_eq_lem_616]
  have hderiv : ∀ n, HasDerivAt (F n) (exp (Real.pi * I * (matrixSumDef_22 c n ⬝ᵥ τ *ᵥ
      matrixSumDef_22 c n)) * (Real.pi * I * (2 * matrixSumDef_22 c n p.1.1 * matrixSumDef_22 c n p.1.2)) *
      IsPolynomialRingsLtPred26 c n) 0 := by
    intro n
    rw [hF n]
    have hG := (((hasDerivAt_id (0 : ℂ)).mul_const
      (2 * matrixSumDef_22 c n p.1.1 * matrixSumDef_22 c n p.1.2)).const_add
      (matrixSumDef_22 c n ⬝ᵥ τ *ᵥ matrixSumDef_22 c n)).const_mul ((Real.pi : ℂ) * I)
    have := (hG.cexp).mul_const (IsPolynomialRingsLtPred26 c n)
    simpa using this
  have hbound : ∀ n, ∀ t ∈ Metric.ball (0 : ℂ) (l / 4), ‖F n t‖ ≤
      (1 + ∑ j, matrixDef_408 c n j ^ 2) *
        Real.exp (-(Real.pi * (l / 2) * ∑ j, matrixDef_408 c n j ^ 2)) := by
    intro n t ht
    rw [mem_ball_zero_iff] at ht
    have hS : 0 ≤ ∑ j, matrixDef_408 c n j ^ 2 := by positivity
    have hB := abs_sum_le_lem_206 (matrixDef_408 c n) p.1.1 p.1.2
    have hq := hl (matrixDef_408 c n)
    have hti : |t.im| ≤ ‖t‖ := Complex.abs_im_le_norm t
    have core_arithmetic_eq_of_has_deriv_lem_2 : (Real.pi * I * ((matrixSumDef_22 c n ⬝ᵥ τ *ᵥ matrixSumDef_22 c n) +
        t * (2 * matrixSumDef_22 c n p.1.1 * matrixSumDef_22 c n p.1.2))).re =
        -(Real.pi * ((∑ j, ∑ k, matrixDef_408 c n j * (τ j k).im * matrixDef_408 c n k) +
          t.im * (2 * (matrixDef_408 c n p.1.1 * matrixDef_408 c n p.1.2)))) := by
      rw [matrix_linear_eq_lem_13964, ← torus_fourier_eq_of_matrix_lem_12]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.re_ofNat,
        Complex.im_ofNat]
      ring
    rw [hF n, norm_mul, norm_eq_lem_132, mul_one, Complex.norm_exp, core_arithmetic_eq_of_has_deriv_lem_2]
    have mvpoly_poly_tot_deg_le_lem_206 : -(‖t‖ * (2 * |matrixDef_408 c n p.1.1 * matrixDef_408 c n p.1.2|)) ≤
        t.im * (2 * (matrixDef_408 c n p.1.1 * matrixDef_408 c n p.1.2)) := by
      have := abs_mul t.im (2 * (matrixDef_408 c n p.1.1 * matrixDef_408 c n p.1.2))
      have h2 := neg_abs_le (t.im * (2 * (matrixDef_408 c n p.1.1 * matrixDef_408 c n p.1.2)))
      rw [this, abs_mul, abs_two] at h2
      nlinarith [abs_nonneg (matrixDef_408 c n p.1.1 * matrixDef_408 c n p.1.2)]
    have matrix_linear_eq_lem_5150 : Real.exp (-(Real.pi * ((∑ j, ∑ k, matrixDef_408 c n j * (τ j k).im *
        matrixDef_408 c n k) + t.im * (2 * (matrixDef_408 c n p.1.1 * matrixDef_408 c n p.1.2))))) ≤
        Real.exp (-(Real.pi * (l / 2) * ∑ j, matrixDef_408 c n j ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hnorm : ‖t‖ * (2 * |matrixDef_408 c n p.1.1 * matrixDef_408 c n p.1.2|) ≤
          l / 2 * ∑ j, matrixDef_408 c n j ^ 2 := by
        have := norm_nonneg t
        nlinarith [abs_nonneg (matrixDef_408 c n p.1.1 * matrixDef_408 c n p.1.2)]
      nlinarith [Real.pi_pos]
    refine matrix_linear_eq_lem_5150.trans ?_
    nlinarith [Real.exp_pos (-(Real.pi * (l / 2) * ∑ j, matrixDef_408 c n j ^ 2))]
  have hdiff : ∀ n, Differentiable ℂ (F n) := by
    intro n
    rw [hF n]
    fun_prop
  have hsum := hasSum_deriv_of_summable_norm (exp_sum_eq_lem_2 (half_pos h_ne_zero_hyp_608) c)
    (fun n => (hdiff n).differentiableOn) Metric.isOpen_ball hbound
    (Metric.mem_ball_self (by positivity : (0 : ℝ) < l / 4))
  have h_sum_eq_hyp_52 : (fun w => ∑' n, F n w) = fun t => matrixDef_668 M (τ + t • D) c := by
    funext t
    rw [sum_eq_of_matrix_lem_12]
  rw [h_sum_eq_hyp_52] at hsum
  have h2 := hsum.div_const (2 * Real.pi * I)
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  convert h2 using 1
  all_goals first
    | rfl
    | (funext n
       rw [(hderiv n).deriv]
       field_simp)

theorem polynomial_rings_exists_lem_172 {M : ℕ} (hM : 0 < M) (c : CoreArithmeticNs3768 g M)
    (p : matrixDef_580 g) :
    ∃ e, PolynomialRingsNs2194 (2 * M ^ 2) e (fun τ => matrixDef_464 M τ c p) := by
  refine ⟨fun T => ∑' n : {n // polynomialRingsDef_948 c n = T},
    matrixSumDef_22 c n p.1.1 * matrixSumDef_22 c n p.1.2 * IsPolynomialRingsLtPred26 c n, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨⟨n, hn⟩⟩ : Nonempty {n // polynomialRingsDef_948 c n = T} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hT tsum_empty
    rw [← hn]
    exact polynomial_rings_prop_lem_1434 c n
  · intro T
    refine sum_prop_lem_4 (abs_eq_lem_958 hM c T).to_subtype _
      fun n => ?_
    rw [convex_measure_iff_lem_336]
    exact Subalgebra.mul_mem _
      (convex_measure_iff_lem_336.mp (polynomial_rings_prop_lem_838 hM c n _ _))
      (convex_measure_iff_lem_336.mp (polynomial_rings_prop_lem_1854 hM c n))
  · intro τ hτ
    obtain ⟨l, h_ne_zero_hyp_608, hl⟩ := sum_le_of_matrix_lem_30 hτ
    have h_abs_hyp_36 : ∀ n, matrixSumDef_22 c n p.1.1 * matrixSumDef_22 c n p.1.2 * IsPolynomialRingsLtPred26 c n *
        matrixDef_110 (2 * M ^ 2) (polynomialRingsDef_948 c n) τ =
        matrixSumDef_22 c n p.1.1 * matrixSumDef_22 c n p.1.2 *
          (exp (Real.pi * I * (matrixSumDef_22 c n ⬝ᵥ τ *ᵥ matrixSumDef_22 c n)) * IsPolynomialRingsLtPred26 c n) := by
      intro n
      rw [polynomial_rings_eq_of_matrix_lem_190 hM c n hτ.1]
      ring
    have hs : Summable fun n => ‖matrixSumDef_22 c n p.1.1 * matrixSumDef_22 c n p.1.2 * IsPolynomialRingsLtPred26 c n *
        matrixDef_110 (2 * M ^ 2) (polynomialRingsDef_948 c n) τ‖ := by
      refine (exp_sum_eq_lem_2 h_ne_zero_hyp_608 c).of_nonneg_of_le (fun _ => norm_nonneg _)
        fun n => ?_
      have hw : ‖matrixSumDef_22 c n p.1.1 * matrixSumDef_22 c n p.1.2‖ =
          |matrixDef_408 c n p.1.1 * matrixDef_408 c n p.1.2| := by
        rw [matrix_linear_eq_lem_13964]
        simp [abs_mul]
      rw [h_abs_hyp_36, norm_mul _ (exp _ * IsPolynomialRingsLtPred26 c n), hw, norm_mul, norm_eq_lem_132, mul_one]
      have hB := abs_sum_le_lem_206 (matrixDef_408 c n) p.1.1 p.1.2
      have hE := exp_norm_le_of_matrix_lem_14 hl c n
      have hS : 0 ≤ ∑ j, matrixDef_408 c n j ^ 2 := by positivity
      have hN := norm_nonneg (exp (Real.pi * I * (matrixSumDef_22 c n ⬝ᵥ τ *ᵥ matrixSumDef_22 c n)))
      calc |matrixDef_408 c n p.1.1 * matrixDef_408 c n p.1.2| *
            ‖exp (Real.pi * I * (matrixSumDef_22 c n ⬝ᵥ τ *ᵥ matrixSumDef_22 c n))‖
          ≤ (1 + ∑ j, matrixDef_408 c n j ^ 2) *
            ‖exp (Real.pi * I * (matrixSumDef_22 c n ⬝ᵥ τ *ᵥ matrixSumDef_22 c n))‖ := by
            exact mul_le_mul_of_nonneg_right (by linarith) hN
        _ ≤ _ := mul_le_mul_of_nonneg_left hE (by linarith)
    refine has_sum_norm_eq_of_matrix_lem_2 (L := 2 * M ^ 2)
      (fun n => matrixSumDef_22 c n p.1.1 * matrixSumDef_22 c n p.1.2 * IsPolynomialRingsLtPred26 c n)
      (polynomialRingsDef_948 c) τ hs ?_
    show HasSum _ (matrixDef_464 M τ c p)
    simp only [h_abs_hyp_36]
    exact has_sum_eq_of_matrix_lem c p hτ

end CombinatoricsGraphNs166

end Arithmetic2.AbelianHeights
