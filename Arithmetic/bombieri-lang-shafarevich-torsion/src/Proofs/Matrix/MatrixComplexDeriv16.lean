module
public import Proofs.MvPolynomial.MvpolyMatrixDet71

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.MatrixComplexNs5

open Matrix Complex

def sumDef_62 {g : ℕ} (n : Fin g → ℤ) : ℝ := ∑ i, ((n i : ℝ)) ^ 2

theorem aux_le_lem_6519 {g : ℕ} (n : Fin g → ℤ) : 0 ≤ sumDef_62 n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem exp_lem_7 {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-(a * (n : ℝ) ^ 2)) := by
  have hg : Summable fun n : ℕ => Real.exp (-(a * (n : ℝ))) := by
    have := Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos ha)
    simpa [mul_comm, neg_mul, mul_neg] using this
  have hb : ∀ n : ℕ, Real.exp (-(a * ((n : ℤ) : ℝ) ^ 2)) ≤ Real.exp (-(a * (n : ℝ))) := by
    intro n
    apply Real.exp_le_exp.2
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    push_cast
    nlinarith
  apply Summable.of_nat_of_neg
  · exact hg.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hb
  · refine hg.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
    simpa using hb n

theorem prod_lem_33 (φ : ℤ → ℝ) (h0 : ∀ n, 0 ≤ φ n) (hφ : Summable φ) :
    ∀ g : ℕ, Summable fun n : Fin g → ℤ => ∏ i, φ (n i)
  | 0 => Summable.of_finite
  | g + 1 => by
    have ih := prod_lem_33 φ h0 hφ g
    rw [← (Fin.consEquiv (fun _ : Fin (g + 1) => ℤ)).summable_iff]
    have := hφ.mul_of_nonneg ih h0 (fun n => Finset.prod_nonneg fun i _ => h0 _)
    refine this.congr fun x => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem exp_lem_64 {g : ℕ} (p : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable fun n : Fin g → ℤ => sumDef_62 n ^ p * Real.exp (-(a * sumDef_62 n)) := by
  have hs := (prod_lem_33 _ (fun _ => (Real.exp_pos _).le)
    (exp_lem_7 (half_pos ha)) g).mul_left ((p.factorial : ℝ) / (a / 2) ^ p)
  refine hs.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg (aux_le_lem_6519 n) _)
    (Real.exp_pos _).le) fun n => ?_
  have hS := aux_le_lem_6519 n
  have aux_sym_8200 : ∏ i, Real.exp (-(a / 2 * ((n i : ℤ) : ℝ) ^ 2)) = Real.exp (-(a / 2 * sumDef_62 n)) := by
    rw [← Real.exp_sum, sumDef_62, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [aux_sym_8200]
  have hf := Real.pow_div_factorial_le_exp (a / 2 * sumDef_62 n) (by positivity) p
  have hfp : (0 : ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
  rw [div_le_iff₀ hfp, mul_pow] at hf
  have aux_sym_2090 : 0 < (a / 2) ^ p := by positivity
  have e1 : Real.exp (-(a * sumDef_62 n)) * Real.exp (a / 2 * sumDef_62 n) =
      Real.exp (-(a / 2 * sumDef_62 n)) := by rw [← Real.exp_add]; ring_nf
  rw [div_mul_eq_mul_div, le_div_iff₀ aux_sym_2090]
  calc sumDef_62 n ^ p * Real.exp (-(a * sumDef_62 n)) * (a / 2) ^ p
      = ((a / 2) ^ p * sumDef_62 n ^ p) * Real.exp (-(a * sumDef_62 n)) := by ring
    _ ≤ (Real.exp (a / 2 * sumDef_62 n) * p.factorial) * Real.exp (-(a * sumDef_62 n)) :=
        mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
    _ = p.factorial * Real.exp (-(a / 2 * sumDef_62 n)) := by rw [← e1]; ring

variable {g : ℕ}

def complexDef_403 (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)

def auxDef_1962 (n : Fin g → ℤ) : Fin g → ℝ := fun j => (n j : ℝ)

def aux_sym_748 (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) : ℂ :=
  cexp (Real.pi * I * (complexDef_403 n ⬝ᵥ τ *ᵥ complexDef_403 n))

def complexSumDef_54 (M : ℕ) (b : Fin g → Fin M) (n : Fin g → ℤ) : ℂ :=
  cexp (2 * Real.pi * I * ∑ j, (n j : ℂ) * (((b j : ℕ) : ℂ) / M))

def auxDef_10596 {M : ℕ} (hM : 0 < M) : Fin g → Fin M := fun _ => ⟨0, hM⟩

theorem aux_le_lem_7446 (n : Fin g → ℤ) (i : Fin g) : ((n i : ℝ)) ^ 2 ≤ sumDef_62 n :=
  Finset.single_le_sum (f := fun i => ((n i : ℝ)) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem aux_le_lem_2664 (n : Fin g → ℤ) (i j : Fin g) :
    |(n i : ℝ) * n j| ≤ sumDef_62 n := by
  have h1 := aux_le_lem_7446 n i
  have h2 := aux_le_lem_7446 n j
  rw [abs_mul]
  nlinarith [sq_nonneg (|(n i : ℝ)| - |(n j : ℝ)|), sq_abs (n i : ℝ), sq_abs (n j : ℝ)]

theorem complex_eq_of_matrix_lem_44 (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) :
    (complexDef_403 n ⬝ᵥ τ *ᵥ complexDef_403 n).im = auxDef_1962 n ⬝ᵥ τ.map Complex.im *ᵥ auxDef_1962 n := by
  simp [complexDef_403, auxDef_1962, dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]

theorem complex_norm_eq_of_matrix_lem (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ) :
    ‖aux_sym_748 τ n‖ = Real.exp (-(Real.pi * (auxDef_1962 n ⬝ᵥ τ.map Complex.im *ᵥ auxDef_1962 n))) := by
  rw [aux_sym_748, Complex.norm_exp, ← complex_eq_of_matrix_lem_44]
  congr 1
  simp [Complex.mul_re]

theorem norm_eq_lem_21 (M : ℕ) (b : Fin g → Fin M) (n : Fin g → ℤ) :
    ‖complexSumDef_54 M b n‖ = 1 := by
  have : 2 * Real.pi * I * ∑ j, (n j : ℂ) * (((b j : ℕ) : ℂ) / M) =
      ((2 * Real.pi * ∑ j, (n j : ℝ) * ((b j : ℕ) / M) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [complexSumDef_54, this, Complex.norm_exp_ofReal_mul_I]

theorem complex_le_of_matrix_lem_2 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : matrixComplexSumDef_13 c τ) (n : Fin g → ℤ) :
    c ^ 2 * sumDef_62 n ≤ auxDef_1962 n ⬝ᵥ τ.map Complex.im *ᵥ auxDef_1962 n := by
  have h3 := h.2.2.1 (auxDef_1962 n)
  refine le_trans ?_ h3
  rw [sumDef_62, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have := h.1 i
  simp only [auxDef_1962]
  have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (sq_nonneg (n i : ℝ))) hc.le
  linarith [show c ^ 2 * (n i : ℝ) ^ 2 = c * (c * (n i : ℝ) ^ 2) by ring]

theorem sum_eq_of_matrix_complex_lem_36 {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : Fin g → Fin M) :
    matrixComplexDef_138 M τ (auxDef_10596 hM, b) = ∑' n, aux_sym_748 τ n * complexSumDef_54 M b n := by
  unfold matrixComplexDef_138 aux_sym_3667
  congr 1
  funext n
  rw [aux_sym_748, complexSumDef_54, ← Complex.exp_add]
  simp [auxDef_10596, complexDef_403, dotProduct]
  rfl

theorem matrix_eq_of_complex_lem_10 (v w : Fin g → ℂ) (i j : Fin g) :
    v ⬝ᵥ Matrix.single i j 1 *ᵥ w = v i * w j := by
  simp [dotProduct, mulVec, Matrix.single_apply, ite_and]

theorem complex_of_matrix_lem_54 (τ : Matrix (Fin g) (Fin g) ℂ) (p : auxDef_8359 g) (t : ℂ)
    (n : Fin g → ℤ) :
    complexDef_403 n ⬝ᵥ (τ + t • matrixComplexDef_129 p) *ᵥ complexDef_403 n =
      complexDef_403 n ⬝ᵥ τ *ᵥ complexDef_403 n + t * (2 * (((n p.1.1 : ℝ) * n p.1.2 : ℝ) : ℂ)) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    matrixComplexDef_129, Matrix.add_mulVec, dotProduct_add, matrix_eq_of_complex_lem_10, matrix_eq_of_complex_lem_10]
  simp only [complexDef_403]
  push_cast
  ring

theorem aux_sym_15 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : matrixComplexSumDef_13 c τ) {M : ℕ} (b : Fin g → Fin M) (n : Fin g → ℤ) :
    ‖aux_sym_748 τ n * complexSumDef_54 M b n‖ ≤ Real.exp (-(Real.pi * c ^ 2 * sumDef_62 n)) := by
  rw [norm_mul, norm_eq_lem_21, mul_one, complex_norm_eq_of_matrix_lem, Real.exp_le_exp]
  have := complex_le_of_matrix_lem_2 hc h n
  nlinarith [Real.pi_pos]

theorem complex_sum_of_matrix_lem_13 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : matrixComplexSumDef_13 c τ) {M : ℕ} (hM : 0 < M) (b : Fin g → Fin M) (p : auxDef_8359 g) :
    matrixComplexDerivDef_16 M τ (auxDef_10596 hM, b) p =
      ∑' n, (((n p.1.1 : ℝ) * n p.1.2 : ℝ) : ℂ) * (aux_sym_748 τ n * complexSumDef_54 M b n) := by
  set N : (Fin g → ℤ) → ℝ := fun n => (n p.1.1 : ℝ) * n p.1.2 with hN
  set A : (Fin g → ℤ) → ℂ := fun n => Real.pi * I * (complexDef_403 n ⬝ᵥ τ *ᵥ complexDef_403 n) with hA
  set B : (Fin g → ℤ) → ℂ := fun n => Real.pi * I * (2 * (N n : ℂ)) with hB
  set F : (Fin g → ℤ) → ℂ → ℂ := fun n t => cexp (A n + B n * t) * complexSumDef_54 M b n with hF
  set F' : (Fin g → ℤ) → ℂ → ℂ := fun n t => cexp (A n + B n * t) * B n * complexSumDef_54 M b n
    with hF'
  have h_step_55675 : (fun t : ℂ => matrixComplexDef_138 M (τ + t • matrixComplexDef_129 p) (auxDef_10596 hM, b)) =
      fun t => ∑' n, F n t := by
    funext t
    rw [sum_eq_of_matrix_complex_lem_36]
    congr 1
    funext n
    simp only [hF, hA, hB, hN, aux_sym_748, complex_of_matrix_lem_54]
    congr 2
    ring
  set r : ℝ := c ^ 2 / 4 with hr
  have hr0 : 0 < r := by positivity
  have hderiv : ∀ n, ∀ y ∈ Metric.ball (0 : ℂ) r, HasDerivAt (F n) (F' n y) y := by
    intro n y _
    have := (((hasDerivAt_id y).const_mul (B n)).const_add (A n)).cexp.mul_const (complexSumDef_54 M b n)
    simpa [hF, hF'] using this
  have hbound : ∀ n, ∀ y ∈ Metric.ball (0 : ℂ) r, ‖F' n y‖ ≤
      2 * Real.pi * (sumDef_62 n ^ 1 * Real.exp (-(Real.pi * c ^ 2 / 2 * sumDef_62 n))) := by
    intro n y hy
    rw [mem_ball_zero_iff] at hy
    have h_step_41110 : |N n| ≤ sumDef_62 n := aux_le_lem_2664 n _ _
    have aux_sym_8976 := complex_le_of_matrix_lem_2 hc h n
    have h_step_33443 : |y.im| ≤ r := (Complex.abs_im_le_norm y).trans hy.le
    have hnB : ‖B n‖ = 2 * Real.pi * |N n| := by
      simp [hB, Complex.norm_real, abs_of_pos Real.pi_pos]
      ring
    have aux_sym_8919 : (A n + B n * y).re = -(Real.pi * (auxDef_1962 n ⬝ᵥ τ.map Complex.im *ᵥ auxDef_1962 n)) -
        2 * Real.pi * N n * y.im := by
      rw [← complex_eq_of_matrix_lem_44]
      simp [hA, hB, Complex.mul_re, Complex.mul_im]
      ring
    rw [hF', norm_mul, norm_mul, norm_eq_lem_21, mul_one, Complex.norm_exp, aux_sym_8919, hnB]
    have aux_sym_4200 : Real.exp (-(Real.pi * (auxDef_1962 n ⬝ᵥ τ.map Complex.im *ᵥ auxDef_1962 n)) -
        2 * Real.pi * N n * y.im) ≤ Real.exp (-(Real.pi * c ^ 2 / 2 * sumDef_62 n)) := by
      rw [Real.exp_le_exp]
      have h1 : -(N n * y.im) ≤ |N n| * r := by
        have := abs_mul (N n) y.im
        have := neg_abs_le (N n * y.im)
        nlinarith [abs_nonneg (N n), abs_nonneg y.im]
      have h2 : |N n| * r ≤ sumDef_62 n * r := mul_le_mul_of_nonneg_right h_step_41110 hr0.le
      rw [hr] at h2
      have h3 := mul_le_mul_of_nonneg_left aux_sym_8976 Real.pi_pos.le
      have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) Real.pi_pos.le
      nlinarith [Real.pi_pos]
    rw [pow_one]
    calc Real.exp (-(Real.pi * (auxDef_1962 n ⬝ᵥ τ.map Complex.im *ᵥ auxDef_1962 n)) - 2 * Real.pi * N n * y.im)
          * (2 * Real.pi * |N n|)
        ≤ Real.exp (-(Real.pi * c ^ 2 / 2 * sumDef_62 n)) * (2 * Real.pi * sumDef_62 n) :=
          mul_le_mul aux_sym_4200 (by nlinarith [Real.pi_pos]) (by positivity) (Real.exp_pos _).le
      _ = _ := by ring
  have hsum : Summable fun n : Fin g → ℤ => 2 * Real.pi *
      (sumDef_62 n ^ 1 * Real.exp (-(Real.pi * c ^ 2 / 2 * sumDef_62 n))) :=
    (exp_lem_64 1 (by positivity)).mul_left _
  have aux_sym_6647 : ∀ n, F n 0 = aux_sym_748 τ n * complexSumDef_54 M b n := by
    intro n; simp [hF, hA, aux_sym_748]
  have hs0 : Summable fun n => F n 0 := by
    refine Summable.of_norm_bounded (exp_lem_64 0 (a := Real.pi * c ^ 2) (by positivity))
      fun n => ?_
    rw [aux_sym_6647, pow_zero, one_mul]
    exact aux_sym_15 hc h b n
  have hd := hasDerivAt_tsum_of_isPreconnected hsum Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected hderiv hbound (Metric.mem_ball_self hr0) hs0
    (Metric.mem_ball_self hr0)
  rw [matrixComplexDerivDef_16, h_step_55675, hd.deriv, ← tsum_div_const]
  congr 1
  funext n
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero
    exact_mod_cast Real.pi_ne_zero
  rw [div_eq_iff hpi]
  simp only [hF', hB, hA, aux_sym_748, mul_zero, add_zero]
  ring

theorem complex_sum_lem_39 {M : ℕ} (hM : 0 < M) (d : ℤ) :
    ∑ β : Fin M, cexp (2 * Real.pi * I * (d * ((β : ℕ) : ℂ) / M)) =
      if (M : ℤ) ∣ d then (M : ℂ) else 0 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set ζ : ℂ := cexp (2 * Real.pi * I * (d / M)) with hζ
  have aux_sym_5406 : ∀ β : ℕ, cexp (2 * Real.pi * I * (d * (β : ℂ) / M)) = ζ ^ β := by
    intro β
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp only [aux_sym_5406]
  rw [Fin.sum_univ_eq_sum_range (fun β => ζ ^ β)]
  split_ifs with hd
  · obtain ⟨e, he⟩ := hd
    have : ζ = 1 := by
      rw [hζ, he]
      push_cast
      rw [show 2 * (Real.pi : ℂ) * I * (M * e / M) = e * (2 * Real.pi * I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I e
    simp [this]
  · have h1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨e, he⟩ := h1
      apply hd
      refine ⟨e, ?_⟩
      have h2 : (d : ℂ) = M * e := by
        have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) I_ne_zero
          exact_mod_cast Real.pi_ne_zero
        field_simp at he
        linear_combination he
      exact_mod_cast h2
    have h3 : ζ ^ M = 1 := by
      rw [hζ, ← Complex.exp_nat_mul,
        show (M : ℂ) * (2 * Real.pi * I * (d / M)) = d * (2 * Real.pi * I) by field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I d
    rw [geom_sum_eq h1, h3, sub_self, zero_div]

theorem sum_lem_140 {M : ℕ} (hM : 0 < M) (k n : Fin g → ℤ) :
    ∑ b : Fin g → Fin M, cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M))) *
        complexSumDef_54 M b n = if ∀ j, (M : ℤ) ∣ n j - k j then (M : ℂ) ^ g else 0 := by
  have h1 : ∀ b : Fin g → Fin M,
      cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M))) * complexSumDef_54 M b n =
        ∏ j, cexp (2 * Real.pi * I * (((n j - k j : ℤ) : ℂ) * ((b j : ℕ) : ℂ) / M)) := by
    intro b
    rw [complexSumDef_54, ← Complex.exp_add, ← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp only [h1]
  rw [← Fintype.prod_sum (fun j (β : Fin M) =>
    cexp (2 * Real.pi * I * (((n j - k j : ℤ) : ℂ) * ((β : ℕ) : ℂ) / M)))]
  simp only [complex_sum_lem_39 hM]
  rw [Finset.prod_ite_zero]
  simp

def complexOptionDef_13 (t : Option (auxDef_8359 g)) (n : Fin g → ℤ) : ℂ :=
  t.elim 1 fun p => (((n p.1.1 : ℝ) * n p.1.2 : ℝ) : ℂ)

def matrixComplexOptionDef_2 {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → Fin M)
    (t : Option (auxDef_8359 g)) : ℂ :=
  t.elim (matrixComplexDef_138 M τ (auxDef_10596 hM, b)) fun p => matrixComplexDerivDef_16 M τ (auxDef_10596 hM, b) p

def matrixComplexSumDef_11 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g → ℤ)
    (b : Fin g → Fin M) : ℂ :=
  cexp (-(Real.pi * I * (complexDef_403 k ⬝ᵥ τ *ᵥ complexDef_403 k))) / (M : ℂ) ^ g *
    cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M)))

def matrixComplexOptionDef_10 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g → ℤ)
    (t : Option (auxDef_8359 g)) : ℂ :=
  ∑' m : Fin g → ℤ, complexOptionDef_13 t (k + (M : ℤ) • m) *
    (aux_sym_748 τ (k + (M : ℤ) • m) * cexp (-(Real.pi * I * (complexDef_403 k ⬝ᵥ τ *ᵥ complexDef_403 k))))

theorem norm_le_of_option_lem_3 (t : Option (auxDef_8359 g)) (n : Fin g → ℤ) :
    ‖complexOptionDef_13 t n‖ ≤ 1 + sumDef_62 n := by
  cases t with
  | none => simp [complexOptionDef_13, aux_le_lem_6519]
  | some p =>
    simp only [complexOptionDef_13, Option.elim, Complex.norm_real, Real.norm_eq_abs]
    linarith [aux_le_lem_2664 n p.1.1 p.1.2]

theorem aux_lem_19982 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : matrixComplexSumDef_13 c τ) {M : ℕ} (b : Fin g → Fin M) (t : Option (auxDef_8359 g)) :
    Summable fun n => complexOptionDef_13 t n * (aux_sym_748 τ n * complexSumDef_54 M b n) := by
  have ha : 0 < Real.pi * c ^ 2 := by positivity
  refine Summable.of_norm_bounded ((exp_lem_64 0 ha).add (exp_lem_64 1 ha))
    fun n => ?_
  rw [norm_mul]
  calc ‖complexOptionDef_13 t n‖ * ‖aux_sym_748 τ n * complexSumDef_54 M b n‖
      ≤ (1 + sumDef_62 n) * Real.exp (-(Real.pi * c ^ 2 * sumDef_62 n)) :=
        mul_le_mul (norm_le_of_option_lem_3 t n) (aux_sym_15 hc h b n) (norm_nonneg _)
          (by linarith [aux_le_lem_6519 n])
    _ = _ := by ring

theorem sum_eq_of_matrix_complex_lem_23 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : matrixComplexSumDef_13 c τ) {M : ℕ} (hM : 0 < M) (b : Fin g → Fin M)
    (t : Option (auxDef_8359 g)) :
    matrixComplexOptionDef_2 hM τ b t = ∑' n, complexOptionDef_13 t n * (aux_sym_748 τ n * complexSumDef_54 M b n) := by
  cases t with
  | none => simp [matrixComplexOptionDef_2, complexOptionDef_13, sum_eq_of_matrix_complex_lem_36]
  | some p => exact complex_sum_of_matrix_lem_13 hc h hM b p

theorem sum_eq_of_matrix_complex_lem_21 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (h : matrixComplexSumDef_13 c τ) {M : ℕ} (hM : 0 < M) (k : Fin g → ℤ) (t : Option (auxDef_8359 g)) :
    ∑ b, matrixComplexSumDef_11 M τ k b * matrixComplexOptionDef_2 hM τ b t = matrixComplexOptionDef_10 M τ k t := by
  have hM' : (M : ℂ) ^ g ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM.ne')
  set C : ℂ := cexp (-(Real.pi * I * (complexDef_403 k ⬝ᵥ τ *ᵥ complexDef_403 k))) with hC
  simp only [sum_eq_of_matrix_complex_lem_23 hc h hM]
  simp only [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun b _ => (aux_lem_19982 hc h b t).mul_left _]
  have h1 : ∀ n, ∑ b, matrixComplexSumDef_11 M τ k b * (complexOptionDef_13 t n * (aux_sym_748 τ n * complexSumDef_54 M b n))
      = if ∀ j, (M : ℤ) ∣ n j - k j then complexOptionDef_13 t n * (aux_sym_748 τ n * C) else 0 := by
    intro n
    have h2 : ∑ b, matrixComplexSumDef_11 M τ k b * (complexOptionDef_13 t n * (aux_sym_748 τ n * complexSumDef_54 M b n)) =
        complexOptionDef_13 t n * aux_sym_748 τ n * (C / (M : ℂ) ^ g) *
          ∑ b : Fin g → Fin M, cexp (-(2 * Real.pi * I * ∑ j, (k j : ℂ) * (((b j : ℕ) : ℂ) / M))) *
            complexSumDef_54 M b n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [matrixComplexSumDef_11, hC]
      ring
    rw [h2, sum_lem_140 hM]
    split_ifs
    · field_simp
    · simp
  simp only [h1]
  have hinj : Function.Injective fun m : Fin g → ℤ => k + (M : ℤ) • m := by
    intro m m' hm
    funext j
    have := congrFun hm j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at this
    exact mul_left_cancel₀ (by exact_mod_cast hM.ne') this
  rw [matrixComplexOptionDef_10, ← hinj.tsum_eq]
  · refine tsum_congr fun m => ?_
    have hd : ∀ j, (M : ℤ) ∣ (k + (M : ℤ) • m) j - k j := fun j => ⟨m j, by simp⟩
    simp only [hd, implies_true, ite_true, hC]
  · intro n hn
    rw [Function.mem_support] at hn
    by_cases hd : ∀ j, (M : ℤ) ∣ n j - k j
    · refine ⟨fun j => (n j - k j) / M, ?_⟩
      funext j
      simp [Int.mul_ediv_cancel' (hd j)]
    · simp only [hd, ite_false, ne_eq, not_true_eq_false] at hn

end aux_sym_5167.aux_sym_6953.MatrixComplexNs5
