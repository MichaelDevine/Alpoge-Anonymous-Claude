import Mathlib
import Proofs.ComplexAnalytic.TensorLiouvilleNs66MvpolyPolyMvpoly
import Proofs.CoreArithmetic.FPolynomialRingsNs2228
import Proofs.ComplexAnalytic.FAckermannBound
import Proofs.PolynomialRings.BProd94
import Proofs.MatrixLinear.GLArtinGaloisNs2300

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.GL.MatrixLinearNs2796

noncomputable section

open Filter Topology TensorLiouvilleNs66.F TensorLiouvilleNs66.GL

def MatrixLinearNs2072 (ε : ℝ) : ℝ := 1 / (ε * Real.log 2) + 1

theorem log_le_lem_1458 (ε : ℝ) (hε : 0 < ε) : 1 ≤ MatrixLinearNs2072 ε := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : 0 < 1 / (ε * Real.log 2) := one_div_pos.mpr (mul_pos hε hL)
  unfold MatrixLinearNs2072
  linarith

theorem matrix_linear_le_lem_2418 (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    ((k : ℝ) + 1) ≤ MatrixLinearNs2072 ε * ((p : ℝ) ^ ε) ^ k := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_lt_hyp_24 : 0 < ε * Real.log 2 := mul_pos hε hL
  have h2 : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp) hε.le
  have h3 : 1 + ε * Real.log 2 ≤ (2 : ℝ) ^ ε := by
    have e : Real.log 2 * ε = ε * Real.log 2 := mul_comm _ _
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), e]
    linarith [Real.add_one_le_exp (ε * Real.log 2)]
  have h4 : (1 + ε * Real.log 2) ^ k ≤ ((p : ℝ) ^ ε) ^ k :=
    pow_le_pow_left₀ (by linarith) (h3.trans h2) k
  have h5 : 1 + (k : ℝ) * (ε * Real.log 2) ≤ (1 + ε * Real.log 2) ^ k :=
    one_add_mul_le_pow (by linarith) k
  have core_arithmetic_eq_lem_23628 : (1 / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2)) = k := by
    field_simp
  have hB : 0 ≤ MatrixLinearNs2072 ε := (zero_le_one.trans (log_le_lem_1458 ε hε))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h7 : 0 ≤ (k : ℝ) * (ε * Real.log 2) := mul_nonneg hk h_log_lt_hyp_24.le
  have h_dvd_hyp_98 : 0 < 1 / (ε * Real.log 2) := one_div_pos.mpr h_log_lt_hyp_24
  calc ((k : ℝ) + 1) ≤ MatrixLinearNs2072 ε * (1 + (k : ℝ) * (ε * Real.log 2)) := by
        have e : MatrixLinearNs2072 ε * (1 + (k : ℝ) * (ε * Real.log 2)) =
            1 / (ε * Real.log 2) + (1 / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2)) + 1 +
              (k : ℝ) * (ε * Real.log 2) := by
          unfold MatrixLinearNs2072; ring
        rw [e, core_arithmetic_eq_lem_23628]
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (h5.trans h4) hB

theorem matrix_linear_le_lem_1116 (ε : ℝ) (hε : 0 < ε) (M : ℕ) (hM : ∀ p : ℕ, M ≤ p → 2 ≤ (p : ℝ) ^ ε)
    (p : ℕ) (hp : 2 ≤ p) (k : ℕ) :
    ((k : ℝ) + 1) ≤ (if p < M then MatrixLinearNs2072 ε else 1) * ((p : ℝ) ^ ε) ^ k := by
  split_ifs with h
  · exact matrix_linear_le_lem_2418 ε hε p hp k
  · rw [one_mul]
    have h1 : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
      have : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
      exact_mod_cast this
    exact h1.trans (pow_le_pow_left₀ (by norm_num) (hM p (not_lt.mp h)) k)

theorem matrix_linear_le_lem_1056 (ε : ℝ) (hε : 0 < ε) :
    ∀ p : ℕ, ⌈(2 : ℝ) ^ (1 / ε)⌉₊ ≤ p → 2 ≤ (p : ℝ) ^ ε := by
  intro p hp
  have h1 : (2 : ℝ) ^ (1 / ε) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hp)
  have h2 : ((2 : ℝ) ^ (1 / ε)) ^ ε ≤ (p : ℝ) ^ ε :=
    Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h1 hε.le
  rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h2
  exact h2

theorem matrix_linear_eq_lem_2762 : TensorLiouvilleNs66.GL.IsArtinGaloisLtPred92 := by
  intro ε hε
  refine ⟨MatrixLinearNs2072 ε ^ ⌈(2 : ℝ) ^ (1 / ε)⌉₊, fun N hN => ?_⟩
  have hM := matrix_linear_le_lem_1056 ε hε
  have val_fld_4070 : N ≠ 0 := by omega
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ p ∈ N.primeFactors, p ^ (N.factorization p) = N := by
    have h := Nat.prod_factorization_pow_eq_self val_fld_4070
    rw [Nat.prod_factorization_eq_prod_primeFactors] at h
    exact h
  have log_le_fld_16 : (N : ℝ) ^ ε = ∏ p ∈ N.primeFactors, (((p : ℝ) ^ ε) ^ (N.factorization p)) := by
    have e : (N : ℝ) = ∏ p ∈ N.primeFactors, ((p : ℝ) ^ (N.factorization p)) := by
      exact_mod_cast mvpoly_poly_tot_deg_le_lem_206.symm
    rw [e, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p), ← Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    congr 1
    ring
  rw [Nat.card_divisors val_fld_4070, log_le_fld_16]
  push_cast
  calc ∏ p ∈ N.primeFactors, ((N.factorization p : ℝ) + 1)
      ≤ ∏ p ∈ N.primeFactors,
          ((if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then MatrixLinearNs2072 ε else 1) * ((p : ℝ) ^ ε) ^ (N.factorization p)) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity)
          (fun p hp => matrix_linear_le_lem_1116 ε hε _ hM p (Nat.prime_of_mem_primeFactors hp).two_le _)
    _ = (∏ p ∈ N.primeFactors, (if p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊ then MatrixLinearNs2072 ε else 1)) *
          ∏ p ∈ N.primeFactors, ((p : ℝ) ^ ε) ^ (N.factorization p) := Finset.prod_mul_distrib
    _ ≤ MatrixLinearNs2072 ε ^ ⌈(2 : ℝ) ^ (1 / ε)⌉₊ * ∏ p ∈ N.primeFactors, ((p : ℝ) ^ ε) ^ (N.factorization p) := by
        apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun p _ => by positivity)
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        apply pow_le_pow_right₀ (log_le_lem_1458 ε hε)
        calc (N.primeFactors.filter (fun p => p < ⌈(2 : ℝ) ^ (1 / ε)⌉₊)).card
            ≤ (Finset.range ⌈(2 : ℝ) ^ (1 / ε)⌉₊).card := by
              apply Finset.card_le_card
              intro p hp
              rw [Finset.mem_filter] at hp
              exact Finset.mem_range.mpr hp.2
          _ = ⌈(2 : ℝ) ^ (1 / ε)⌉₊ := Finset.card_range _

open Classical in
def IsMatrixLinearIffPred148 (D : ArtinGaloisNs2300) (T : ℕ → ℝ) (S : ArtinGaloisNs56 D.n 0) (Ti : Finset (Fin D.n)) : ArtinGaloisNs56 D.n 0 :=
  fun m => (S m).filter (fun x => ∀ i ∈ MatrixLinearNs2180 D, (3 * T m ^ 2 < (x.1 i).im ↔ i ∈ Ti))

open Classical in
theorem card_eq_lem_362 : TensorLiouvilleNs66.GL.MvpolyPolyCardStruct66 := by
  intro hP D T N S g h_step_hyp_26376 h_step_hyp_50394 val_fld_6034
  obtain ⟨Ti, S', hsub, h_eq_hyp_6070, hF⟩ := hP (X D.n 0) T h_step_hyp_26376.1 S (Finset (Fin D.n))
    (fun Ti => IsMatrixLinearIffPred148 D T S Ti) val_fld_6034
    (Filter.Eventually.of_forall fun m x hx =>
      ⟨(MatrixLinearNs2180 D).filter (fun i => 3 * T m ^ 2 < (x.1 i).im),
        Finset.mem_filter.mpr ⟨hx, fun i hi =>
          ⟨fun h => Finset.mem_filter.mpr ⟨hi, h⟩, fun h => (Finset.mem_filter.mp h).2⟩⟩⟩)
  refine ⟨S', Ti ∩ MatrixLinearNs2180 D, hsub, h_eq_hyp_6070, Finset.inter_subset_right,
    Filter.Eventually.of_forall fun m x hx i hi => ?_⟩
  have h0 : x ∈ IsMatrixLinearIffPred148 D T S Ti m := hF m hx
  have h := (Finset.mem_filter.mp h0).2 i hi
  rw [h, Finset.mem_inter]
  exact ⟨fun h' => ⟨h', hi⟩, fun h' => h'.1⟩

theorem matrix_linear_eq_lem_12582 {n : ℕ} (g : MatrixStruct82 n) (i : Fin n) (r s : Fin 2) :
    toR g i r s = ((g i r s : ℤ) : ℝ) := rfl

theorem matrix_det_eq_lem_338 {n : ℕ} (g : MatrixStruct82 n) (i : Fin n) : (toR g i).det = (((g i).det : ℤ) : ℝ) := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, matrix_linear_eq_lem_12582, matrix_linear_eq_lem_12582, matrix_linear_eq_lem_12582, matrix_linear_eq_lem_12582]
  push_cast
  ring

theorem matrix_linear_eq_lem_5760 {a b c d : ℝ} {z z' : ℂ}
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) :
    z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) = (a * d - b * c) * z'.im := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.mul_im] at h1 h2
  linear_combination (c * z'.im) * h1 - (c * z'.re + d) * h2

theorem norm_le_of_abs_lem_40 {z : ℂ} (h1 : |z.re| ≤ 1 / 2) (h2 : 1 ≤ ‖z‖) (h3 : 0 < z.im) : 4 / 5 ≤ z.im := by
  have e : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have hn : 1 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hr : z.re * z.re ≤ 1 / 4 := by
    have h0 := abs_nonneg z.re
    have e2 : |z.re| * |z.re| = z.re * z.re := abs_mul_abs_self z.re
    nlinarith
  nlinarith

theorem det_card_le_of_matrix_lem {a b c d T : ℝ} (ha : |a| ≤ T) (hb : |b| ≤ T) (hc : |c| ≤ T) (hd : |d| ≤ T) :
    a * d - b * c ≤ 2 * T ^ 2 := by
  have hT : 0 ≤ T := (abs_nonneg a).trans ha
  have h1 : a * d ≤ T * T :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ha hd (abs_nonneg _) hT)
  have h2 : -(b * c) ≤ T * T :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul hb hc (abs_nonneg _) hT)
  nlinarith

theorem abs_eq_zero_lem_176 (k : ℤ) : (k : ℝ) = 0 ∨ 1 ≤ (k : ℝ) ^ 2 := by
  rcases eq_or_ne k 0 with h | h
  · left
    simp [h]
  · right
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs h
    have h2 : (1 : ℤ) ≤ k ^ 2 := by nlinarith [sq_abs k, abs_nonneg k]
    exact_mod_cast h2

theorem matrix_linear_eq_zero_of_norm_abs_lem {a b c d T : ℝ} {z z' : ℂ} (hT : 1 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hci : c = 0 ∨ 1 ≤ c ^ 2) (matrix_linear_eq_lem_13028 : |z.re| ≤ 1 / 2)
    (hz2 : 1 ≤ ‖z‖) (hz3 : 0 < z.im) (hz' : 3 * T ^ 2 < z'.im)
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) : c = 0 := by
  rcases hci with h0 | h1
  · exact h0
  exfalso
  have hk := matrix_linear_eq_lem_5760 h
  have hy := norm_le_of_abs_lem_40 matrix_linear_eq_lem_13028 hz2 hz3
  have hΔ := det_card_le_of_matrix_lem ha hb hc hd
  have val_fld_6406 : 1 ≤ T ^ 2 := by nlinarith
  have h_ne_zero_hyp_1612 : 0 < z'.im := by linarith
  have core_arithmetic_eq_lem_15176 : z'.im ^ 2 ≤ (c * z'.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z'.im]
  have h3 : z.im * z'.im ^ 2 ≤ 2 * T ^ 2 * z'.im := by
    have h4 : z.im * z'.im ^ 2 ≤ z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (c * z'.re + d)]) hz3.le
    rw [hk] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right hΔ h_ne_zero_hyp_1612.le)
  have h4 : z.im * z'.im ≤ 2 * T ^ 2 := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hy h_ne_zero_hyp_1612.le]

theorem matrix_linear_le_of_abs_lem_20 {a b c d T : ℝ} {z : ℂ} (hT : 1 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hc1 : 1 ≤ c ^ 2) (hz3 : 0 < z.im)
    (h : (a : ℂ) * z + (b : ℂ) = z * ((c : ℂ) * z + (d : ℂ))) : z.im ≤ 3 * T ^ 2 := by
  have hk := matrix_linear_eq_lem_5760 h
  have hΔ := det_card_le_of_matrix_lem ha hb hc hd
  rw [mul_comm (a * d - b * c)] at hk
  have h1 : (c * z.re + d) ^ 2 + (c * z.im) ^ 2 = a * d - b * c := mul_left_cancel₀ hz3.ne' hk
  have h2 : z.im ^ 2 ≤ (c * z.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z.im]
  have h3 : z.im ^ 2 ≤ 2 * T ^ 2 := by nlinarith [sq_nonneg (c * z.re + d)]
  have val_fld_6406 : 1 ≤ T ^ 2 := by nlinarith
  nlinarith

theorem norm_le_of_abs_lem_22 {a b c d T : ℝ} {z z' : ℂ} (hT : 3 ≤ T) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) (hd : |d| ≤ T) (hci : c = 0 ∨ 1 ≤ c ^ 2) (hdi : d = 0 ∨ 1 ≤ d ^ 2)
    (diff_det_eq_of_matrix_lem_6 : 0 < a * d - b * c) (matrix_linear_eq_lem_13028 : |z.re| ≤ 1 / 2) (hz3 : 0 < z.im) (h_le_hyp_9940 : 4 / 5 ≤ z'.im)
    (hz' : z'.im ≤ 3 * T ^ 2)
    (h : (a : ℂ) * z' + (b : ℂ) = z * ((c : ℂ) * z' + (d : ℂ))) : ‖z‖ ≤ T ^ 6 := by
  have hk := matrix_linear_eq_lem_5760 h
  have hΔ := det_card_le_of_matrix_lem ha hb hc hd
  have val_fld_6406 : 1 ≤ T ^ 2 := by nlinarith
  have hy : z.im ≤ 6 * T ^ 4 := by
    rcases hci with h0 | h1
    · subst h0
      have core_arithmetic_eq_lem_3242 : 1 ≤ d ^ 2 := by
        rcases hdi with h' | h'
        · subst h'
          simp at diff_det_eq_of_matrix_lem_6
        · exact h'
      have e : z.im * d ^ 2 = (a * d - b * 0) * z'.im := by rw [← hk]; ring
      have ha' : z.im ≤ z.im * d ^ 2 := by nlinarith
      have hb' : (a * d - b * 0) * z'.im ≤ 2 * T ^ 2 * z'.im :=
        mul_le_mul_of_nonneg_right hΔ (by linarith)
      have hc' : 2 * T ^ 2 * z'.im ≤ 2 * T ^ 2 * (3 * T ^ 2) :=
        mul_le_mul_of_nonneg_left hz' (by positivity)
      nlinarith
    · have h_ne_zero_hyp_1612 : 0 < z'.im := by linarith
      have core_arithmetic_eq_lem_15176 : z'.im ^ 2 ≤ (c * z'.im) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg z'.im]
      have h3 : z.im * z'.im ^ 2 ≤    2 * T ^ 2 * z'.im := by
        have h4 : z.im * z'.im ^ 2    ≤ z.im * ((c * z'.re + d) ^ 2 + (c * z'.im) ^ 2) :=
          mul_le_mul_of_nonneg_left   (by nlinarith [sq_nonneg (c * z'.re + d)]) hz3.le
        rw [hk] at h4
        exact h4.trans (mul_le_mul_of_nonneg_right hΔ h_ne_zero_hyp_1612.le)
      have h4 : z.im * z'.im ≤ 2 *    T ^ 2 := by
        by_contra hcon
        rw [not_le] at hcon
        nlinarith
      have h5 : z.im * (4 / 5) ≤ z.im * z'.im := mul_le_mul_of_nonneg_left h_le_hyp_9940 hz3.le
      nlinarith
  have val_fld_1524 : 1 ≤ T ^ 4 := by nlinarith
  have core_arithmetic_eq_lem_23628 : 9 * T ^ 4 ≤ T ^ 6 := by
    have e : T ^ 6 = T ^ 2 * T ^ 4 := by ring
    rw [e]
    have h_le_hyp_1528 : 9 ≤ T ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_1528 (by positivity : (0 : ℝ) ≤ T ^ 4)]
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 1 / 2 + 6 * T ^ 4 := by rw [abs_of_pos hz3]; linarith
    _ ≤ T ^ 6 := by linarith

theorem matrix_linear_eq_lem_10956 : TensorLiouvilleNs66.GL.IsArtinGaloisLtPred32 := by
  intro D T N S g Ti h_step_hyp_26376 h_step_hyp_52782 hTi h_mem_hyp_1824
  filter_upwards [h_step_hyp_52782, h_mem_hyp_1824, h_step_hyp_26376.1.eventually_ge_atTop 3] with m hR hO h3 x hx i
  obtain ⟨⟨hb, diff_det_eq_of_matrix_lem_6, IsConvexMeasureExistsPred82⟩, -⟩ := hR x hx
  have val_fld_5822 : (1 : ℝ) ≤ T m := by linarith
  obtain ⟨core_arithmetic_eq_of_has_deriv_lem_2, hnm, core_arithmetic_eq_of_has_deriv_lem, core_arithmetic_prop_of_abs_lem_6, heq, -⟩ := IsConvexMeasureExistsPred82.2 i
  obtain ⟨h_cont_hyp_12, hnm', h_cont_hyp_250, -, heq', h_step_hyp_56182⟩ := IsConvexMeasureExistsPred82.2 (D.a i)
  have core_arithmetic_lt_lem_330 : ∀ j r s, |toR (g m x) j r s| ≤ T m := by
    intro j r s
    rw [matrix_linear_eq_lem_12582]
    exact hb j r s
  have ci : ∀ j r s, toR (g m x) j r s = 0 ∨ 1 ≤ (toR (g m x) j r s) ^ 2 :=
    fun j r s => abs_eq_zero_lem_176 _
  rw [Matrix.det_fin_two] at core_arithmetic_prop_of_abs_lem_6
  constructor
  · intro hj
    have hj0 := hTi hj
    have h_eq_hyp_6070 : 3 * T m ^ 2 < (x.1 (D.a i)).im := (hO x hx (D.a i) hj0).mpr hj
    have hc0 : toR (g m x) i 1 0 = 0 :=
      matrix_linear_eq_zero_of_norm_abs_lem val_fld_5822 (core_arithmetic_lt_lem_330 i 0 0) (core_arithmetic_lt_lem_330 i 0 1) (core_arithmetic_lt_lem_330 i 1 0) (core_arithmetic_lt_lem_330 i 1 1) (ci i 1 0) core_arithmetic_eq_of_has_deriv_lem_2 hnm core_arithmetic_eq_of_has_deriv_lem h_eq_hyp_6070 heq
    have h_le_hyp_10988 : g m x i 1 0 = 0 := by
      rw [matrix_linear_eq_lem_12582] at hc0
      exact_mod_cast hc0
    refine ⟨h_le_hyp_10988, ?_⟩
    have hd := diff_det_eq_of_matrix_lem_6 i
    rw [Matrix.det_fin_two, h_le_hyp_10988, mul_zero, sub_zero] at hd
    exact hd
  · intro hj
    have hle : (x.1 (D.a i)).im ≤ 3 * T m ^ 2 := by
      by_cases hj0 : D.a i ∈ MatrixLinearNs2180 D
      · exact not_lt.mp (fun h => hj ((hO x hx (D.a i) hj0).mp h))
      · have prop_fld_2190 : D.a i ∈ D.CoreArithmeticNs782 := by
          by_contra hn
          exact hj0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, D.prop_fld_1970 i, hn⟩)
        obtain ⟨prop_fld_1970, hc⟩ := h_step_hyp_56182 prop_fld_2190
        rw [prop_fld_1970] at heq'
        have hc1 : 1 ≤ (toR (g m x) (D.a i) 1 0) ^ 2 := (ci _ 1 0).resolve_left hc
        exact matrix_linear_le_of_abs_lem_20 val_fld_5822 (core_arithmetic_lt_lem_330 _ 0 0) (core_arithmetic_lt_lem_330 _ 0 1) (core_arithmetic_lt_lem_330 _ 1 0) (core_arithmetic_lt_lem_330 _ 1 1) hc1 h_cont_hyp_250 heq'
    exact norm_le_of_abs_lem_22 h3 (core_arithmetic_lt_lem_330 i 0 0) (core_arithmetic_lt_lem_330 i 0 1) (core_arithmetic_lt_lem_330 i 1 0) (core_arithmetic_lt_lem_330 i 1 1) (ci i 1 0) (ci i 1 1)
      core_arithmetic_prop_of_abs_lem_6 core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem (norm_le_of_abs_lem_40 h_cont_hyp_12 hnm' h_cont_hyp_250) hle heq

def MatrixLinearNs2022 (N : ℕ) : Finset ℤ :=
  N.divisors.image (fun d : ℕ => (d : ℤ)) ∪ N.divisors.image (fun d : ℕ => -(d : ℤ))

theorem card_le_lem_350 (N : ℕ) : (MatrixLinearNs2022 N).card ≤ 2 * N.divisors.card := by
  unfold MatrixLinearNs2022
  calc _ ≤ (N.divisors.image (fun d : ℕ => (d : ℤ))).card +
        (N.divisors.image (fun d : ℕ => -(d : ℤ))).card := Finset.card_union_le _ _
    _ ≤ N.divisors.card + N.divisors.card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * N.divisors.card := by ring

theorem matrix_linear_mem_lem_2092 {N : ℕ} (hN : N ≠ 0) {a b : ℤ} (h : a * b = (N : ℤ)) : a ∈ MatrixLinearNs2022 N := by
  have hd : a.natAbs ∈ N.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hN⟩
    have h1 : a ∣ (N : ℤ) := ⟨b, h.symm⟩
    have h2 := Int.natAbs_dvd_natAbs.mpr h1
    simpa using h2
  unfold MatrixLinearNs2022
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  rcases Int.natAbs_eq a with e | e
  · exact Or.inl ⟨a.natAbs, hd, e.symm⟩
  · exact Or.inr ⟨a.natAbs, hd, e.symm⟩

def ArtinGaloisNs40 (N : ℕ) : Finset (ℤ × ℤ) := (MatrixLinearNs2022 N).image (fun a => (a, (N : ℤ) / a))

theorem card_ne_zero_lem_36 (N : ℕ) : (ArtinGaloisNs40 N).card ≤ 2 * N.divisors.card :=
  Finset.card_image_le.trans (card_le_lem_350 N)

theorem matrix_linear_ne_zero_lem_186 {N : ℕ} (hN : N ≠ 0) {a b : ℤ} (h : a * b = (N : ℤ)) : (a, b) ∈ ArtinGaloisNs40 N := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact hN (by exact_mod_cast h.symm)
  refine Finset.mem_image.mpr ⟨a, matrix_linear_mem_lem_2092 hN h, ?_⟩
  rw [Int.eq_ediv_of_mul_eq_right ha h]

theorem card_le_lem_214 {n : ℕ} (WittSubspaceNs282 η ε C' : ℝ) (hT : 2 ≤ WittSubspaceNs282) (h_step_hyp_17672 : ε * n ≤ η / 8) (hε : 0 ≤ ε)
    (hC' : 1 ≤ C') (h_dvd_hyp_98 : (2 * C') ^ n ≤ WittSubspaceNs282 ^ (η / 8)) (IsPolynomialRingsExistsPred208 : Fin n → ℕ)
    (h_abs_le_hyp_192 : ∀ i, (IsPolynomialRingsExistsPred208 i : ℝ) ≤ 2 * WittSubspaceNs282 ^ 2)
    (hτ : ∀ i, ((IsPolynomialRingsExistsPred208 i).divisors.card : ℝ) ≤ C' * (IsPolynomialRingsExistsPred208 i : ℝ) ^ ε) (I : Finset (Fin n)) :
    ((Fintype.piFinset (fun i => if i ∈ I then ArtinGaloisNs40 (IsPolynomialRingsExistsPred208 i) else {((0 : ℤ), (0 : ℤ))})).card : ℝ)
      ≤ WittSubspaceNs282 ^ (η / 2) := by
  rw [Fintype.card_piFinset, Nat.cast_prod]
  have val_fld_2864 : (0 : ℝ) ≤ WittSubspaceNs282 := by linarith
  have h_step_hyp_45116 : 1 ≤ WittSubspaceNs282 ^ (3 * ε) := Real.one_le_rpow (by linarith) (by linarith)
  have hfac : ∀ i, (((if i ∈ I then ArtinGaloisNs40 (IsPolynomialRingsExistsPred208 i) else {((0 : ℤ), (0 : ℤ))}).card : ℕ) : ℝ)
      ≤ 2 * C' * WittSubspaceNs282 ^ (3 * ε) := by
    intro i
    split_ifs with hi
    · have h1 : (IsPolynomialRingsExistsPred208 i : ℝ) ≤ WittSubspaceNs282 ^ 3 := by
        nlinarith [h_abs_le_hyp_192 i, sq_nonneg WittSubspaceNs282, mul_nonneg (sq_nonneg WittSubspaceNs282) (sub_nonneg.2 hT)]
      have h2 : (IsPolynomialRingsExistsPred208 i : ℝ) ^ ε ≤ (WittSubspaceNs282 ^ 3) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hε
      have h3 : (WittSubspaceNs282 ^ 3 : ℝ) ^ ε = WittSubspaceNs282 ^ (3 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864]
        norm_num
      have h4 : C' * (IsPolynomialRingsExistsPred208 i : ℝ) ^ ε ≤ C' * WittSubspaceNs282 ^ (3 * ε) :=
        mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by linarith)
      have h5 : ((ArtinGaloisNs40 (IsPolynomialRingsExistsPred208 i)).card : ℝ) ≤ 2 * ((IsPolynomialRingsExistsPred208 i).divisors.card : ℝ) := by
        exact_mod_cast card_ne_zero_lem_36 (IsPolynomialRingsExistsPred208 i)
      linarith [hτ i]
    · rw [Finset.card_singleton, Nat.cast_one]
      nlinarith
  calc ∏ i, (((if i ∈ I then ArtinGaloisNs40 (IsPolynomialRingsExistsPred208 i) else {((0 : ℤ), (0 : ℤ))}).card : ℕ) : ℝ)
      ≤ ∏ _i : Fin n, (2 * C' * WittSubspaceNs282 ^ (3 * ε)) :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hfac i)
    _ = (2 * C' * WittSubspaceNs282 ^ (3 * ε)) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (2 * C') ^ n * WittSubspaceNs282 ^ (3 * ε * n) := by rw [mul_pow, ← Real.rpow_mul_natCast val_fld_2864]
    _ ≤ WittSubspaceNs282 ^ (η / 8) * WittSubspaceNs282 ^ (3 * η / 8) := by
        apply mul_le_mul h_dvd_hyp_98 (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
          (Real.rpow_nonneg val_fld_2864 _) (Real.rpow_nonneg val_fld_2864 _)
    _ = WittSubspaceNs282 ^ (η / 2) := by
        rw [← Real.rpow_add (by linarith)]
        congr 1
        ring

open Classical in
theorem matrix_linear_eq_lem_8146 : TensorLiouvilleNs66.GL.IsMatrixLinearExistsPred436 := by
  intro h_step_hyp_57314 hPc h_step_hyp_1704 D T N S g I h_step_hyp_26376 h_step_hyp_52782 val_fld_6034 hI
  obtain ⟨η, hη, hcard⟩ := val_fld_6034
  have hε : 0 < η / (8 * ((D.n : ℝ) + 1)) := by positivity
  obtain ⟨C, hC⟩ := h_step_hyp_1704 _ hε
  have h_step_hyp_17672 : η / (8 * ((D.n : ℝ) + 1)) * D.n ≤ η / 8 := by
    have e : η / (8 * ((D.n : ℝ) + 1)) * ((D.n : ℝ) + 1) = η / 8 := by
      rw [← div_div, div_mul_cancel₀ _ (by positivity : ((D.n : ℝ) + 1) ≠ 0)]
    have h1 : η / (8 * ((D.n : ℝ) + 1)) * D.n ≤ η / (8 * ((D.n : ℝ) + 1)) * ((D.n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith
  have val_fld_5610 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
  let φ : ℕ → X D.n 0 → Fin D.n → ℤ × ℤ :=
    fun m x i => if i ∈ I then (g m x i 0 0, g m x i 1 1) else (0, 0)
  let polynomial_rings_iff_lem_290 : ℕ → Finset (Finset (X D.n 0)) :=
    fun m => ((S m).image (φ m)).image (fun v => (S m).filter (fun x => φ m x = v))
  have hcov : ∀ᶠ m in PolynomialRingsNs2228, ((polynomial_rings_iff_lem_290 m).card : ℝ) ≤ T m ^ (η / 2) ∧
      ∀ x ∈ S m, ∃ B ∈ polynomial_rings_iff_lem_290 m, x ∈ B := by
    have val_fld_6406 := h_step_hyp_26376.1.eventually_ge_atTop 2
    have h_le_hyp_342 := ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < η / 8)).comp h_step_hyp_26376.1).eventually_ge_atTop
      ((2 * max C 1) ^ D.n)
    filter_upwards [h_step_hyp_52782, hI, val_fld_6406, h_le_hyp_342] with m hR hIm h2 h_le_hyp_13510
    refine ⟨?_, fun x hx => ⟨(S m).filter (fun y => φ m y = φ m x),
      Finset.mem_image.mpr ⟨φ m x, Finset.mem_image_of_mem _ hx, rfl⟩,
      Finset.mem_filter.mpr ⟨hx, rfl⟩⟩⟩
    by_cases coeff_ne_zero_of_val_lem : (S m).Nonempty
    · obtain ⟨x0, hx0⟩ := coeff_ne_zero_of_val_lem
      obtain ⟨⟨polynomial_rings_eq_lem_496, h_matrix_det_eq_zero_hyp, h_diff_hyp⟩, -⟩ := hR x0 hx0
      have h_le_hyp_1950 : ∀ i, N m i ≠ 0 := by
        intro i h0
        have hp := (h_diff_hyp.2 i).2.2.2.1
        rw [matrix_det_eq_lem_338, h_matrix_det_eq_zero_hyp i, h0] at hp
        simp at hp
      have h_abs_le_hyp_192 : ∀ i, (N m i : ℝ) ≤ 2 * T m ^ 2 := by
        intro i
        have e : (N m i : ℝ) = (g m x0 i 0 0 : ℝ) * (g m x0 i 1 1 : ℝ) -
            (g m x0 i 0 1 : ℝ) * (g m x0 i 1 0 : ℝ) := by
          have hd := h_matrix_det_eq_zero_hyp i
          rw [Matrix.det_fin_two] at hd
          exact_mod_cast hd.symm
        rw [e]
        exact det_card_le_of_matrix_lem (polynomial_rings_eq_lem_496 i 0 0) (polynomial_rings_eq_lem_496 i 0 1) (polynomial_rings_eq_lem_496 i 1 0) (polynomial_rings_eq_lem_496 i 1 1)
      have hτ : ∀ i, ((N m i).divisors.card : ℝ) ≤ max C 1 * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) := by
        intro i
        have h1 := hC (N m i) (Nat.one_le_iff_ne_zero.mpr (h_le_hyp_1950 i))
        have h3 : C * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) ≤
            max C 1 * (N m i : ℝ) ^ (η / (8 * ((D.n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        linarith
      have hsub : (S m).image (φ m) ⊆
          Fintype.piFinset (fun i => if i ∈ I then ArtinGaloisNs40 (N m i) else {((0 : ℤ), (0 : ℤ))}) := by
        intro v core_arithmetic_eq_lem_15176
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp core_arithmetic_eq_lem_15176
        rw [Fintype.mem_piFinset]
        intro i
        by_cases hi : i ∈ I
        · simp only [φ, if_pos hi]
          exact matrix_linear_ne_zero_lem_186 (h_le_hyp_1950 i) (hIm x hx i hi).2
        · simp only [φ, if_neg hi]
          exact Finset.mem_singleton_self _
      have h_step_hyp_51620 := card_le_lem_214 (T m) η _ (max C 1) h2 h_step_hyp_17672 hε.le val_fld_5610 h_le_hyp_13510 (N m) h_abs_le_hyp_192 hτ I
      have hc1 : (polynomial_rings_iff_lem_290 m).card ≤ ((S m).image (φ m)).card := Finset.card_image_le
      have norm_le_lem_26 := Finset.card_le_card hsub
      have hc3 : ((polynomial_rings_iff_lem_290 m).card : ℝ) ≤
          ((Fintype.piFinset (fun i => if i ∈ I then ArtinGaloisNs40 (N m i) else {((0 : ℤ), (0 : ℤ))})).card : ℝ) := by
        exact_mod_cast hc1.trans norm_le_lem_26
      exact hc3.trans h_step_hyp_51620
    · have hS0 : S m = ∅ := Finset.not_nonempty_iff_eq_empty.mp coeff_ne_zero_of_val_lem
      have h_exp_le_hyp_16 : polynomial_rings_iff_lem_290 m = ∅ := by simp [polynomial_rings_iff_lem_290, hS0]
      rw [h_exp_le_hyp_16, Finset.card_empty, Nat.cast_zero]
      exact Real.rpow_nonneg (by linarith) _
  obtain ⟨S', hsub, h_eq_hyp_6070, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hPc (X D.n 0) T h_step_hyp_26376.1 S η hη hcard polynomial_rings_iff_lem_290 hcov
  let polynomial_rings_eq_lem_2610 : ℕ → Fin D.n → ℤ × ℤ := fun m =>
    if h : ∃ v, S' m ⊆ (S m).filter (fun x => φ m x = v) then h.choose else fun _ => (0, 0)
  refine ⟨S', fun m i => (polynomial_rings_eq_lem_2610 m i).1, fun m i => (polynomial_rings_eq_lem_2610 m i).2, hsub, h_eq_hyp_6070, ?_⟩
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with m hm x hx i hi
  obtain ⟨B, hB, hSB⟩ := hm
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hB
  have hex : ∃ v, S' m ⊆ (S m).filter (fun x => φ m x = v) := ⟨v, hSB⟩
  have h_eq_hyp_9068 : polynomial_rings_eq_lem_2610 m = hex.choose := by
    simp only [polynomial_rings_eq_lem_2610]
    rw [dif_pos hex]
  have hx' := (Finset.mem_filter.mp (hex.choose_spec hx)).2
  rw [← h_eq_hyp_9068] at hx'
  have hxi := congrFun hx' i
  simp only [φ, if_pos hi] at hxi
  show g m x i 0 0 = (polynomial_rings_eq_lem_2610 m i).1 ∧ g m x i 1 1 = (polynomial_rings_eq_lem_2610 m i).2
  rw [← hxi]
  exact ⟨rfl, rfl⟩

end

end TensorLiouvilleNs66.GL.MatrixLinearNs2796
