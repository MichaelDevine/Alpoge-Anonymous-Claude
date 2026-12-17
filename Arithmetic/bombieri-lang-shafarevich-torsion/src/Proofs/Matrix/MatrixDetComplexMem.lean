import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet119

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.H.AuxNs1175

open Metric

theorem complex_dist_mem_lem_9 {u : ℂ} (hu : 0 < u.im) : aux_sym_1422.aux_sym_2758 u ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, aux_sym_1422.norm_eq_lem_101]
  have := Real.pi_pos
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith)
    _ = 1 := Real.exp_zero

theorem eq_of_complex_lem_587 {n : ℕ} (P : aux_sym_1422.AuxStruct203 n) (u : ℂ) (k : Fin n) :
    (P.β u k).re = (P.e k : ℝ) * u.re + (P.φ k (aux_sym_1422.aux_sym_2758 u)).re := by
  simp [aux_sym_1422.AuxStruct203.β]

theorem of_complex_lem_466 {n : ℕ} (P : aux_sym_1422.AuxStruct203 n) (u : ℂ) (k : Fin n) :
    (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (aux_sym_1422.aux_sym_2758 u)).im := by
  simp [aux_sym_1422.AuxStruct203.β]

theorem norm_le_of_complex_lem_54 {n : ℕ} (P : aux_sym_1422.AuxStruct203 n) {u : ℂ} (hu : 0 < u.im) (k : Fin n) :
    ‖P.φ k (aux_sym_1422.aux_sym_2758 u)‖ ≤ |P.B| :=
  (P.bound k _ (complex_dist_mem_lem_9 hu)).trans (le_abs_self _)

theorem sum_le_of_complex_lem_2 {n : ℕ} (P : aux_sym_1422.AuxStruct203 n) {u : ℂ} (hu : u ∈ aux_sym_1422.R) (k : Fin n) :
    |(P.β u k).re| ≤ (∑ j, (P.e j : ℝ)) + |P.B| ∧
      (P.e k : ℝ) * u.im + P.aux_sym_3129 ≤ (P.β u k).im := by
  obtain ⟨h0, h1, h2⟩ := hu
  have hpos : 0 < u.im := by linarith
  have hφ := norm_le_of_complex_lem_54 P hpos k
  have h_step_44514 : (P.e k : ℝ) ≤ ∑ j, (P.e j : ℝ) :=
    Finset.single_le_sum (f := fun j => (P.e j : ℝ)) (fun j _ => Nat.cast_nonneg _)
      (Finset.mem_univ k)
  have he0 : (0 : ℝ) ≤ P.e k := Nat.cast_nonneg _
  constructor
  · rw [eq_of_complex_lem_587]
    have h3 := Complex.abs_re_le_norm (P.φ k (aux_sym_1422.aux_sym_2758 u))
    have h4 : |(P.e k : ℝ) * u.re| ≤ P.e k := by
      rw [abs_mul, abs_of_nonneg he0, abs_of_nonneg h0]
      nlinarith
    calc |(P.e k : ℝ) * u.re + (P.φ k (aux_sym_1422.aux_sym_2758 u)).re|
        ≤ |(P.e k : ℝ) * u.re| + |(P.φ k (aux_sym_1422.aux_sym_2758 u)).re| := abs_add_le _ _
      _ ≤ (∑ j, (P.e j : ℝ)) + |P.B| := by linarith
  · rw [of_complex_lem_466]
    have := P.complex_dist_fld k _ (complex_dist_mem_lem_9 hpos)
    linarith

theorem eq_of_matrix_complex_lem_133 {g : Matrix (Fin 2) (Fin 2) ℤ} {z w : ℂ} (h : aux_sym_1422.matrixDetComplexDef_46 g z w) :
    (g 0 0 : ℝ) * z.re + g 0 1 = w.re * ((g 1 0 : ℝ) * z.re + g 1 1) - w.im * ((g 1 0 : ℝ) * z.im) ∧
      (g 0 0 : ℝ) * z.im = w.im * ((g 1 0 : ℝ) * z.re + g 1 1) + w.re * ((g 1 0 : ℝ) * z.im) := by
  have h2 := h.2
  constructor
  · have := congrArg Complex.re h2
    simp [Complex.mul_re, Complex.mul_im] at this
    linarith
  · have := congrArg Complex.im h2
    simp [Complex.mul_re, Complex.mul_im] at this
    linarith

theorem aux_eq_zero_lem_1208 (m : ℤ) : (m : ℝ) = 0 ∨ 1 ≤ |(m : ℝ)| := by
  rcases eq_or_ne m 0 with h | h
  · left; simp [h]
  · right
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs h
    rw [← Int.cast_abs]
    exact_mod_cast this

theorem aux_lem_3324 (a b c d x1 aux_sym_2778 aux_sym_9368 y2 : ℝ)
    (aux_sym_8919 : a * x1 + b = aux_sym_9368 * (c * x1 + d) - y2 * (c * aux_sym_2778))
    (aux_sym_6739 : a * aux_sym_2778 = y2 * (c * x1 + d) + aux_sym_9368 * (c * aux_sym_2778)) :
    y2 * ((c * x1 + d) ^ 2 + (c * aux_sym_2778) ^ 2) = (a * d - b * c) * aux_sym_2778 := by
  linear_combination (-(c * x1 + d)) * aux_sym_6739 + (c * aux_sym_2778) * aux_sym_8919

theorem aux_le_lem_5892 (A X : ℝ) (hA : 1 ≤ A) (hX : 1 ≤ X) :
    A * X + A ^ 2 * X * A ≤ 2 * A ^ 3 * X ^ 2 ∧ A * X * (A * X) + A * (A * X) ≤ 2 * A ^ 2 * X ^ 2 ∧
      A * (A * X) + X + 2 * A ^ 3 * X ^ 2 * A ≤ 4 * A ^ 4 * X ^ 2 ∧
        2 * A ^ 3 * X ^ 2 ≤ 4 * A ^ 4 * X ^ 2 ∧ A ^ 2 * X ≤ 4 * A ^ 4 * X ^ 2 ∧
          X ≤ 4 * A ^ 4 * X ^ 2 ∧ 2 * A * X ≤ 4 * A ^ 4 * X ^ 2 := by
  have h_step_26865 : X ≤ X ^ 2 := by nlinarith
  have hA2 : A ≤ A ^ 2 := by nlinarith
  have aux_sym_5044 : A ^ 2 ≤ A ^ 3 := by nlinarith
  have h_step_11514 : A ^ 3 ≤ A ^ 4 := by nlinarith
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have aux_sym_9466 : 1 ≤ A ^ 4 := by nlinarith
  have e1 : A * X ≤ A ^ 3 * X ^ 2 := by nlinarith
  have e2 : A ^ 2 * X * A = A ^ 3 * X := by ring
  have aux_sym_7858 : A ^ 3 * X ≤ A ^ 3 * X ^ 2 := by nlinarith
  have aux_sym_755 : A * X * (A * X) = A ^ 2 * X ^ 2 := by ring
  have aux_sym_6595 : A * (A * X) ≤ A ^ 2 * X ^ 2 := by nlinarith
  have aux_sym_8197 : A ^ 2 * X ^ 2 ≤ A ^ 4 * X ^ 2 := by nlinarith
  have h_step_33036 : X ≤ A ^ 4 * X ^ 2 := by nlinarith
  have aux_sym_8291 : 2 * A ^ 3 * X ^ 2 * A = 2 * A ^ 4 * X ^ 2 := by ring
  have aux_sym_1340 : A ^ 3 * X ^ 2 ≤ A ^ 4 * X ^ 2 := by nlinarith
  have aux_sym_10327 : A ^ 2 * X ≤ A ^ 4 * X ^ 2 := by nlinarith
  have h_step_19138 : A * X ≤ A ^ 4 * X ^ 2 := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem aux_le_lem_1101 (a b c d x1 aux_sym_2778 aux_sym_9368 y2 K aux_sym_3129 X A : ℝ)
    (ha : a = 0 ∨ 1 ≤ |a|) (hc : c = 0 ∨ 1 ≤ |c|) (hd : d = 0 ∨ 1 ≤ |d|)
    (hx1 : |x1| ≤ K) (hx2 : |aux_sym_9368| ≤ K) (hy0 : 0 < aux_sym_3129) (hy1 : aux_sym_3129 ≤ aux_sym_2778) (hy2 : aux_sym_3129 ≤ y2)
    (hN : 0 < a * d - b * c) (hNX : a * d - b * c ≤ X) (hX : 1 ≤ X)
    (hA1 : 1 ≤ A) (hKA : K ≤ A) (hyA : aux_sym_3129⁻¹ ≤ A)
    (aux_sym_8919 : a * x1 + b = aux_sym_9368 * (c * x1 + d) - y2 * (c * aux_sym_2778))
    (aux_sym_6739 : a * aux_sym_2778 = y2 * (c * x1 + d) + aux_sym_9368 * (c * aux_sym_2778)) :
    |a| ≤ 4 * A ^ 4 * X ^ 2 ∧ |b| ≤ 4 * A ^ 4 * X ^ 2 ∧ |c| ≤ 4 * A ^ 4 * X ^ 2 ∧
      |d| ≤ 4 * A ^ 4 * X ^ 2 := by
  obtain ⟨f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, aux_sym_6272⟩ := aux_le_lem_5892 A X hA1 hX
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hx1
  have h_step_37854 : 0 ≤ A := by linarith
  have h_step_43492 : 1 ≤ A * aux_sym_3129 := by
    have := mul_le_mul_of_nonneg_right hyA hy0.le
    rwa [inv_mul_cancel₀ hy0.ne'] at this
  have h_step_54353 : 0 ≤ X := by linarith
  have h_step_10008 : 0 ≤ A * X := mul_nonneg h_step_37854 h_step_54353
  have h_step_25633 : 0 < aux_sym_2778 := by linarith
  have h_step_35836 : 0 < y2 := by linarith
  have h_step_5427 : ∀ t M : ℝ, 0 ≤ t → t * aux_sym_3129 ≤ M → t ≤ A * M := by
    intro t M ht h
    calc t = t * 1 := by ring
      _ ≤ t * (A * aux_sym_3129) := mul_le_mul_of_nonneg_left h_step_43492 ht
      _ = A * (t * aux_sym_3129) := by ring
      _ ≤ A * M := mul_le_mul_of_nonneg_left h h_step_37854
  have key := aux_lem_3324 a b c d x1 aux_sym_2778 aux_sym_9368 y2 aux_sym_8919 aux_sym_6739
  rcases hc with hc0 | hc1
  ·
    subst hc0
    have aux_sym_5150 : 0 < a * d := by linarith
    have aux_sym_4153 : 1 ≤ |a| := by
      rcases ha with h | h
      · simp [h] at aux_sym_5150
      · exact h
    have aux_sym_1538 : 1 ≤ |d| := by
      rcases hd with h | h
      · simp [h] at aux_sym_5150
      · exact h
    have h_step_40797 : |a| * |d| ≤ X := by
      rw [← abs_mul, abs_of_pos aux_sym_5150]; linarith
    have h_step_51493 : |a| ≤ X :=
      (le_mul_of_one_le_right (abs_nonneg a) aux_sym_1538).trans h_step_40797
    have h_step_17414 : |d| ≤ X :=
      (le_mul_of_one_le_left (abs_nonneg d) aux_sym_4153).trans h_step_40797
    have hb : b = aux_sym_9368 * d - a * x1 := by linarith
    have h_step_46079 : |b| ≤ 2 * A * X := by
      rw [hb]
      calc |aux_sym_9368 * d - a * x1| ≤ |aux_sym_9368 * d| + |a * x1| := abs_sub _ _
        _ = |aux_sym_9368| * |d| + |a| * |x1| := by rw [abs_mul, abs_mul]
        _ ≤ A * X + X * A := by
            apply add_le_add
            · exact mul_le_mul (hx2.trans hKA) h_step_17414 (abs_nonneg _) h_step_37854
            · exact mul_le_mul h_step_51493 (hx1.trans hKA) (abs_nonneg _) h_step_54353
        _ = 2 * A * X := by ring
    have h_step_8279 : |(0 : ℝ)| ≤ 4 * A ^ 4 * X ^ 2 := by
      rw [abs_zero]; linarith
    exact ⟨by linarith, by linarith, h_step_8279, by linarith⟩
  ·
    have aux_sym_514 : 1 ≤ c ^ 2 := by
      have := one_le_pow₀ (n := 2) hc1
      rwa [sq_abs] at this
    have hcc : |c| ≤ c ^ 2 := by
      have : |c| * 1 ≤ |c| * |c| := mul_le_mul_of_nonneg_left hc1 (abs_nonneg c)
      rw [mul_one, abs_mul_abs_self] at this
      rwa [sq]
    generalize hp : c * x1 + d = p at aux_sym_8919 aux_sym_6739 key
    generalize h_step_3918 : a * d - b * c = N at hN hNX key
    have hq : aux_sym_2778 * (c ^ 2 * aux_sym_2778 * y2) ≤ aux_sym_2778 * N := by
      have : y2 * (c * aux_sym_2778) ^ 2 ≤ y2 * (p ^ 2 + (c * aux_sym_2778) ^ 2) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg p)) h_step_35836.le
      calc aux_sym_2778 * (c ^ 2 * aux_sym_2778 * y2) = y2 * (c * aux_sym_2778) ^ 2 := by ring
        _ ≤ y2 * (p ^ 2 + (c * aux_sym_2778) ^ 2) := this
        _ = aux_sym_2778 * N := by rw [key]; ring
    have h_step_41669 : c ^ 2 * aux_sym_2778 * y2 ≤ N := le_of_mul_le_mul_left hq h_step_25633
    have h_step_5567 : c ^ 2 * aux_sym_2778 * y2 ≤ X := h_step_41669.trans hNX
    have h1 : aux_sym_2778 * aux_sym_3129 ≤ X := by
      have : 1 * aux_sym_2778 * aux_sym_3129 ≤ c ^ 2 * aux_sym_2778 * y2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right aux_sym_514 h_step_25633.le) hy2 hy0.le (by positivity)
      linarith
    have h2 : y2 * aux_sym_3129 ≤ X := by
      have : 1 * aux_sym_3129 * y2 ≤ c ^ 2 * aux_sym_2778 * y2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul aux_sym_514 hy1 hy0.le (by positivity)) h_step_35836.le
      linarith
    have h_step_21546 : aux_sym_2778 ≤ A * X := h_step_5427 aux_sym_2778 X h_step_25633.le h1
    have h_step_30561 : y2 ≤ A * X := h_step_5427 y2 X h_step_35836.le h2
    have h_step_21068 : |c| * aux_sym_2778 ≤ A * X := by
      apply h_step_5427 _ _ (by positivity)
      have h5 : |c| * aux_sym_2778 * aux_sym_3129 ≤ c ^ 2 * aux_sym_2778 * aux_sym_3129 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc h_step_25633.le) hy0.le
      have aux_sym_10106 : c ^ 2 * aux_sym_2778 * aux_sym_3129 ≤ c ^ 2 * aux_sym_2778 * y2 :=
        mul_le_mul_of_nonneg_left hy2 (by positivity)
      linarith
    have h_step_31711 : |c| ≤ A ^ 2 * X := by
      have h_step_21241 : aux_sym_3129 * aux_sym_3129 ≤ aux_sym_2778 * y2 := mul_le_mul hy1 hy2 hy0.le h_step_25633.le
      have h7 : c ^ 2 * aux_sym_3129 ≤ A * X := by
        apply h_step_5427 _ _ (by positivity)
        have : c ^ 2 * (aux_sym_3129 * aux_sym_3129) ≤ c ^ 2 * (aux_sym_2778 * y2) := mul_le_mul_of_nonneg_left h_step_21241 (sq_nonneg c)
        calc c ^ 2 * aux_sym_3129 * aux_sym_3129 = c ^ 2 * (aux_sym_3129 * aux_sym_3129) := by ring
          _ ≤ c ^ 2 * (aux_sym_2778 * y2) := this
          _ = c ^ 2 * aux_sym_2778 * y2 := by ring
          _ ≤ X := h_step_5567
      have h_step_256 : c ^ 2 ≤ A * (A * X) := h_step_5427 _ _ (sq_nonneg c) h7
      calc |c| ≤ c ^ 2 := hcc
        _ ≤ A * (A * X) := h_step_256
        _ = A ^ 2 * X := by ring
    have hp2 : p ^ 2 * aux_sym_3129 ≤ A * X * X := by
      have h_step_42554 : y2 * p ^ 2 ≤ N * aux_sym_2778 := by
        rw [← key]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) h_step_35836.le
      have h_step_11541 : N * aux_sym_2778 ≤ X * (A * X) := mul_le_mul hNX h_step_21546 h_step_25633.le h_step_54353
      have h12 : aux_sym_3129 * p ^ 2 ≤ y2 * p ^ 2 := mul_le_mul_of_nonneg_right hy2 (sq_nonneg p)
      calc p ^ 2 * aux_sym_3129 = aux_sym_3129 * p ^ 2 := by ring
        _ ≤ X * (A * X) := by linarith
        _ = A * X * X := by ring
    have hpX : |p| ≤ A * X := by
      have h13 : p ^ 2 ≤ A * (A * X * X) := h_step_5427 _ _ (sq_nonneg p) hp2
      have h_step_24143 : p ^ 2 ≤ (A * X) ^ 2 := by
        calc p ^ 2 ≤ A * (A * X * X) := h13
          _ = (A * X) ^ 2 := by ring
      exact abs_le_of_sq_le_sq h_step_24143 h_step_10008
    have h_step_17414 : |d| ≤ 2 * A ^ 3 * X ^ 2 := by
      have hd' : d = p - c * x1 := by rw [← hp]; ring
      rw [hd']
      calc |p - c * x1| ≤ |p| + |c * x1| := abs_sub _ _
        _ = |p| + |c| * |x1| := by rw [abs_mul]
        _ ≤ A * X + A ^ 2 * X * A := by
            apply add_le_add hpX
            exact mul_le_mul h_step_31711 (hx1.trans hKA) (abs_nonneg _) (by positivity)
        _ ≤ 2 * A ^ 3 * X ^ 2 := f1
    have h_step_51493 : |a| ≤ 2 * A ^ 3 * X ^ 2 := by
      have h_step_8262 : |a| * aux_sym_2778 ≤ 2 * A ^ 2 * X ^ 2 := by
        have : |a| * aux_sym_2778 = |y2 * p + aux_sym_9368 * (c * aux_sym_2778)| := by
          rw [← aux_sym_6739, abs_mul, abs_of_pos h_step_25633]
        rw [this]
        calc |y2 * p + aux_sym_9368 * (c * aux_sym_2778)| ≤ |y2 * p| + |aux_sym_9368 * (c * aux_sym_2778)| := abs_add_le _ _
          _ = y2 * |p| + |aux_sym_9368| * (|c| * aux_sym_2778) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos h_step_35836, abs_of_pos h_step_25633]
          _ ≤ A * X * (A * X) + A * (A * X) := by
              apply add_le_add
              · exact mul_le_mul h_step_30561 hpX (abs_nonneg _) h_step_10008
              · exact mul_le_mul (hx2.trans hKA) h_step_21068 (by positivity) h_step_37854
          _ ≤ 2 * A ^ 2 * X ^ 2 := f2
      have h_step_17156 : |a| * aux_sym_3129 ≤ 2 * A ^ 2 * X ^ 2 := by
        have := mul_le_mul_of_nonneg_left hy1 (abs_nonneg a)
        linarith
      have h_step_16774 : |a| ≤ A * (2 * A ^ 2 * X ^ 2) := h_step_5427 _ _ (abs_nonneg a) h_step_17156
      calc |a| ≤ A * (2 * A ^ 2 * X ^ 2) := h_step_16774
        _ = 2 * A ^ 3 * X ^ 2 := by ring
    have h_step_46079 : |b| ≤ 4 * A ^ 4 * X ^ 2 := by
      have hb' : b = aux_sym_9368 * p - y2 * (c * aux_sym_2778) - a * x1 := by linarith
      have h_step_36220 : y2 * (|c| * aux_sym_2778) ≤ X := by
        have : y2 * (|c| * aux_sym_2778) ≤ y2 * (c ^ 2 * aux_sym_2778) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcc h_step_25633.le) h_step_35836.le
        calc y2 * (|c| * aux_sym_2778) ≤ y2 * (c ^ 2 * aux_sym_2778) := this
          _ = c ^ 2 * aux_sym_2778 * y2 := by ring
          _ ≤ X := h_step_5567
      rw [hb']
      calc |aux_sym_9368 * p - y2 * (c * aux_sym_2778) - a * x1| ≤ |aux_sym_9368 * p - y2 * (c * aux_sym_2778)| + |a * x1| := abs_sub _ _
        _ ≤ |aux_sym_9368 * p| + |y2 * (c * aux_sym_2778)| + |a * x1| := by
            have := abs_sub (aux_sym_9368 * p) (y2 * (c * aux_sym_2778)); linarith
        _ = |aux_sym_9368| * |p| + y2 * (|c| * aux_sym_2778) + |a| * |x1| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos h_step_35836, abs_of_pos h_step_25633]
        _ ≤ A * (A * X) + X + 2 * A ^ 3 * X ^ 2 * A := by
            apply add_le_add (add_le_add ?_ h_step_36220)
            · exact mul_le_mul h_step_51493 (hx1.trans hKA) (abs_nonneg _) (by positivity)
            · exact mul_le_mul (hx2.trans hKA) hpX (abs_nonneg _) h_step_37854
        _ ≤ 4 * A ^ 4 * X ^ 2 := aux_sym_2616
    exact ⟨by linarith, h_step_46079, by linarith, by linarith⟩

end aux_sym_1422.H.AuxNs1175

namespace aux_sym_1422.H

open aux_sym_1422.H.AuxNs1175 in
theorem aux_lem_21042 : matrixDetComplexDef_51 := by
  intro n P
  refine ⟨4 * (1 + ((∑ j, (P.e j : ℝ)) + |P.B|) + P.aux_sym_3129⁻¹) ^ 4, ?_⟩
  intro X u g i k hX hu hrel aux_sym_6395
  have aux_sym_6026 := sum_le_of_complex_lem_2 P hu i
  have h_step_2843 := sum_le_of_complex_lem_2 P hu k
  have he0 : ∀ j, (0 : ℝ) ≤ (P.e j : ℝ) * u.im := fun j =>
    mul_nonneg (Nat.cast_nonneg _) (by linarith [hu.2.2])
  obtain ⟨aux_sym_8919, aux_sym_6739⟩ := eq_of_matrix_complex_lem_133 hrel
  have hdet' : (g.det : ℝ) = (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  have hpos : (0 : ℝ) < g.det := by exact_mod_cast hrel.1
  have hK0 : (0 : ℝ) ≤ (∑ j, (P.e j : ℝ)) + |P.B| := (abs_nonneg _).trans aux_sym_6026.1
  have hy : 0 < P.aux_sym_3129 := P.fld_2935
  have hs := aux_le_lem_1101 (g 0 0) (g 0 1) (g 1 0) (g 1 1) (P.β u i).re (P.β u i).im
    (P.β u k).re (P.β u k).im ((∑ j, (P.e j : ℝ)) + |P.B|) P.aux_sym_3129 X
    (1 + ((∑ j, (P.e j : ℝ)) + |P.B|) + P.aux_sym_3129⁻¹)
    (aux_eq_zero_lem_1208 _) (aux_eq_zero_lem_1208 _) (aux_eq_zero_lem_1208 _) aux_sym_6026.1 h_step_2843.1 hy
    (by linarith [aux_sym_6026.2, he0 i]) (by linarith [h_step_2843.2, he0 k]) (by rw [← hdet']; exact hpos)
    (by rw [← hdet']; exact aux_sym_6395) hX (by have := inv_pos.2 hy; linarith)
    (by have := inv_pos.2 hy; linarith) (by linarith) aux_sym_8919 aux_sym_6739
  intro a b
  fin_cases a <;> fin_cases b
  · exact hs.1
  · exact hs.2.1
  · exact hs.2.2.1
  · exact hs.2.2.2

end aux_sym_1422.H
