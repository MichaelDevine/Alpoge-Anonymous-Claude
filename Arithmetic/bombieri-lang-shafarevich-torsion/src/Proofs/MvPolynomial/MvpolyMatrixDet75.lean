import Mathlib
import Proofs.Matrix.MatrixDetComplexMem
import Proofs.Submodule.SubmoduleLinearMapRingHom
import Proofs.Calculus.ComplexDerivDistEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.H.AuxNs1175

open Metric

noncomputable section

def aux_sym_4076 {n : ℕ} (P : aux_sym_1422.AuxStruct203 n) (i k : Fin n) (q : ℂ) : ℂ :=
  P.φ k q - (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q

def matrixDetComplexDef_39 {n : ℕ} (P : aux_sym_1422.AuxStruct203 n) (i k : Fin n) (C X : ℝ) : Set ℂ :=
  {u | u ∈ aux_sym_1422.R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
    aux_sym_1422.matrixDetComplexDef_46 g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → matrixDef_149 g)}

theorem aux_le_lem_6627 (c x1 d aux_sym_2778 y2 N : ℝ) (hy1 : 0 < aux_sym_2778) (hy2 : 0 ≤ y2)
    (key : y2 * ((c * x1 + d) ^ 2 + (c * aux_sym_2778) ^ 2) = N * aux_sym_2778) : c ^ 2 * aux_sym_2778 * y2 ≤ N := by
  have : y2 * (c * aux_sym_2778) ^ 2 ≤ y2 * ((c * x1 + d) ^ 2 + (c * aux_sym_2778) ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hy2
  have h : aux_sym_2778 * (c ^ 2 * aux_sym_2778 * y2) ≤ aux_sym_2778 * N := by
    calc aux_sym_2778 * (c ^ 2 * aux_sym_2778 * y2) = y2 * (c * aux_sym_2778) ^ 2 := by ring
      _ ≤ y2 * ((c * x1 + d) ^ 2 + (c * aux_sym_2778) ^ 2) := this
      _ = aux_sym_2778 * N := by rw [key]; ring
  exact le_of_mul_le_mul_left h hy1

theorem complex_ne_zero_of_matrix_det_lem_2 {n : ℕ} (P : aux_sym_1422.AuxStruct203 n) (i k : Fin n) (u : ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℤ) (X C0 : ℝ) (aux_sym_9197 : 1 ≤ P.aux_sym_3129 * C0) (aux_sym_2752 : 2 * |P.B| ≤ C0)
    (hX : 1 ≤ X) (hu : u ∈ aux_sym_1422.R) (hIm : C0 * X < u.im)
    (hrel : aux_sym_1422.matrixDetComplexDef_46 g (P.β u i) (P.β u k)) (aux_sym_6395 : (g.det : ℝ) ≤ X)
    (hpos : 0 < P.e i ∨ 0 < P.e k) (hns : i = k → matrixDef_149 g) :
    0 < P.e i ∧ 0 < P.e k ∧ i ≠ k ∧ g 1 1 ≠ 0 ∧ |(g 1 1 : ℝ)| ≤ X ∧
      aux_sym_4076 P i k (aux_sym_1422.aux_sym_2758 u) = (((g 0 1 : ℝ) / (g 1 1 : ℝ) : ℝ) : ℂ) := by
  obtain ⟨aux_sym_8919, aux_sym_6739⟩ := eq_of_matrix_complex_lem_133 hrel
  obtain ⟨hx1, hy1⟩ := sum_le_of_complex_lem_2 P hu i
  obtain ⟨hx2, hy2⟩ := sum_le_of_complex_lem_2 P hu k
  have hy0 := P.fld_2935
  have h_step_26431 : 1 ≤ u.im := hu.2.2
  have h_step_4220 : 0 < u.im := by linarith
  have h_step_13298 : (0 : ℝ) ≤ (P.e i : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) h_step_4220.le
  have h_step_30035 : (0 : ℝ) ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) h_step_4220.le
  have h_step_25633 : 0 < (P.β u i).im := by linarith
  have h_step_35836 : 0 < (P.β u k).im := by linarith
  have hdet' : (g.det : ℝ) = (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  have hN : (0 : ℝ) < g.det := by exact_mod_cast hrel.1
  have key := aux_lem_3324 _ _ _ _ _ _ _ _ aux_sym_8919 aux_sym_6739
  rw [← hdet'] at key
  have h_step_54353 : 0 < X := by linarith
  have hCX : X ≤ P.aux_sym_3129 * C0 * X := le_mul_of_one_le_left h_step_54353.le aux_sym_9197
  have hc : g 1 0 = 0 := by
    by_contra hc
    have hc1 : 1 ≤ |(g 1 0 : ℝ)| := (aux_eq_zero_lem_1208 _).resolve_left (by exact_mod_cast hc)
    have aux_sym_514 : 1 ≤ (g 1 0 : ℝ) ^ 2 := by
      have := one_le_pow₀ (n := 2) hc1
      rwa [sq_abs] at this
    have h_step_41669 := aux_le_lem_6627 _ _ _ _ _ _ h_step_25633 h_step_35836.le key
    have h1 : (P.β u i).im * (P.β u k).im ≤ (g 1 0 : ℝ) ^ 2 * (P.β u i).im * (P.β u k).im := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) aux_sym_514
    have h3 : X < (P.β u i).im * (P.β u k).im := by
      rcases hpos with he | he
      · have he1 : (1 : ℝ) ≤ P.e i := by exact_mod_cast he
        have h4 : u.im ≤ (P.β u i).im := by nlinarith
        have h5 : (P.β u i).im * P.aux_sym_3129 ≤ (P.β u i).im * (P.β u k).im :=
          mul_le_mul_of_nonneg_left (by linarith) h_step_25633.le
        have aux_sym_10106 : C0 * X * P.aux_sym_3129 < (P.β u i).im * P.aux_sym_3129 :=
          mul_lt_mul_of_pos_right (by linarith) hy0
        nlinarith
      · have he1 : (1 : ℝ) ≤ P.e k := by exact_mod_cast he
        have h4 : u.im ≤ (P.β u k).im := by nlinarith
        have h5 : P.aux_sym_3129 * (P.β u k).im ≤ (P.β u i).im * (P.β u k).im :=
          mul_le_mul_of_nonneg_right (by linarith) h_step_35836.le
        have aux_sym_10106 : P.aux_sym_3129 * (C0 * X) < P.aux_sym_3129 * (P.β u k).im :=
          mul_lt_mul_of_pos_left (by linarith) hy0
        nlinarith
    linarith
  have hcR : (g 1 0 : ℝ) = 0 := by exact_mod_cast hc
  rw [hcR] at aux_sym_8919 aux_sym_6739 hdet'
  simp only [zero_mul, zero_add, mul_zero, sub_zero, add_zero] at aux_sym_8919 aux_sym_6739 hdet'
  have aux_sym_5150 : (0 : ℝ) < (g 0 0 : ℝ) * g 1 1 := by rw [← hdet']; exact hN
  have ha0 : g 0 0 ≠ 0 := by
    intro h; rw [show (g 0 0 : ℝ) = 0 by exact_mod_cast h] at aux_sym_5150; simp at aux_sym_5150
  have aux_sym_6653 : g 1 1 ≠ 0 := by
    intro h; rw [show (g 1 1 : ℝ) = 0 by exact_mod_cast h] at aux_sym_5150; simp at aux_sym_5150
  have aux_sym_4153 : 1 ≤ |(g 0 0 : ℝ)| := (aux_eq_zero_lem_1208 _).resolve_left (by exact_mod_cast ha0)
  have aux_sym_1538 : 1 ≤ |(g 1 1 : ℝ)| := (aux_eq_zero_lem_1208 _).resolve_left (by exact_mod_cast aux_sym_6653)
  have h_step_40797 : |(g 0 0 : ℝ)| * |(g 1 1 : ℝ)| ≤ X := by
    rw [← abs_mul, abs_of_pos aux_sym_5150, ← hdet']; exact aux_sym_6395
  have h_step_51493 : |(g 0 0 : ℝ)| ≤ X :=
    (le_mul_of_one_le_right (abs_nonneg _) aux_sym_1538).trans h_step_40797
  have h_step_17414 : |(g 1 1 : ℝ)| ≤ X :=
    (le_mul_of_one_le_left (abs_nonneg _) aux_sym_4153).trans h_step_40797
  have hm : g 0 0 * (P.e i : ℤ) = g 1 1 * (P.e k : ℤ) := by
    by_contra hm
    have hm0 : g 0 0 * (P.e i : ℤ) - g 1 1 * (P.e k : ℤ) ≠ 0 := sub_ne_zero.2 hm
    have hm1 := (aux_eq_zero_lem_1208 (g 0 0 * (P.e i : ℤ) - g 1 1 * (P.e k : ℤ))).resolve_left
      (by exact_mod_cast hm0)
    push_cast at hm1
    rw [of_complex_lem_466, of_complex_lem_466] at aux_sym_6739
    have hsi : |(P.φ i (aux_sym_1422.aux_sym_2758 u)).im| ≤ |P.B| :=
      (Complex.abs_im_le_norm _).trans (norm_le_of_complex_lem_54 P h_step_4220 i)
    have hsk : |(P.φ k (aux_sym_1422.aux_sym_2758 u)).im| ≤ |P.B| :=
      (Complex.abs_im_le_norm _).trans (norm_le_of_complex_lem_54 P h_step_4220 k)
    have aux_sym_8385 : ((g 0 0 : ℝ) * P.e i - g 1 1 * P.e k) * u.im =
        (g 1 1 : ℝ) * (P.φ k (aux_sym_1422.aux_sym_2758 u)).im - g 0 0 * (P.φ i (aux_sym_1422.aux_sym_2758 u)).im := by
      linear_combination aux_sym_6739
    have hB : |(g 1 1 : ℝ) * (P.φ k (aux_sym_1422.aux_sym_2758 u)).im - g 0 0 * (P.φ i (aux_sym_1422.aux_sym_2758 u)).im| ≤
        2 * |P.B| * X := by
      calc _ ≤ |(g 1 1 : ℝ) * (P.φ k (aux_sym_1422.aux_sym_2758 u)).im| + |(g 0 0 : ℝ) * (P.φ i (aux_sym_1422.aux_sym_2758 u)).im| :=
            abs_sub _ _
        _ = |(g 1 1 : ℝ)| * |(P.φ k (aux_sym_1422.aux_sym_2758 u)).im| + |(g 0 0 : ℝ)| * |(P.φ i (aux_sym_1422.aux_sym_2758 u)).im| := by
            rw [abs_mul, abs_mul]
        _ ≤ X * |P.B| + X * |P.B| := by
            apply add_le_add
            · exact mul_le_mul h_step_17414 hsk (abs_nonneg _) h_step_54353.le
            · exact mul_le_mul h_step_51493 hsi (abs_nonneg _) h_step_54353.le
        _ = 2 * |P.B| * X := by ring
    have h7 : u.im ≤ |((g 0 0 : ℝ) * P.e i - g 1 1 * P.e k) * u.im| := by
      rw [abs_mul, abs_of_pos h_step_4220]
      exact le_mul_of_one_le_left h_step_4220.le hm1
    rw [aux_sym_8385] at h7
    have h_step_21241 : 2 * |P.B| * X ≤ C0 * X := mul_le_mul_of_nonneg_right aux_sym_2752 h_step_54353.le
    linarith
  have h_step_44514 : 0 < P.e k := by
    by_contra h
    have h0 : P.e k = 0 := by omega
    rw [h0] at hm
    simp only [Nat.cast_zero, mul_zero, mul_eq_zero, Nat.cast_eq_zero] at hm
    rcases hm with h1 | h1
    · exact ha0 h1
    · rcases hpos with h2 | h2 <;> omega
  have aux_sym_5070 : 0 < P.e i := by
    by_contra h
    have h0 : P.e i = 0 := by omega
    rw [h0] at hm
    simp only [Nat.cast_zero, mul_zero, zero_eq_mul, Nat.cast_eq_zero] at hm
    rcases hm with h1 | h1
    · exact aux_sym_6653 h1
    · omega
  have hik : i ≠ k := by
    intro hik
    subst hik
    have h_step_22395 : g 0 0 = g 1 1 := by
      have hpe : (P.e i : ℤ) ≠ 0 := by exact_mod_cast aux_sym_5070.ne'
      exact mul_right_cancel₀ hpe hm
    have h_step_38493 : (g 0 0 : ℝ) = g 1 1 := by exact_mod_cast h_step_22395
    have hb : (g 0 1 : ℝ) = 0 := by rw [h_step_38493] at aux_sym_8919; linarith
    have hb' : g 0 1 = 0 := by exact_mod_cast hb
    apply hns rfl
    refine ⟨g 0 0, ?_⟩
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply] <;> simp [hc, hb', h_step_22395]
  refine ⟨aux_sym_5070, h_step_44514, hik, aux_sym_6653, h_step_17414, ?_⟩
  have h2 := hrel.2
  have h_step_43568 : (g 1 0 : ℂ) = 0 := by exact_mod_cast hc
  rw [h_step_43568, zero_mul, zero_add] at h2
  simp only [aux_sym_1422.AuxStruct203.β] at h2
  have h_step_34844 : (g 0 0 : ℂ) * (P.e i : ℂ) = (g 1 1 : ℂ) * (P.e k : ℂ) := by exact_mod_cast hm
  have h_step_32486 : (P.e i : ℂ) ≠ 0 := by exact_mod_cast aux_sym_5070.ne'
  have h_step_21744 : (g 1 1 : ℂ) ≠ 0 := by exact_mod_cast aux_sym_6653
  have hr : (P.e k : ℂ) / (P.e i : ℂ) * (g 1 1 : ℂ) = (g 0 0 : ℂ) := by
    rw [div_mul_eq_mul_div, div_eq_iff h_step_32486]
    linear_combination (-1 : ℂ) * h_step_34844
  unfold aux_sym_4076
  push_cast
  rw [eq_div_iff h_step_21744]
  linear_combination (-1 : ℂ) * h2 + u * h_step_34844 - P.φ i (aux_sym_1422.aux_sym_2758 u) * hr


theorem eq_of_complex_lem_883 {u u' : ℂ} (hu : u ∈ aux_sym_1422.R) (hu' : u' ∈ aux_sym_1422.R) (h : aux_sym_1422.aux_sym_2758 u = aux_sym_1422.aux_sym_2758 u')
    (aux_sym_8919 : (u.re = 1 ∧ u'.re = 1) ∨ (u.re ≠ 1 ∧ u'.re ≠ 1)) : u = u' := by
  unfold aux_sym_1422.aux_sym_2758 at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h_step_23083 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm' : u = u' + m := by
    apply mul_left_cancel₀ h_step_23083
    rw [hm]; ring
  have h_step_2675 : u.re = u'.re + m := by rw [hm']; simp
  obtain ⟨a0, a1, _⟩ := hu
  obtain ⟨aux_sym_3389, aux_sym_8407, _⟩ := hu'
  have hm0 : m = 0 := by
    rcases aux_sym_8919 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : (m : ℝ) = 0 := by linarith
      exact_mod_cast this
    · have h_step_48525 : u.re < 1 := lt_of_le_of_ne a1 h1
      have h2' : u'.re < 1 := lt_of_le_of_ne aux_sym_8407 h2
      have hlt : (m : ℝ) < 1 := by linarith
      have hgt : (-1 : ℝ) < m := by linarith
      have hlt' : m < 1 := by exact_mod_cast hlt
      have h_step_33970 : -1 < m := by exact_mod_cast hgt
      omega
  rw [hm', hm0]; simp

theorem le_of_complex_lem_79 (Z : Set ℂ) : (aux_sym_1422.R ∩ aux_sym_1422.aux_sym_2758 ⁻¹' Z).encard ≤ 2 * Z.encard := by
  set T := aux_sym_1422.R ∩ aux_sym_1422.aux_sym_2758 ⁻¹' Z
  have hsplit : T = (T ∩ {u | u.re = 1}) ∪ (T ∩ {u | u.re ≠ 1}) := by
    ext u; by_cases h : u.re = 1 <;> simp [h]
  have h1 : (T ∩ {u | u.re = 1}).encard ≤ Z.encard := by
    have hinj : Set.InjOn aux_sym_1422.aux_sym_2758 (T ∩ {u | u.re = 1}) := by
      intro u hu u' hu' h
      exact eq_of_complex_lem_883 hu.1.1 hu'.1.1 h (Or.inl ⟨hu.2, hu'.2⟩)
    rw [← hinj.encard_image]
    apply Set.encard_le_encard
    rintro _ ⟨u, hu, rfl⟩
    exact hu.1.2
  have h2 : (T ∩ {u | u.re ≠ 1}).encard ≤ Z.encard := by
    have hinj : Set.InjOn aux_sym_1422.aux_sym_2758 (T ∩ {u | u.re ≠ 1}) := by
      intro u hu u' hu' h
      exact eq_of_complex_lem_883 hu.1.1 hu'.1.1 h (Or.inr ⟨hu.2, hu'.2⟩)
    rw [← hinj.encard_image]
    apply Set.encard_le_encard
    rintro _ ⟨u, hu, rfl⟩
    exact hu.1.2
  rw [hsplit, two_mul]
  exact (Set.encard_union_le _ _).trans (add_le_add h1 h2)

theorem aux_eq_lem_8349 (b d aux_sym_3389 d0 : ℤ) (hd : d ≠ 0) (aux_sym_6653 : d0 ≠ 0) (X : ℝ) (h_step_17414 : |(d : ℝ)| ≤ X)
    (h_step_10147 : |(d0 : ℝ)| ≤ X) (h : |(b : ℝ) / d - aux_sym_3389 / d0| < 1 / X ^ 2) :
    (b : ℝ) / d = aux_sym_3389 / d0 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have h_step_38275 : (d0 : ℝ) ≠ 0 := by exact_mod_cast aux_sym_6653
  by_contra aux_sym_8036
  have heq : (b : ℝ) / d - aux_sym_3389 / d0 = ((b * d0 - aux_sym_3389 * d : ℤ) : ℝ) / ((d : ℝ) * d0) := by
    push_cast; field_simp
  have hm : b * d0 - aux_sym_3389 * d ≠ 0 := by
    intro hm
    apply aux_sym_8036
    rw [div_eq_div_iff hdR h_step_38275]
    have : ((b * d0 - aux_sym_3389 * d : ℤ) : ℝ) = 0 := by exact_mod_cast hm
    push_cast at this
    linarith
  have hm1 := (aux_eq_zero_lem_1208 (b * d0 - aux_sym_3389 * d)).resolve_left (by exact_mod_cast hm)
  rw [heq, abs_div, abs_mul] at h
  have hpos : 0 < |(d : ℝ)| * |(d0 : ℝ)| := mul_pos (abs_pos.2 hdR) (abs_pos.2 h_step_38275)
  have h_step_54353 : 0 ≤ X := (abs_nonneg _).trans h_step_17414
  have hle : |(d : ℝ)| * |(d0 : ℝ)| ≤ X ^ 2 := by
    rw [sq]; exact mul_le_mul h_step_17414 h_step_10147 (abs_nonneg _) h_step_54353
  have h3 : 1 / X ^ 2 ≤ 1 / (|(d : ℝ)| * |(d0 : ℝ)|) := one_div_le_one_div_of_le hpos hle
  have h4 : 1 / (|(d : ℝ)| * |(d0 : ℝ)|) ≤ |((b * d0 - aux_sym_3389 * d : ℤ) : ℝ)| / (|(d : ℝ)| * |(d0 : ℝ)|) :=
    div_le_div_of_nonneg_right hm1 hpos.le
  linarith

theorem exp_lem_42 (C X t : ℝ) (hC : 1 ≤ C) (hX : 1 ≤ X) (ht : C * X < t) :
    Real.exp (-2 * Real.pi * t) < 1 / C ∧ 2 * C * X ^ 2 * Real.exp (-2 * Real.pi * t) < 1 := by
  have hE : Real.exp (2 * Real.pi * t) * Real.exp (-2 * Real.pi * t) = 1 := by
    rw [← Real.exp_add, show 2 * Real.pi * t + -2 * Real.pi * t = 0 by ring, Real.exp_zero]
  have hpi := Real.pi_gt_three
  have hCX : C ≤ C * X := le_mul_of_one_le_right (by linarith) hX
  have aux_sym_9449 : 0 < t := by linarith
  have hep := Real.exp_pos (-2 * Real.pi * t)
  have hq := Real.quadratic_le_exp_of_nonneg (x := 2 * Real.pi * t) (by positivity)
  constructor
  · have h1 : C < Real.exp (2 * Real.pi * t) := by nlinarith
    rw [lt_div_iff₀ (by linarith)]
    calc Real.exp (-2 * Real.pi * t) * C < Real.exp (-2 * Real.pi * t) * Real.exp (2 * Real.pi * t) :=
          mul_lt_mul_of_pos_left h1 hep
      _ = 1 := by rw [mul_comm, hE]
  · have h2 : (C * X) ^ 2 < t ^ 2 := by
      have : 0 ≤ C * X := by positivity
      nlinarith
    have h3 : C * X ^ 2 ≤ (C * X) ^ 2 := by
      have : C * X ^ 2 ≤ C * (C * X ^ 2) := le_mul_of_one_le_left (by positivity) hC
      nlinarith
    have h_step_51509 : 1 ≤ Real.pi ^ 2 := by nlinarith
    have h4 : 2 * t ^ 2 ≤ (2 * Real.pi * t) ^ 2 / 2 := by
      have : t ^ 2 ≤ Real.pi ^ 2 * t ^ 2 := le_mul_of_one_le_left (sq_nonneg t) h_step_51509
      calc 2 * t ^ 2 ≤ 2 * (Real.pi ^ 2 * t ^ 2) := by linarith
        _ = (2 * Real.pi * t) ^ 2 / 2 := by ring
    have h1 : 2 * C * X ^ 2 < Real.exp (2 * Real.pi * t) := by nlinarith
    calc 2 * C * X ^ 2 * Real.exp (-2 * Real.pi * t)
        < Real.exp (2 * Real.pi * t) * Real.exp (-2 * Real.pi * t) := mul_lt_mul_of_pos_right h1 hep
      _ = 1 := hE

theorem complex_deriv_lem_18 {n : ℕ} (P : aux_sym_1422.AuxStruct203 n) (i k : Fin n) :
    DifferentiableOn ℂ (aux_sym_4076 P i k) (ball 0 1) :=
  (P.diff k).sub ((differentiableOn_const _).mul (P.diff i))

theorem norm_le_of_complex_dist_lem_8 {n : ℕ} (P : aux_sym_1422.AuxStruct203 n) (i k : Fin n) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    ‖aux_sym_4076 P i k q‖ ≤ |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := by
  have hr0 : (0 : ℝ) ≤ (P.e k : ℝ) / (P.e i : ℝ) := by positivity
  have h1 := (P.bound k q hq).trans (le_abs_self P.B)
  have h2 := (P.bound i q hq).trans (le_abs_self P.B)
  unfold aux_sym_4076
  calc ‖P.φ k q - (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q‖
      ≤ ‖P.φ k q‖ + ‖(((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q‖ := norm_sub_le _ _
    _ = ‖P.φ k q‖ + (P.e k : ℝ) / (P.e i : ℝ) * ‖P.φ i q‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    _ ≤ |P.B| + (P.e k : ℝ) / (P.e i : ℝ) * |P.B| := by
        apply add_le_add h1
        exact mul_le_mul_of_nonneg_left h2 hr0
    _ = |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := by ring

theorem norm_le_of_complex_dist_lem_4 {n : ℕ} (P : aux_sym_1422.AuxStruct203 n) (i k : Fin n) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    ‖aux_sym_4076 P i k q - aux_sym_4076 P i k 0‖ ≤ 2 * (|P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ))) * ‖q‖ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hmaps : Set.MapsTo (aux_sym_4076 P i k) (ball 0 1)
      (closedBall (aux_sym_4076 P i k 0) (2 * (|P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ))))) := by
    intro z hz
    rw [mem_closedBall]
    calc dist (aux_sym_4076 P i k z) (aux_sym_4076 P i k 0) ≤ ‖aux_sym_4076 P i k z‖ + ‖aux_sym_4076 P i k 0‖ := dist_le_norm_add_norm _ _
      _ ≤ _ := by linarith [norm_le_of_complex_dist_lem_8 P i k z hz, norm_le_of_complex_dist_lem_8 P i k 0 h0]
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (complex_deriv_lem_18 P i k) hmaps hq
  rw [dist_eq_norm, dist_zero_right, div_one] at this
  exact this

theorem complex_dist_ne_of_finset_lem {n : ℕ} (P : aux_sym_1422.AuxStruct203 n) (S₀ : Finset (Fin n)) (i k : Fin n)
    (hind : aux_sym_1422.Indep P S₀) (hi : i ∈ S₀) (hk : k ∈ S₀) (hik : i ≠ k) (aux_sym_5070 : 0 < P.e i)
    (v0 : ℂ) : ∃ q ∈ ball (0 : ℂ) 1, aux_sym_4076 P i k q ≠ v0 := by
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  let r : ℂ := (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ)
  let Q : MvPolynomial S₀ ℂ := MvPolynomial.X ⟨k, hk⟩ - MvPolynomial.C r * MvPolynomial.X ⟨i, hi⟩ -
    MvPolynomial.C v0
  have h_step_32486 : (P.e i : ℂ) ≠ 0 := by exact_mod_cast aux_sym_5070.ne'
  have hr : r * (P.e i : ℂ) = (P.e k : ℂ) := by
    simp only [r]; push_cast; field_simp
  have hQ : Q = 0 := by
    apply hind
    intro u hu
    have hq := hcon (aux_sym_1422.aux_sym_2758 u) (complex_dist_mem_lem_9 hu)
    simp only [Q, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, aux_sym_1422.AuxStruct203.β]
    unfold aux_sym_4076 at hq
    linear_combination hq - u * hr
  have aux_sym_398 := congrArg (MvPolynomial.eval (fun s : S₀ => if (s : Fin n) = k then v0 + 1 else 0)) hQ
  simp [Q, hik] at aux_sym_398

end


open aux_sym_1422.A in
theorem le_of_finset_lem_26 {n : ℕ} (P : aux_sym_1422.AuxStruct203 n) (S₀ : Finset (Fin n)) (i k : Fin n)
    (hind : aux_sym_1422.Indep P S₀) (hi : i ∈ S₀ ∨ P.e i = 0) (hk : k ∈ S₀ ∨ P.e k = 0)
    (hpos : 0 < P.e i ∨ 0 < P.e k) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → (matrixDetComplexDef_39 P i k C X).Finite ∧ ((matrixDetComplexDef_39 P i k C X).ncard : ℝ) ≤ C := by
  have hy0 := P.fld_2935
  have hB0 := abs_nonneg P.B
  have h_step_14855 : 0 < 1 / P.aux_sym_3129 := one_div_pos.2 hy0
  by_cases h_step_7688 : 0 < P.e i ∧ 0 < P.e k ∧ i ≠ k
  swap
  · refine ⟨1 / P.aux_sym_3129 + 2 * |P.B|, fun X hX => ?_⟩
    have aux_sym_9197 : 1 ≤ P.aux_sym_3129 * (1 / P.aux_sym_3129 + 2 * |P.B|) := by
      rw [mul_add, mul_one_div_cancel hy0.ne']
      have := mul_nonneg hy0.le (by positivity : (0 : ℝ) ≤ 2 * |P.B|)
      linarith
    have hempty : matrixDetComplexDef_39 P i k (1 / P.aux_sym_3129 + 2 * |P.B|) X = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro u ⟨hu, hIm, g, hrel, aux_sym_6395, hns⟩
      obtain ⟨h1, h2, h3, -⟩ :=
        complex_ne_zero_of_matrix_det_lem_2 P i k u g X _ aux_sym_9197 (by linarith) hX hu hIm hrel aux_sym_6395 hpos hns
      exact h_step_7688 ⟨h1, h2, h3⟩
    rw [hempty, Set.ncard_empty]
    refine ⟨Set.finite_empty, ?_⟩
    push_cast
    positivity
  obtain ⟨aux_sym_5070, h_step_44514, hik⟩ := h_step_7688
  have hiS : i ∈ S₀ := hi.resolve_right aux_sym_5070.ne'
  have h_step_16911 : k ∈ S₀ := hk.resolve_right h_step_44514.ne'
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := ⟨_, rfl⟩
  have aux_sym_7333 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨μ, κ, hA⟩ := aux_lem_22564 2 ![fun _ => (1 : ℂ), aux_sym_4076 P i k] (ball 0 1) {0} (1 / 4)
    isOpen_ball ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩)
    (by
      intro j
      fin_cases j
      · exact differentiableOn_const _
      · exact complex_deriv_lem_18 P i k)
    isCompact_singleton (by norm_num) (by norm_num)
    (by
      intro ζ hζ
      rw [Set.mem_singleton_iff.1 hζ]
      exact ball_subset_ball (by norm_num))
  have hsum : ∀ v0 q : ℂ,
      ∑ j, (![-v0, 1] : Fin 2 → ℂ) j * (![fun _ => (1 : ℂ), aux_sym_4076 P i k] : Fin 2 → ℂ → ℂ) j q =
        aux_sym_4076 P i k q - v0 := by
    intro v0 q
    simp [Fin.sum_univ_two]
    ring
  have aux_sym_812 : ∀ v0 : ℂ, aux_sym_2685 μ κ (1 / 4)
      (fun q => ∑ j, (![-v0, 1] : Fin 2 → ℂ) j *
        (![fun _ => (1 : ℂ), aux_sym_4076 P i k] : Fin 2 → ℂ → ℂ) j q) 0 := by
    intro v0
    obtain ⟨q, hq, aux_sym_8036⟩ := complex_dist_ne_of_finset_lem P S₀ i k hind hiS h_step_16911 hik aux_sym_5070 v0
    exact hA _ ⟨q, hq, by rw [hsum]; exact sub_ne_zero.2 aux_sym_8036⟩ 0 (Set.mem_singleton 0)
  have hκ : 1 ≤ κ := (aux_sym_812 0).1
  have hθ : 0 < aux_sym_153 μ κ := by
    unfold aux_sym_153
    have : 0 < κ := by linarith
    positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = 1 / P.aux_sym_3129 + 2 * |P.B| + (2 * M + 1) + 4 / aux_sym_153 μ κ + 2 * (μ : ℝ) := ⟨_, rfl⟩
  have h_step_26838 : 0 < 4 / aux_sym_153 μ κ := by positivity
  have hμ0 : (0 : ℝ) ≤ 2 * (μ : ℝ) := by positivity
  have h_step_16677 : 1 ≤ C := by rw [hC]; linarith
  have aux_sym_9197 : 1 ≤ P.aux_sym_3129 * C := by
    have : P.aux_sym_3129 * C = 1 + P.aux_sym_3129 * (2 * |P.B| + (2 * M + 1) + 4 / aux_sym_153 μ κ + 2 * (μ : ℝ)) := by
      rw [hC]; field_simp; ring
    rw [this]
    have := mul_nonneg hy0.le (by positivity : (0 : ℝ) ≤ 2 * |P.B| + (2 * M + 1) +
      4 / aux_sym_153 μ κ + 2 * (μ : ℝ))
    linarith
  have aux_sym_2752 : 2 * |P.B| ≤ C := by rw [hC]; linarith
  have aux_sym_2909 : 2 * M ≤ C := by rw [hC]; linarith
  have aux_sym_8179 : 4 / aux_sym_153 μ κ ≤ C := by rw [hC]; linarith
  have aux_sym_6041 : 2 * (μ : ℝ) ≤ C := by rw [hC]; linarith
  refine ⟨C, fun X hX => ?_⟩
  have h_step_54353 : 0 < X := by linarith
  have aux_sym_2202 : ∀ u ∈ matrixDetComplexDef_39 P i k C X, ∃ b d : ℤ, d ≠ 0 ∧ |(d : ℝ)| ≤ X ∧
      aux_sym_4076 P i k (aux_sym_1422.aux_sym_2758 u) = (((b : ℝ) / (d : ℝ) : ℝ) : ℂ) ∧
        ‖aux_sym_1422.aux_sym_2758 u‖ < aux_sym_153 μ κ * (1 / 4) ∧
          ‖aux_sym_4076 P i k (aux_sym_1422.aux_sym_2758 u) - aux_sym_4076 P i k 0‖ < 1 / (2 * X ^ 2) := by
    rintro u ⟨hu, hIm, g, hrel, aux_sym_6395, hns⟩
    obtain ⟨-, -, -, aux_sym_6653, h_step_17414, hχ⟩ := complex_ne_zero_of_matrix_det_lem_2 P i k u g X C aux_sym_9197 aux_sym_2752 hX hu hIm hrel aux_sym_6395 hpos hns
    obtain ⟨he1, aux_sym_5187⟩ := exp_lem_42 C X u.im h_step_16677 hX hIm
    have hnorm : ‖aux_sym_1422.aux_sym_2758 u‖ = Real.exp (-2 * Real.pi * u.im) := aux_sym_1422.norm_eq_lem_101 u
    refine ⟨g 0 1, g 1 1, aux_sym_6653, h_step_17414, hχ, ?_, ?_⟩
    · rw [hnorm]
      have h5 : 1 / C ≤ aux_sym_153 μ κ * (1 / 4) := by
        rw [one_div_le (by linarith) (by positivity)]
        calc 1 / (aux_sym_153 μ κ * (1 / 4)) = 4 / aux_sym_153 μ κ := by field_simp
          _ ≤ C := aux_sym_8179
      linarith
    · have aux_sym_446 := norm_le_of_complex_dist_lem_4 P i k (aux_sym_1422.aux_sym_2758 u) (complex_dist_mem_lem_9 (by linarith [hu.2.2]))
      rw [← hM, hnorm] at aux_sym_446
      have hep := Real.exp_pos (-2 * Real.pi * u.im)
      have aux_sym_10106 : 2 * M * Real.exp (-2 * Real.pi * u.im) * (2 * X ^ 2) < 1 := by
        have : 2 * M * Real.exp (-2 * Real.pi * u.im) * (2 * X ^ 2) ≤
            2 * C * X ^ 2 * Real.exp (-2 * Real.pi * u.im) := by
          have h7 : 0 ≤ Real.exp (-2 * Real.pi * u.im) * (X ^ 2) := by positivity
          nlinarith
        linarith
      have h_step_21241 : 2 * M * Real.exp (-2 * Real.pi * u.im) < 1 / (2 * X ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]; exact aux_sym_10106
      linarith
  by_cases aux_sym_8036 : (matrixDetComplexDef_39 P i k C X).Nonempty
  · obtain ⟨u0, hu0⟩ := aux_sym_8036
    obtain ⟨aux_sym_3389, d0, h_step_4899, h_step_10147, h_step_30991, -, h_step_21166⟩ := aux_sym_2202 u0 hu0
    have aux_sym_5944 := aux_lem_3222 μ κ (1 / 4) _ 0 (by norm_num) (aux_sym_812 (aux_sym_4076 P i k (aux_sym_1422.aux_sym_2758 u0)))
    have hsub : matrixDetComplexDef_39 P i k C X ⊆ aux_sym_1422.R ∩ aux_sym_1422.aux_sym_2758 ⁻¹'
        {z | z ∈ ball (0 : ℂ) (aux_sym_153 μ κ * (1 / 4)) ∧
          (fun q => ∑ j, (![-(aux_sym_4076 P i k (aux_sym_1422.aux_sym_2758 u0)), 1] : Fin 2 → ℂ) j *
            (![fun _ => (1 : ℂ), aux_sym_4076 P i k] : Fin 2 → ℂ → ℂ) j q) z = 0} := by
      intro u hu
      obtain ⟨b, d, aux_sym_6653, h_step_17414, hχ, h_step_41736, aux_sym_446⟩ := aux_sym_2202 u hu
      refine ⟨hu.1, mem_ball_zero_iff.2 h_step_41736, ?_⟩
      show ∑ j, _ = 0
      rw [hsum, sub_eq_zero]
      have h_step_18966 : |(b : ℝ) / d - aux_sym_3389 / d0| < 1 / X ^ 2 := by
        have h_step_256 : ((((b : ℝ) / d - aux_sym_3389 / d0 : ℝ)) : ℂ) =
            aux_sym_4076 P i k (aux_sym_1422.aux_sym_2758 u) - aux_sym_4076 P i k (aux_sym_1422.aux_sym_2758 u0) := by
          rw [hχ, h_step_30991]; push_cast; ring
        have h_step_42554 : ‖aux_sym_4076 P i k (aux_sym_1422.aux_sym_2758 u) - aux_sym_4076 P i k (aux_sym_1422.aux_sym_2758 u0)‖ ≤
            ‖aux_sym_4076 P i k (aux_sym_1422.aux_sym_2758 u) - aux_sym_4076 P i k 0‖ + ‖aux_sym_4076 P i k (aux_sym_1422.aux_sym_2758 u0) - aux_sym_4076 P i k 0‖ := by
          have := norm_sub_le (aux_sym_4076 P i k (aux_sym_1422.aux_sym_2758 u) - aux_sym_4076 P i k 0)
            (aux_sym_4076 P i k (aux_sym_1422.aux_sym_2758 u0) - aux_sym_4076 P i k 0)
          rwa [sub_sub_sub_cancel_right] at this
        have h_step_11541 : 1 / (2 * X ^ 2) + 1 / (2 * X ^ 2) = 1 / X ^ 2 := by
          field_simp; ring
        rw [← Real.norm_eq_abs, ← Complex.norm_real, h_step_256]
        linarith
      have h_step_38824 := aux_eq_lem_8349 b d aux_sym_3389 d0 aux_sym_6653 h_step_4899 X h_step_17414 h_step_10147 h_step_18966
      rw [hχ, h_step_30991, h_step_38824]
    have h_step_14687 : (matrixDetComplexDef_39 P i k C X).encard ≤ ((2 * μ : ℕ) : ℕ∞) := by
      refine (Set.encard_le_encard hsub).trans ((le_of_complex_lem_79 _).trans ?_)
      push_cast
      gcongr
    refine ⟨Set.finite_of_encard_le_coe h_step_14687, ?_⟩
    have hnc : (matrixDetComplexDef_39 P i k C X).ncard ≤ 2 * μ := by
      rw [Set.ncard_def]
      exact ENat.toNat_le_of_le_natCast h_step_14687
    have : ((matrixDetComplexDef_39 P i k C X).ncard : ℝ) ≤ 2 * (μ : ℝ) := by exact_mod_cast hnc
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.1 aux_sym_8036, Set.ncard_empty]
    refine ⟨Set.finite_empty, ?_⟩
    push_cast
    linarith

end aux_sym_1422.H.AuxNs1175

namespace aux_sym_1422.H

theorem aux_lem_16029 : matrixDetFinsetDef_4 := by
  intro n P S₀ i k hind hi hk hpos
  exact aux_sym_1422.H.AuxNs1175.le_of_finset_lem_26 P S₀ i k hind hi hk hpos

end aux_sym_1422.H
