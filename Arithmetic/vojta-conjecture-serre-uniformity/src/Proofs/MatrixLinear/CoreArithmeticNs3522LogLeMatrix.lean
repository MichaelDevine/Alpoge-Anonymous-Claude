module
public import Proofs.MatrixLinear.CoreArithmeticNs3522MatrixLinearEq
public import Proofs.MatrixLinear.CoreArithmeticNs3522SumLeMatrix
public import Proofs.CoreArithmetic.CoreArithmeticNs3522CoreArithmeticLe
public import Proofs.CoreArithmetic.NatLogLe1378
public import Proofs.CoreArithmetic.CoreArithmeticNs3522LogLe1498

@[expose] public section

namespace CoreArithmeticNs3522

private theorem log_le_of_matrix_det_lem {p : ℕ} [hpf : Fact p.Prime]
    (G : Matrix (Fin 2) (Fin 2) (ZMod p)) (hG : G.det = 1) (hG₀ : G 1 0 ≠ 0) {T : ℕ}
    (hT : p ^ 12 ≤ T) (hT₀ : 2 ^ 800 ≤ T) :
    (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2) ≤ count_2 p G T := by
  classical
  have hp := hpf.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨h_le_hyp_7432, hpL⟩ := core_arithmetic_le_lem_5678 hp2 hT hT₀
  have h_ne_zero_hyp_832 : 2 * p * (T / (2 * p)) ≤ T := Nat.mul_div_le T (2 * p)
  have h_mem_hyp_3310 : T < 2 * p * (T / (2 * p) + 1) := by
    have h1 := Nat.div_add_mod T (2 * p)
    have h2 := Nat.mod_lt T (show 0 < 2 * p by omega)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  set L := T / (2 * p) with hL
  set P := (Finset.Ioc (L / 8) L).filter Nat.Prime with hP
  have h_step_hyp_8946 : ∀ l ∈ P, l.Prime ∧ 2 * p < l ∧ L + 1 ≤ 8 * l ∧ l ≤ L := by
    intro l hl
    simp only [hP, Finset.mem_filter, Finset.mem_Ioc] at hl
    exact ⟨hl.2, by omega, by omega, hl.1.2⟩
  have h_mem_hyp_628 : ∀ l ∈ P, (l : ZMod p) ≠ 0 := by
    intro l hl
    obtain ⟨combinatorics_graph_ne_zero_lem_98, matrix_linear_eq_lem_8968, -, -⟩ := h_step_hyp_8946 l hl
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := (Nat.prime_dvd_prime_iff_eq hp combinatorics_graph_ne_zero_lem_98).1 hdvd
    omega
  have h_prime_spectrum_val_lt_hyp : ∀ l ∈ P, mvpolyPolyMvpolyDef_354 p (G 1 0) l * l ≤ T := by
    intro l hl
    obtain ⟨-, -, -, h_step_hyp_45838⟩ := h_step_hyp_8946 l hl
    have h1 : mvpolyPolyMvpolyDef_354 p (G 1 0) l * l ≤ 2 * p * l :=
      Nat.mul_le_mul_right _ (core_arithmetic_lt_of_zmod_lem (G 1 0) l).le
    have h2 : 2 * p * l ≤ 2 * p * L := Nat.mul_le_mul_left _ h_step_hyp_45838
    omega
  have h_mem_hyp_1354 : ∀ l ∈ P, T ≤ 17 * p * l := by
    intro l hl
    obtain ⟨-, -, h_dvd_hyp_98, -⟩ := h_step_hyp_8946 l hl
    have h1 : 2 * p * (L + 1) ≤ 2 * p * (8 * l) := Nat.mul_le_mul_left _ h_dvd_hyp_98
    have h2 : 2 * p * (8 * l) ≤ 17 * p * l := by
      have e1 : 2 * p * (8 * l) = 16 * (p * l) := by ring
      have e2 : 17 * p * l = 17 * (p * l) := by ring
      omega
    omega
  have hs : ∀ c ∈ P.image (fun l => mvpolyPolyMvpolyDef_354 p (G 1 0) l * l),
      2 ≤ c ∧ c ≤ T ∧ (c : ZMod p) = G 1 0 := by
    intro c hc
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨combinatorics_graph_ne_zero_lem_98, -, -, -⟩ := h_step_hyp_8946 l hl
    refine ⟨?_, h_prime_spectrum_val_lt_hyp l hl, zmod_eq_of_prime_lem_68 _ (h_mem_hyp_628 l hl)⟩
    have h1 := zmod_le_lem_48 p (G 1 0) l
    have h2 := combinatorics_graph_ne_zero_lem_98.two_le
    calc 2 ≤ 1 * 2 := by norm_num
      _ ≤ mvpolyPolyMvpolyDef_354 p (G 1  0) l * l := Nat.mul_le_mul (by omega) h2
  have h_card_hyp_132 := sum_le_of_matrix_det_lem_4 G hG (isUnit_iff_ne_zero.2 hG₀) _ hs
  rw [Finset.sum_image fun l hl l' hl' h => prime_abs_le_of_zmod_lem (G 1 0)
    ⟨(h_step_hyp_8946 l hl).1, (h_step_hyp_8946 l hl).2.1.le⟩ ⟨(h_step_hyp_8946 l' hl').1, (h_step_hyp_8946 l' hl').2.1.le⟩ h] at h_card_hyp_132
  have hper : ∀ l ∈ P, (l : ℝ) / (3 * p * (Nat.log 2 p + 2)) ≤
      cardZmodZmodDef p (mvpolyPolyMvpolyDef_354 p (G 1 0) l * l) (G 0 0) (G 1 1) := by
    intro l hl
    obtain ⟨combinatorics_graph_ne_zero_lem_98, matrix_linear_eq_lem_8968, -, -⟩ := h_step_hyp_8946 l hl
    exact core_arithmetic_le_of_log_prime_lem hp combinatorics_graph_ne_zero_lem_98 matrix_linear_eq_lem_8968 hG₀ (h_prime_spectrum_val_lt_hyp l hl)
      (log_le_lem_610 hp2 hT hT₀ (h_mem_hyp_1354 l hl)) _ _
  have hk : (0 : ℝ) < 3 * p * (Nat.log 2 p + 2) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  calc (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2)
      ≤ (L : ℝ) ^ 2 / (64 * Real.log L) / (3 * p * (Nat.log 2 p + 2)) :=
        log_le_lem_666 hp2 hT hT₀
    _ ≤ (∑ l ∈ P, (l : ℝ)) / (3 * p * (Nat.log 2 p + 2)) := by
        gcongr
        exact Nat.log_prime_sum_le_lem_18 h_le_hyp_7432
    _ = ∑ l ∈ P, (l : ℝ) / (3 * p * (Nat.log 2 p + 2)) := Finset.sum_div _ _ _
    _ ≤ ∑ l ∈ P, (cardZmodZmodDef p (mvpolyPolyMvpolyDef_354 p (G 1 0) l * l) (G 0 0) (G 1 1) : ℝ) :=
        Finset.sum_le_sum hper
    _ ≤ count_2 p G T := by exact_mod_cast h_card_hyp_132

theorem card_ncard_abs_le_lem_8 {p : ℕ} [Fact p.Prime] (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) {T : ℕ}
    (hT : p ^ 12 ≤ T) (hT₀ : 2 ^ 800 ≤ T) :
    (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2) ≤
      count_2 p (g : Matrix (Fin 2) (Fin 2) (ZMod p)) T := by
  have diff_det_eq_of_matrix_lem_6 : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := g.det_coe
  by_cases h : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0
  · rw [← matrix_linear_eq_of_matrix_zmod_lem_14]
    refine log_le_of_matrix_det_lem _ ?_ ?_ hT hT₀
    · rw [Matrix.det_mul, diff_det_eq_of_matrix_lem_6, Matrix.det_fin_two_of]
      ring
    · have h2 := diff_det_eq_of_matrix_lem_6
      rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at h2
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, h,
        zero_mul, mul_one, zero_add]
      exact right_ne_zero_of_mul (h2 ▸ one_ne_zero)
  · exact log_le_of_matrix_det_lem _ diff_det_eq_of_matrix_lem_6 h hT hT₀

end CoreArithmeticNs3522
