import Proofs.Topology.ZmodFilterDist

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268 aux_sym_36 aux_sym_5656)

private theorem aux_le_lem_5139 {η η' : ℝ} (h0 : 0 ≤ η) (hle : η ≤ η') (h1 : η' ≤ 1) :
    aux_sym_197 η' - aux_sym_197 η ≤ η' - η := by
  have hA : 0 < 1 + η / 2 := by linarith
  have hB : 0 < 1 - η / 4 := by linarith
  have hA' : 0 < 1 + η' / 2 := by linarith
  have hB' : 0 < 1 - η' / 4 := by linarith
  unfold aux_sym_197
  rw [← Real.log_div (div_pos hA' hB').ne' (div_pos hA hB).ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (div_pos hA' hB') (div_pos hA hB))).trans ?_
  rw [div_div_div_eq, sub_le_iff_le_add, div_le_iff₀ (mul_pos hB' hA)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hle) h0) (by linarith : (0 : ℝ) ≤ 4 - η'),
    mul_nonneg (sub_nonneg.2 hle) (sub_nonneg.2 h1)]

private theorem aux_sym_5122 {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : aux_sym_197 η ≤ η := by
  have h := aux_le_lem_5139 le_rfl h0 h1
  simpa [aux_sym_197] using h

section Bounds
variable [K : AuxNs34] {n a : ℕ} {s : Sc}

private theorem aux_le_lem_8603 [hn : aux_sym_2357.aux_sym_5701 (n : ℝ)] (h : AuxNs331 n a s) : 10 ^ 6 * ((n : ℝ) + 1) ^ 3 ≤ aux_decl_268 s := by
  refine le_trans ?_ h.ok.1
  have := hn.le
  unfold AuxNs34.T
  gcongr

private theorem aux_le_lem_9014 [aux_sym_2357.aux_sym_5701 (n : ℝ)] (h : AuxNs331 n a s) : 10 ^ 6 * ((n : ℝ) + 1) ≤ aux_decl_268 s := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := le_self_pow₀ h1 (by norm_num)
  linarith [aux_le_lem_8603 h]

private theorem aux_le_lem_7985 [aux_sym_2357.aux_sym_5701 (n : ℝ)] (h : AuxNs331 n a s) : aux_decl_268 s ≤ s.J := by
  have ht : 1 ≤ aux_decl_268 s := by linarith [aux_le_lem_9014 h, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have aux_sym_8854 : K.al ≠ 0 := by have := h.exponent; omega
  have hl : aux_decl_268 s ≤ s.lam := (le_self_pow₀ ht aux_sym_8854).trans h.ok.2.1
  have hbe : K.be ≠ 0 := by have := K.fld_299; omega
  exact hl.trans ((le_self_pow₀ (ht.trans hl) hbe).trans h.ok.2.2.1)

private theorem aux_eq_lem_4745 (h : 0 ≤ aux_decl_268 s) : (aux_sym_2818 n a s : ℝ) = 8 * n * aux_decl_268 s ^ (2 * a) :=
  Real.coe_toNNReal _ (by positivity)

omit K in
private theorem aux_le_lem_138 (aux_sym_5952 : 6 ≤ s.J) (k : ℕ) : 2 * (s.aux_decl_53 n 10 k : ℝ) * s.J ^ 45 ≤ s.aux_decl_53 n 10 (k + 1) := by
  simp only [Sc.aux_decl_53]
  push_cast
  have hJ1 : 1 ≤ s.J := by linarith
  have hB : s.J ^ 60 ≤ (s.aux_sym_363 n 10 : ℝ) := by
    refine (pow_le_pow_right₀ hJ1 (show 60 ≤ (n + 4) * 10 + 20 by omega)).trans ?_
    simp only [Sc.aux_sym_363]
    exact Nat.le_ceil _
  have hX : 1 ≤ (s.aux_sym_363 n 10 : ℝ) ^ k := one_le_pow₀ ((one_le_pow₀ hJ1).trans hB)
  have hY : 0 ≤ s.J ^ 45 := by positivity
  have h_step_24191 : 6 ≤ s.J ^ 15 := aux_sym_5952.trans (le_self_pow₀ hJ1 (by norm_num))
  have h1 : 6 * ((s.aux_sym_363 n 10 : ℝ) ^ k * s.J ^ 45) ≤ (s.aux_sym_363 n 10 : ℝ) ^ k * s.aux_sym_363 n 10 := by
    have : s.J ^ 60 = s.J ^ 45 * s.J ^ 15 := by rw [← pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ (s.aux_sym_363 n 10 : ℝ) ^ k),
      mul_le_mul_of_nonneg_left h_step_24191 (mul_nonneg (by linarith : (0 : ℝ) ≤ (s.aux_sym_363 n 10 : ℝ) ^ k) hY)]
  have h2 : s.J ^ 45 ≤ (s.aux_sym_363 n 10 : ℝ) ^ k * s.J ^ 45 := by nlinarith
  calc 2 * ((s.aux_sym_363 n 10 : ℝ) ^ k + 2) * s.J ^ 45 = 2 * ((s.aux_sym_363 n 10 : ℝ) ^ k * s.J ^ 45) + 4 * s.J ^ 45 := by ring
    _ ≤ (s.aux_sym_363 n 10 : ℝ) ^ k * s.aux_sym_363 n 10 := by linarith
    _ ≤ (s.aux_sym_363 n 10 : ℝ) ^ (k + 1) + 2 := by rw [pow_succ]; linarith

omit K in
private theorem aux_lem_23 (aux_sym_5952 : 3 ≤ s.J) :
    (size n s 0 : ℝ) ≤ s.J ^ ((10 * n + 61) * (3 * n + 51) + 1) := by
  have hJ1 : 1 ≤ s.J := by linarith
  simp only [size, Sc.aux_decl_53, Nat.sub_zero]
  push_cast
  have hb : (s.aux_sym_363 n 10 : ℝ) ≤ s.J ^ (10 * n + 61) := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20))
    have h2 : (1 : ℝ) ≤ s.J ^ ((n + 4) * 10 + 20) := one_le_pow₀ hJ1
    have h3 : s.J ^ (10 * n + 61) = s.J ^ ((n + 4) * 10 + 20) * s.J := by
      rw [← pow_succ]; ring_nf
    simp only [Sc.aux_sym_363] at *
    nlinarith
  have aux_sym_989 : (0 : ℝ) ≤ s.aux_sym_363 n 10 := Nat.cast_nonneg _
  have hp : (s.aux_sym_363 n 10 : ℝ) ^ (3 * n + 51) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := pow_le_pow_left₀ aux_sym_989 hb _
  have hq : (1 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := one_le_pow₀ (one_le_pow₀ hJ1)
  rw [pow_succ s.J, pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_5952 (by linarith : (0 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51))]

end Bounds

theorem aux_lem_10641 : logDef_124 := by
  intro K n a s hn _ h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have aux_sym_3877 := aux_le_lem_9014 h
  have aux_sym_799 : 1 ≤ aux_decl_268 s := by linarith
  have aux_sym_9449 : 0 < aux_decl_268 s := by linarith
  have aux_sym_5952 := aux_le_lem_7985 h
  have h_step_27993 := aux_eq_lem_4745 (n := n) (a := a) (s := s) aux_sym_9449.le
  have hpa : 1 ≤ aux_decl_268 s ^ (2 * a) := one_le_pow₀ aux_sym_799
  have aux_sym_4050 : aux_decl_268 s ≤ aux_decl_268 s ^ 2 := le_self_pow₀ aux_sym_799 (by norm_num)
  have h_step_39883 : 0 ≤ aux_sym_36 s := by unfold aux_sym_5167.aux_sym_2357.aux_sym_36; positivity
  have hinv : (aux_decl_268 s)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ aux_sym_9449 (by norm_num)]; linarith
  have h_step_55422 : aux_sym_36 s ≤ 1 / 4 := by
    unfold aux_sym_5167.aux_sym_2357.aux_sym_36
    calc (aux_decl_268 s)⁻¹ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 aux_sym_9449.le) hinv 2
      _ = 1 / 4 := by norm_num
  have aux_sym_10764 : n * (aux_sym_3741 n a s - aux_sym_36 s) = aux_sym_5656 s a ^ 2 / 4 := by
    rw [aux_sym_3741, h_step_27993]; unfold aux_sym_5167.aux_sym_2357.aux_sym_5656; simp only [inv_pow]; field_simp; ring
  have hga : 0 ≤ aux_sym_3741 n a s - aux_sym_36 s := by
    rw [aux_sym_3741, h_step_27993]; simp only [add_sub_cancel_left]; positivity
  have aux_sym_3326 : aux_sym_5656 s a ^ 2 ≤ 1 := by
    unfold aux_sym_5167.aux_sym_2357.aux_sym_5656
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  have h_step_28212 : aux_sym_3741 n a s - aux_sym_36 s ≤ 1 / 4 := by
    have : n * (aux_sym_3741 n a s - aux_sym_36 s) ≤ 1 / 4 := by rw [aux_sym_10764]; linarith
    nlinarith
  have aux_sym_1930 : (n : ℝ) * aux_sym_36 s ≤ 1 / 2 := by
    unfold aux_sym_5167.aux_sym_2357.aux_sym_36
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hP : (4 * a + 4) * (n + 1) + 1 = 2 * ((2 * a + 2) * (n + 1)) + 1 := by ring
  have h_step_38735 : aux_decl_268 s * aux_decl_401 n a s = ((aux_decl_268 s)⁻¹ ^ ((2 * a + 2) * (n + 1))) ^ 2 := by
    rw [aux_decl_401]; unfold aux_sym_5167.aux_sym_2357.aux_sym_5656; rw [hP]; simp only [inv_pow]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k => aux_le_lem_138 (by linarith) k, ?_⟩
  · rw [← NNReal.coe_le_coe, NNReal.coe_one, h_step_27993]; nlinarith
  · rw [h_step_27993, aux_sym_5421, pow_add]
    nlinarith [mul_le_mul_of_nonneg_right (show 1616 * (n : ℝ) ≤ aux_decl_268 s ^ 2 by linarith)
      (show (0 : ℝ) ≤ aux_decl_268 s ^ (2 * a) by positivity)]
  · have hl : aux_decl_268 s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
      (pow_le_pow_right₀ aux_sym_799 h.exponent).trans h.ok.2.1
    have he : aux_decl_268 s ^ 6 = aux_decl_401 n a s ^ 3 * aux_decl_268 s ^ ((12 * a + 12) * (n + 1) + 9) := by
      rw [aux_decl_401]; unfold aux_sym_5167.aux_sym_2357.aux_sym_5656; simp only [inv_pow]; field_simp; ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hl (by rw [aux_decl_401]; unfold aux_sym_5167.aux_sym_2357.aux_sym_5656; positivity)
  · rw [h_step_38735, Real.sqrt_sq (by positivity), aux_sym_5421, ← pow_mul, ← mul_pow, mul_inv_cancel₀ aux_sym_9449.ne', one_pow]
  · rw [← aux_sym_10764]
    exact mul_le_mul_of_nonneg_left (aux_le_lem_5139 h_step_39883 (by linarith) (by linarith)) (by linarith)
  · have h1 := aux_sym_5122 (η := aux_sym_3741 n a s) (by linarith) (by linarith)
    nlinarith
  · have hs := aux_lem_23 (n := n) (s := s) (by linarith)
    have hpos : (0 : ℝ) < size n s 0 := by
      have := Sc.aux_le_lem_3922 s n 10 (3 * n + 51 - 0); simp only [size]; positivity
    have aux_sym_5417 := (Real.log_le_log hpos hs).trans_eq (Real.log_pow _ _)
    have hM : (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * Real.log s.J ≤
        (((10 * n + 61) * (3 * n + 51) + 1 : ℕ) : ℝ) * aux_decl_268 s :=
      mul_le_mul_of_nonneg_left h.ok.2.2.2 (Nat.cast_nonneg _)
    push_cast at hM aux_sym_5417
    have aux_sym_8159 : 400 * (n : ℝ) * ((10 * n + 61) * (3 * n + 51) + 1) ≤ aux_decl_268 s := by
      have := aux_le_lem_8603 h
      nlinarith [mul_nonneg (mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg) n.cast_nonneg,
        mul_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n) n.cast_nonneg]
    calc 400 * (n : ℝ) * Real.log (size n s 0 : ℝ)
        ≤ 400 * n * (((10 * n + 61) * (3 * n + 51) + 1) * aux_decl_268 s) := by
          gcongr; linarith
      _ = 400 * n * ((10 * n + 61) * (3 * n + 51) + 1) * aux_decl_268 s := by ring
      _ ≤ aux_decl_268 s * aux_decl_268 s := by gcongr
      _ = aux_decl_268 s ^ 2 := by ring

end aux_sym_5167.E.AuxNs6906
