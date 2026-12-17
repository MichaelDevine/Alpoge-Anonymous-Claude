import Proofs.Topology.ZmodFilterDist3
import Proofs.Metric.ZmodPrimeDist21

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268 aux_sym_36)

private theorem aux_sym_4935 {s : Sc} {p : ℕ} {η : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 2 ≤ s.lam)
    (aux_sym_5952 : 768 * s.lam ^ 2 ≤ s.J) (hp : s.J ^ 10 ≤ p) : aux_sym_5591 p η s.lam := by
  have hJ1 : 1 ≤ s.J := by nlinarith
  have h_step_53116 : s.J ≤ p := (le_self_pow₀ hJ1 (by norm_num)).trans hp
  refine ⟨?_, h0, h4, hl, by nlinarith⟩
  exact_mod_cast (show (7 : ℝ) ≤ p by nlinarith)

private theorem aux_le_lem_6470 {s : Sc} (hl : 2 ≤ s.lam) (aux_sym_5952 : 768 * s.lam ^ 2 ≤ s.J) :
    16 * (s.aux_sym_9989 : ℝ) * √(Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J) ≤ 1 := by
  have h_step_35628 : 0 < s.J := by nlinarith
  have hx0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 h_step_35628.le
  have hx : 2 * s.J⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_step_35628]; nlinarith
  have hH := AuxNs325.aux_le_lem_9512 (q := 2 * s.J⁻¹ ^ 3) (by positivity)
      (by nlinarith [pow_two_nonneg s.J⁻¹])
  have hsq : √(2 * s.J⁻¹ ^ 3) ≤ s.J⁻¹ :=
      Real.sqrt_le_iff.2 ⟨hx0, by nlinarith [pow_two_nonneg s.J⁻¹]⟩
  have hxJ : s.J⁻¹ * s.J = 1 := inv_mul_cancel₀ h_step_35628.ne'
  have hy : Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J ≤ 3 * s.J⁻¹ := by
    have : 2 * s.J⁻¹ ^ 3 * s.J = 2 * s.J⁻¹ ^ 2 := by
      rw [pow_succ, mul_assoc, mul_assoc, hxJ, mul_one]
    nlinarith
  have hy0 : 0 ≤ Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J :=
    add_nonneg (Real.binEntropy_nonneg (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹]))
        (by positivity)
  have h_step_17263 : 768 * s.lam ^ 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h_step_35628]; exact aux_sym_5952
  rw [Sc.aux_sym_9989, Real.coe_toNNReal _ (by linarith)]
  refine (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hy0]
  nlinarith

section Bounds
variable [K : AuxNs34] {n a : ℕ} {s : Sc}

private theorem aux_le_lem_4103 [hn : aux_sym_2357.aux_sym_5701 (n : ℝ)] (h : AuxNs331 n a s) :
    11 * (n : ℝ) + 4 ≤ aux_decl_268 s ∧ aux_decl_268 s ^ 2 ≤ s.lam ∧ 768 * s.lam ^ 2 ≤ s.J ∧
      (2 * s.J ^ 10) ^ (n + 3) * s.J ^ 20 ≤ s.aux_sym_363 n 10 := by
  have ev {q : Sc → Prop} (hq : ∀ᶠ s' in aux_sym_2357.aux_decl_282, q s') : q s :=
      aux_sym_2357.eventually_iff_lem_15.1 hq s h.ok
  refine ⟨ev (aux_sym_2357.aux_lem_1510 _ (aux_sym_2357.aux_lem_22749 (by linarith [hn.le, K.m.cast_nonneg (α := ℝ)]))), ?_,
    ev (aux_sym_2357.eventually_le_lem_51 768 2 (aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_2357.aux_sym_326 (by intro _ _; omega))),
    (ev (aux_sym_2357.eventually_le_lem_39 n (C₀ := 10) (by norm_num))).2.2⟩
  simpa using ev (aux_sym_2357.aux_lem_28924 1 2 (aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_2357.aux_sym_326 (by intro _ _; omega)))

private theorem aux_lt_lem_784 (h : AuxNs331 n a s) (ht : 4 ≤ aux_decl_268 s) :
    0 < aux_sym_3741 n a s ∧ aux_sym_3741 n a s < 1 / 4 := by
  have aux_sym_799 : 1 ≤ aux_decl_268 s := by linarith
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have aux_sym_5406 : aux_decl_268 s ^ 2 ≤ aux_decl_268 s ^ (2 * a) := pow_le_pow_right₀ aux_sym_799 (by linarith [h.accuracy])
  have h_step_27993 : (aux_sym_2818 n a s : ℝ) = 8 * n * aux_decl_268 s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
  have aux_sym_4050 : 16 ≤ aux_decl_268 s ^ 2 := by nlinarith
  have hA : 8 * aux_decl_268 s ^ 2 ≤ (aux_sym_2818 n a s : ℝ) := by rw [h_step_27993]; nlinarith
  have hq : 2 / (aux_sym_2818 n a s : ℝ) ≤ 1 / 64 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have he : aux_sym_36 s = (aux_decl_268 s ^ 2)⁻¹ := by rw [aux_sym_2357.aux_sym_36, inv_pow]
  have aux_sym_7719 : aux_sym_36 s ≤ 1 / 16 := by rw [he]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  refine ⟨add_pos (by rw [he]; positivity) (div_pos two_pos (by linarith)), ?_⟩
  rw [aux_sym_3741]; linarith

end Bounds

theorem aux_lem_6371 : auxDef_11911 := by
  intro _ n a s _ _ h p
  obtain ⟨ht, aux_sym_3877, aux_sym_5952, hbase⟩ := aux_le_lem_4103 h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have aux_sym_4785 : 4 ≤ aux_decl_268 s := by linarith
  have hl : 2 ≤ s.lam := by nlinarith
  have hJ1 : 1 ≤ s.J := by nlinarith
  obtain ⟨hp1, hp2⟩ : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) ∧ ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2
  obtain ⟨hu0, h_step_14865⟩ := aux_lt_lem_784 h aux_sym_4785
  have he : aux_sym_36 s = (aux_decl_268 s ^ 2)⁻¹ := by rw [aux_sym_2357.aux_sym_36, inv_pow]
  have he0 : 0 < aux_sym_36 s := by rw [he]; positivity
  have h_step_51153 : aux_sym_36 s < 1 / 4 := by rw [he]; exact inv_lt_of_inv_lt₀ (by norm_num) (by nlinarith)
  have hP := aux_sym_4935 hu0 h_step_14865 hl aux_sym_5952 hp1
  have h_step_8977 : (s.aux_sym_9989 : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hθ : (nnrealDef_214 (aux_sym_3741 n a s) s.lam : ℝ) = s.lam * (2 - aux_sym_3741 n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  have hR : (aux_sym_11024 (aux_sym_3741 n a s) s.lam : ℝ) = s.lam * (1 + aux_sym_3741 n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  rw [h_step_8977]
  refine ⟨⟨hP.aux_sym_9678, ?_, ?_, ⟨?_, aux_sym_4785, ?_⟩, aux_le_lem_6470 hl aux_sym_5952⟩, aux_sym_4935 he0 h_step_51153 hl aux_sym_5952 hp1, hP, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, hθ, hR, h_step_8977]
    push_cast; ring
  · rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [hθ, hR, h_step_8977]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have hp0 : 0 < ((p.1 : ℕ) : ℝ) := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    have aux_sym_5417 : Real.log ((p.1 : ℕ) : ℝ) ≤ 1 + 10 * aux_decl_268 s :=
      calc Real.log ((p.1 : ℕ) : ℝ) ≤ Real.log (2 * s.J ^ 10) := Real.log_le_log hp0 hp2
        _ = Real.log 2 + 10 * Real.log s.J := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ 1 + 10 * aux_decl_268 s := by linarith [Real.log_two_lt_d9, h.ok.2.2.2]
    calc (n : ℝ) * Real.log ((p.1 : ℕ) : ℝ) ≤ n * (1 + 10 * aux_decl_268 s) := by gcongr
      _ ≤ aux_decl_268 s ^ 2 := by nlinarith
  · nlinarith
  · have h_step_36780 : 1 ≤ 2 * s.J ^ 10 := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    rw [Sc.aux_decl_53, pow_one]
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n ≤ (2 * s.J    ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp2 n
      _ ≤ (2 * s.J ^ 10) ^ (n + 3) * s.J   ^ 20 :=
        (pow_le_pow_right₀ h_step_36780 (by omega)).trans
            (le_mul_of_one_le_right (by    positivity) (one_le_pow₀ hJ1))
      _ ≤ s.aux_sym_363 n 10 := hbase
      _ ≤ (s.aux_sym_363 n 10 : ℝ) + 2 := by linarith

end aux_sym_5167.E.AuxNs6906

end

end

section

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

private theorem aux_le_lem_8603 [hn : aux_sym_2357.aux_sym_5701 (n : ℝ)] (h : AuxNs331 n a s) : 10 ^ 6 * ((n : ℝ) + 1) ^ 3 ≤
    aux_decl_268 s := by
  refine le_trans ?_ h.ok.1
  have := hn.le
  unfold AuxNs34.T
  gcongr

private theorem aux_le_lem_9014 [aux_sym_2357.aux_sym_5701 (n : ℝ)] (h : AuxNs331 n a s) : 10 ^ 6 * ((n : ℝ) + 1) ≤
    aux_decl_268 s := by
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
private theorem aux_le_lem_138 (aux_sym_5952 : 6 ≤ s.J) (k : ℕ) : 2 * (s.aux_decl_53 n 10 k : ℝ) * s.J ^ 45 ≤
    s.aux_decl_53 n 10 (k + 1) := by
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
  calc 2 * ((s.aux_sym_363 n 10 : ℝ) ^ k + 2) * s.J ^ 45 =
        2 * ((s.aux_sym_363 n 10 : ℝ) ^ k * s.J ^ 45) + 4 * s.J ^ 45 := by ring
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
  have hp : (s.aux_sym_363 n 10 : ℝ) ^ (3 * n + 51) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) :=
      pow_le_pow_left₀ aux_sym_989 hb _
  have hq : (1 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51) := one_le_pow₀ (one_le_pow₀ hJ1)
  rw [pow_succ s.J, pow_mul]
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_5952
      (by linarith : (0 : ℝ) ≤ (s.J ^ (10 * n + 61)) ^ (3 * n + 51))]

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
  · rw [h_step_38735, Real.sqrt_sq (by positivity), aux_sym_5421, ← pow_mul, ← mul_pow, mul_inv_cancel₀ aux_sym_9449.ne',
        one_pow]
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

end

end

noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem aux_lem_7147 : auxDef_7960 := by
  intro Γ Δ Θ T Z E h hE
  obtain ⟨I, hI⟩ := (h.1.aux_sym_352 h.2.1).aux_sym_352 hE
  have aux_sym_3391 : DependsOn T (I : Set aux_sym_247) := fun _ _ e => congrArg (fun x => x.1.1) (hI e)
  have aux_sym_5989 : DependsOn Z (I : Set aux_sym_247) := fun _ _ e => congrArg (fun x => x.1.2) (hI e)
  have h_step_4129 : DependsOn (aux_sym_352 E T) (I : Set aux_sym_247) := fun _ _ e =>
    Prod.ext (congrArg Prod.snd (hI e)) (congrArg (fun x => x.1.1) (hI e))
  obtain ⟨σ, I', aux_sym_2695, hσ⟩ := finset_exists_lem_3 I ∅
  have h_step_31400 : DependsOn (aux_decl_574 σ Z) (I' : Set aux_sym_247) := by
    simpa using hσ.finset_lem (Finset.disjoint_empty_left _) (Z := Z) (by simpa using aux_sym_5989)
  have aux_sym_9193 : Disjoint I I' := (aux_sym_2695.mono_right Finset.subset_union_left).symm
  have law : AuxNs2429 (aux_sym_352 T (aux_decl_574 σ Z)) (aux_sym_352 T Z) :=
    aux_sym_1069.aux_lem_3397 (of_finset_lem_76 aux_sym_3391 h_step_31400 aux_sym_9193) h (fun _ => rfl)
      (aux_sym_1069.aux_lem_28442 h.2.1 σ)
  obtain ⟨g, hg⟩ := conj' (h.1.aux_sym_352 (h.2.1.aux_decl_574 σ)) (h.1.aux_sym_352 h.2.1) law
  have hT : aux_decl_574 g T = T := congrArg (fun W ω => (W ω).1) hg
  have aux_sym_5944 : aux_decl_574 g (aux_decl_574 σ Z) = Z := congrArg (fun W ω => (W ω).2) hg
  refine ⟨g, hT, ?_⟩
  have key := (of_finset_lem_76 h_step_4129 h_step_31400 aux_sym_9193).aux_decl_574 g
  rwa [show aux_decl_574 g (aux_sym_352 E T) = aux_sym_352 (aux_decl_574 g E) (aux_decl_574 g T) from rfl, hT, aux_sym_5944] at key

end aux_sym_5167.E.AuxNs6906

end

section

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355

namespace AuxNs4889

variable {p : ℕ} [Fact p.Prime] [NeZero p] {aux_sym_1473 : zmodPrimeDef_17 p} {n : ℕ} {lam η : ℝ}

theorem dist_le_lem_104 (S : AuxNs2966 aux_sym_1473 n lam η) (r : aux_sym_1473.M.F) {e : ℝ} {y : S.W.M.F}
    (hy : dist r (S.aux_decl_62 y) ≤ e) : AuxNs2133 {v : S.W.M.F | dist r (S.aux_decl_62 v) ≤ e} := by
  have iso : Isometry S.aux_decl_62 := aux_sym_3844.aux_lem_16599 S.φ S.aux_sym_6360
  refine ⟨isClosed_le (continuous_const.dist iso.continuous) continuous_const, ?_, y, hy⟩
  intro a ha b hb t ht
  simp only [Set.mem_ofPred_eq] at ha hb ⊢
  rw [aux_eq_lem_5521 iso a b ht]
  have cn := dist_le_lem_306 (S.aux_decl_62 a) (S.aux_decl_62 b) r ht
  have e0 : 0 ≤ e := dist_nonneg.trans ha
  have sq : dist r (aux_sym_3431 (S.aux_decl_62 a) (S.aux_decl_62 b) t) ^ 2 ≤ e ^ 2 := by
    have aux_sym_6198 := pow_le_pow_left₀ dist_nonneg ha 2
    have aux_sym_6682 := pow_le_pow_left₀ dist_nonneg hb 2
    have cross : 0 ≤ t * (1 - t) * dist (S.aux_decl_62 a) (S.aux_decl_62 b) ^ 2 :=
      mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
    nlinarith [ht.1, ht.2]
  exact (pow_le_pow_iff_left₀ dist_nonneg e0 two_ne_zero).1 sq

end AuxNs4889

theorem aux_lem_12726 : AuxNs4889 := by
  intro p _ _ aux_sym_1473 n lam η e Γ Δ S Z T y r aux_sym_5944 hT hy h
  obtain ⟨I, hI⟩ := aux_sym_5944
  obtain ⟨J, aux_sym_5952⟩ := hT
  have one : dist r (S.aux_decl_62 y) ≤ e := by simpa using h 1 rfl
  exact AuxNs6234.mem_of_finset_lem_66 (I₀ := ∅) (Finset.disjoint_empty_right (I ∪ J))
    (hI.mono (by simp)) ((hy.aux_sym_7447 aux_sym_5952).mono Finset.subset_union_right)
    (AuxNs4889.dist_le_lem_104 S r one) fun g _ hg _ _ => h g hg

end aux_sym_5167.E.AuxNs6906

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_4249.aux_sym_1256.AuxNs6234 aux_sym_10020

private theorem aux_eq_lem_421 {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {Γ Δ : Type}
    [Fintype Γ]
    {x y : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) (hy : AuxStruct273 y) {A D : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ}
    {z : W.M.F} (hz : aux_sym_34 Z z) (t : aux_sym_311 A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.aux_sym_35 t.fld_1142).mono (aux_sym_10186 A Z)
  have aux_sym_403 := hz.mono (aux_sym_2975 A Z)
  have n := hy.aux_sym_3123 D t.fld_2846
  have aux_sym_10730 := hy.eqv.aux_sym_35 t.fld_2846
  exact ⟨by rw [(dist_eq_lem_62 t.aux_lem_21756 n aux_sym_10730 fx aux_sym_403).2, aux_sym_7494 (y D)],
    by rw [aux_sym_7494 (x A), (dist_eq_lem_62 t.aux_lem_21756 n aux_sym_10730 aux_sym_403 fx).2]⟩

private theorem dist_le_of_prime_lem_2 {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {Γ Δ : Type}
    [Fintype Γ]
    [AddCommGroup Γ] {x y : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) (hy : AuxStruct273 y) {A D : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ}
    {z : W.M.F} {a : ℝ} (hz : aux_sym_34 Z z) (h : distDef_23 a x y) (t : aux_sym_311 A D Z) :
    dist (y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ a := by
  rw [(aux_eq_lem_421 hx hy hz (t.left Prod.fst)).1, (aux_eq_lem_421 hx hy hz t).1]
  exact (dist_le_lem_191 _ _ _).trans (h _ _ t.aux_sym_4795)

private theorem dist_le_of_prime_lem {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense]
    {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (aux_sym_1797 → Γ) → W.M.F} (hx : Eqv x) (hy : AuxStruct273 y) {A D : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ}
    {f : Δ → Γ} {z : W.M.F} {b : ℝ} (hz : aux_sym_34 Z z) (h : AuxNs1023 b y Z f z) (t : aux_sym_311 A D Z) :
    dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ b := by
  rw [(aux_eq_lem_421 hx hy hz (t.right f)).2, (aux_eq_lem_421 hx hy hz t).2]
  exact (dist_le_lem_191 _ _ _).trans (h _ t.fld_2846 t.aux_sym_2109)

theorem aux_lem_22454 : primeDef_141 := by
  intro p _ _ W _ Γ Δ _ _ x y Z f z a b hx hy hz h h' E hE hi
  obtain ⟨D, t⟩ := aux_lem_15347 hE hi
  have aux_sym_2044 : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) :=
      funext fun _ => by abel
  have f₁ : aux_sym_34 (aux_sym_352 E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.aux_sym_35 (shift hE hi f).1).mono (aux_lem_24822 (fun q : Γ × Δ => q.1 + f q.2) (aux_sym_352 E Z))
  have aux_sym_403 := hz.mono (aux_sym_2975 E Z)
  rw [← (dist_eq_lem_62 t.aux_lem_21756 (hy.aux_sym_3123 D t.fld_2846) (hy.eqv.aux_sym_35 t.fld_2846) ((aux_lem_5172 _).1.box _ f₁ _ aux_sym_403)
    ((aux_lem_5172 _).1.box _ ((hx.aux_sym_35 hE).mono (aux_sym_10186 E Z)) _ aux_sym_403)).1]
  have s₁ : dist (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) ≤ a :=
    dist_le_of_prime_lem_2 hx hy hz h (t.left fun q => f q.2)
  have s₂ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) ≤ b :=
    dist_le_of_prime_lem hx hy hz h' ((t.left fun q => f q.2).left Prod.fst)
  have s₃ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
      (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)) ≤ a :=
    dist_le_of_prime_lem_2 hx hy hz h (t.right f)
  have s₄ := dist_le_of_prime_lem hx hy hz h' t (x := x) (A := E)
  rw [aux_sym_2044] at s₁ s₂
  rw [dist_comm] at s₁ s₂
  linarith [dist_triangle4 (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
    (y D ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)),
    dist_triangle (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
        (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z))
      (y D ⊞₂ (x E ⊞₂ z))]

end aux_sym_5167.E.AuxNs6906

end

end
