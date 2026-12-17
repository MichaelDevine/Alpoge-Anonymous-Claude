import Proofs.Topology.ZmodFilterDist
import Proofs.ZMod.ZmodLogFinsetLe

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
  have hH := AuxNs325.aux_le_lem_9512 (q := 2 * s.J⁻¹ ^ 3) (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])
  have hsq : √(2 * s.J⁻¹ ^ 3) ≤ s.J⁻¹ := Real.sqrt_le_iff.2 ⟨hx0, by nlinarith [pow_two_nonneg s.J⁻¹]⟩
  have hxJ : s.J⁻¹ * s.J = 1 := inv_mul_cancel₀ h_step_35628.ne'
  have hy : Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J ≤ 3 * s.J⁻¹ := by
    have : 2 * s.J⁻¹ ^ 3 * s.J = 2 * s.J⁻¹ ^ 2 := by rw [pow_succ, mul_assoc, mul_assoc, hxJ, mul_one]
    nlinarith
  have hy0 : 0 ≤ Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J :=
    add_nonneg (Real.binEntropy_nonneg (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])) (by positivity)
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
  have ev {q : Sc → Prop} (hq : ∀ᶠ s' in aux_sym_2357.aux_decl_282, q s') : q s := aux_sym_2357.eventually_iff_lem_15.1 hq s h.ok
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
        (pow_le_pow_right₀ h_step_36780 (by omega)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJ1))
      _ ≤ s.aux_sym_363 n 10 := hbase
      _ ≤ (s.aux_sym_363 n 10 : ℝ) + 2 := by linarith

end aux_sym_5167.E.AuxNs6906
