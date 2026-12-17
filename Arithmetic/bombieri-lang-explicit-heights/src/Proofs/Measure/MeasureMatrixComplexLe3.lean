import Proofs.General.AuxLemmas407

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.MeasureMatrixNs37

open aux_sym_5167.AuxNs5459

variable {N n : ℕ}

theorem log_sum_le_lem_40 (h_step_28269 : sum_aux_7) {y : AuxStruct22 N} (hy : y ≠ 0) {V : Fin n → AuxStruct22 N}
    (hV : 0 < aux_decl_156 (Fin.cons y V : Fin (n + 1) → AuxStruct22 N)) :
    (n : ℝ) - ∑ j, aux_decl_566 y (V j) ≤
      -Real.log (aux_decl_156 (Fin.cons y V : Fin (n + 1) → AuxStruct22 N)) + (n + 1) * Real.log (aux_sym_1914 y) := by
  set S := ∑ j, aux_decl_566 y (V j) with h_step_38171
  set g := aux_decl_156 (Fin.cons y V : Fin (n + 1) → AuxStruct22 N) with hg
  have hG := (h_step_28269 N n).2 y hy
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => ((hG.2 (V j)).2.1)
  have hle : g ≤ aux_sym_1914 y ^ (n + 1) * (S / n) ^ n := hG.1 V
  have aux_sym_8200 : 0 < aux_sym_1914 y ^ (n + 1) * (S / n) ^ n := lt_of_lt_of_le hV hle
  have ha : aux_sym_1914 y ^ (n + 1) ≠ 0 := fun h => by rw [h, zero_mul] at aux_sym_8200; exact lt_irrefl _ aux_sym_8200
  have hb : (S / n) ^ n ≠ 0 := fun h => by rw [h, mul_zero] at aux_sym_8200; exact lt_irrefl _ aux_sym_8200
  have aux_sym_5417 : Real.log g ≤ (n + 1) * Real.log (aux_sym_1914 y) + n * Real.log (S / n) := by
    have := Real.log_le_log hV hle
    rw [Real.log_mul ha hb, Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have h_step_2030 : (n : ℝ) * Real.log (S / n) ≤ S - n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [h_step_38171]
    · have hn : (0 : ℝ) < n := by exact_mod_cast hpos
      have hSn : S / n ≠ 0 := fun h => hb (by rw [h]; exact zero_pow hpos.ne')
      have h_step_49122 : 0 < S / n := lt_of_le_of_ne (div_nonneg hS0 hn.le) (Ne.symm hSn)
      have := Real.log_le_sub_one_of_pos h_step_49122
      calc (n : ℝ) * Real.log (S / n) ≤ n * (S / n - 1) := mul_le_mul_of_nonneg_left this hn.le
        _ = S - n := by field_simp
  linarith

private lemma norm_eq_of_matrix_complex_lem_2 {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) (V : AuxStruct22 k) :
    aux_sym_1413 H (c • V) = ‖c‖ ^ 2 * aux_sym_1413 H V := by
  unfold aux_sym_1413
  rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star c = (starRingEnd ℂ) c from rfl, RCLike.mul_conj]; push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma matrix_complex_lem_21 {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × AuxStruct22 k => aux_sym_1413 (Matrix.of p.1) p.2 := by
  unfold aux_sym_1413
  refine Complex.continuous_re.comp ?_
  refine Continuous.dotProduct (by fun_prop) ?_
  exact Continuous.matrix_mulVec (by exact continuous_fst) continuous_snd

theorem sum_le_of_complex_dist_lem (aux_sym_9179 : aux_decl_748) (C : aux_sym_1527 N n) {δ : ℝ} {φ : AuxStruct22 N → ℝ}
    (hφ : auxDef_262 φ) {X : ℂ → AuxStruct22 N} {b : ℂ → Fin n → AuxStruct22 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.aux_sym_8060)
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.aux_sym_198 δ φ (X z) (b z j) ≤ n) :
    ∑ j, Real.circleAverage (fun z => C.aux_sym_198 δ φ (X z) (z • b z j)) 0 1 ≤ n := by
  obtain ⟨H, h_step_3871, hH⟩ := (aux_sym_9179 N n C δ φ hφ).1
  have h_step_46513 : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hcont : ∀ j, ContinuousOn (fun z => C.aux_sym_198 δ φ (X z) (z • b z j)) (sphere (0 : ℂ) 1) := by
    intro j
    have h_step_18364 : ContinuousOn X (closedBall (0 : ℂ) 1) := fun z hz => (hX z hz).continuousAt.continuousWithinAt
    have hbc : ContinuousOn b (closedBall (0 : ℂ) 1) := fun z hz => (hb z hz).continuousAt.continuousWithinAt
    have h_step_37984 : ContinuousOn (fun z => H (X z)) (closedBall (0 : ℂ) 1) := h_step_3871.comp h_step_18364 fun z hz => hXC z hz
    have hV : ContinuousOn (fun z : ℂ => z • b z j) (closedBall (0 : ℂ) 1) :=
      continuousOn_id.smul (continuous_apply j |>.comp_continuousOn hbc)
    have hQ := (matrix_complex_lem_21 (k := N)).comp_continuousOn (h_step_37984.prodMk hV)
    refine (hQ.mono h_step_46513).congr fun z hz => ?_
    rw [(hH (X z) (hXC z (h_step_46513 hz))).2]
    rfl
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      CircleIntegrable (fun z => C.aux_sym_198 δ φ (X z) (z • b z j)) 0 1 :=
    fun j _ => (hcont j).circleIntegrable zero_le_one
  rw [← Real.circleAverage_fun_sum hint]
  refine Real.circleAverage_mono_on_of_le_circle ?_ fun z hz => ?_
  · exact (continuousOn_finsetSum _ fun j _ => hcont j).circleIntegrable zero_le_one
  · rw [abs_one] at hz
    have aux_sym_10234 : ‖z‖ = 1 := by simpa using hz
    have h_step_48588 := hXC z (h_step_46513 hz)
    calc ∑ j, C.aux_sym_198 δ φ (X z) (z • b z j) = ∑ j, C.aux_sym_198 δ φ (X z) (b z j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(hH (X z) h_step_48588).2, (hH (X z) h_step_48588).2, norm_eq_of_matrix_complex_lem_2, aux_sym_10234, one_pow, one_mul]
      _ ≤ n := hs z hz

end aux_sym_5167.AuxNs5459.MeasureMatrixNs37
