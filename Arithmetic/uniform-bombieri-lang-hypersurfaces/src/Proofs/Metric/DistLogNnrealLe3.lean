import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124

theorem log_le_lem_302 {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have aux_sym_5417 : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left aux_sym_5417 hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

theorem aux_lem_25941 : auxDef_8088 := by
  intro aux_sym_8572 lattice A d n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, hlip⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.pl q).aux_sym_10069 (R.aux_sym_283 q m) = 0 := ((A.pl q).dist_nnreal_eq_zero_lem _ 0).2.1
  have t1 := aux_sym_8572.exact.t1
  have t2 := aux_sym_8572.exact.t2
  have aux_sym_9222 := aux_sym_8572.exact.aux_sym_9222
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := (aux_sym_9222 A d q (R.aux_sym_283 q m) hvol).2 K.S.c₀ y z K.S.aux_sym_4644 K.S.hA.box K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := log_le_lem_302 K.S.hA.nonneg K.S.one_le
    have aux_sym_6613 := hK.aux_sym_9945
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, h_step_55918⟩ := hg
    have aux_sym_5944 : auxDef_1178 g (R.Z ∘ Sum.inl) = R.Z ∘ Sum.inl :=
      funext fun x => aux_sym_1256.Renaming.eq_of_finset_lem_117 h_step_55918 hdisj.symm (R.fld_878 x)
    have h_step_1592 : aux_sym_10349 (auxDef_1178 g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π := by
      rw [aux_sym_5944]
      have h0 : aux_sym_10349 (R.Z ∘ Sum.inl) (R.Z ∘ Sum.inl) 0 := by simp [aux_sym_10349, aux_sym_1256.aux_sym_297]
      exact h0.trans hK.aux_sym_10912.1.le
    have hd := hfix g h_step_1592
    have e1 := (t1 A d q g (g⁻¹ • R.aux_sym_283 q m)).2.2.1 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (t2 A d q (g⁻¹ • R.aux_sym_283 q m) (R.aux_sym_283 q m) ((A.aux_eq_lem_12039 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.aux_sym_283 q m) (R.aux_sym_283 q m) = dist (g • R.aux_sym_283 q m) (R.aux_sym_283 q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have h_step_7959 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ aux_sym_2804 y.aux_sym_2728 := dist_nonneg
    have aux_sym_3326 : 0 ≤ K.aux_sym_5656 60 := (hK.aux_lt_lem_457 60).le
    have aux_sym_1236 : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hK.aux_le_lem_2126 (i := 0) (j := 13) (by norm_num)
      have hL := hK.aux_eq_lem_1769
      have hLp := hK.aux_sym_9473
      have h_step_21512 : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.aux_sym_9445.1]
    have aux_sym_5024 : Real.log ((q : ℕ) : ℝ) * (aux_sym_2804 y.aux_sym_2728 * dist (g⁻¹ • R.aux_sym_283 q m) (R.aux_sym_283 q m)) ≤
        K.aux_sym_5656 60 * K.J * aux_sym_2804 y.aux_sym_2728 := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (aux_sym_2804 y.aux_sym_2728 * dist (g • R.aux_sym_283 q m) (R.aux_sym_283 q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (aux_sym_2804 y.aux_sym_2728 * (m * (3 * K.aux_sym_5656 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) h_step_7959
        _ = K.aux_sym_5656 60 * aux_sym_2804 y.aux_sym_2728 * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.aux_sym_5656 60 * aux_sym_2804 y.aux_sym_2728 * K.J := mul_le_mul_of_nonneg_left aux_sym_1236 (mul_nonneg aux_sym_3326 hn)
        _ = K.aux_sym_5656 60 * K.J * aux_sym_2804 y.aux_sym_2728 := by ring
    have aux_sym_4595 : g • y = A.toAuxStruct53.aux_sym_192 g y := rfl
    rw [aux_sym_4595, e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y hy
    have h4 := (t2 A d q (R.aux_sym_283 q m) (R.aux_sym_283 q m) hvol hvol).2.2.2.1 y hy.1
    have hn : 0 ≤ aux_sym_2804 y.aux_sym_2728 := dist_nonneg
    calc -logDef_120 d q (R.aux_sym_283 q m) y ≤ Real.log ((q : ℕ) : ℝ) * dist (R.aux_sym_283 q m) AuxNs423.o * aux_sym_2804 y.aux_sym_2728 := h4
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J * aux_sym_2804 y.aux_sym_2728 := mul_le_mul_of_nonneg_right hlip hn

end aux_sym_5167.E.AuxStruct286
