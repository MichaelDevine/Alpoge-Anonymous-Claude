import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

private theorem aux_le_lem_2336 (A : aux_sym_279) (q : Nat.Primes) (T : A.M.Sub Unit) :
    aux_sym_2804 (aux_sym_6440.aux_sym_294 T).aux_sym_2728 ≤ 1 := by
  have hm := (A.pl q).aux_sym_1852
  have h₁ := aux_sym_6440.aux_le_lem_2853 hm (aux_sym_6440.aux_sym_294 T)
  have h₂ : aux_sym_2804 (aux_sym_6440.aux_sym_294 T) ^ 2 ≤ 1 := (aux_sym_6440.aux_eq_lem_10643 T).trans_le ((aux_sym_6440.aux_sym_630 T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (aux_sym_6881 _)).1 h₂)

theorem aux_lem_8325 : auxDef_8748 := by
  intro aux_sym_8572 aux_sym_2777 aux_sym_5564 aux_sym_10065
  intro A d n ι _ _ K dep τ a hK hS V z x hz hx aux_sym_2965
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, aux_sym_4109, -⟩ := aux_sym_8572.aux_sym_10485
  have aux_sym_8186 := aux_sym_2777 K hK
  obtain ⟨h_step_33896, aux_sym_8921, h_step_17052⟩ := aux_sym_10065 a hK hS V x hx aux_sym_2965
  have h_step_20049 : K.aux_sym_7899 (((1 : ℕ) : ℝ≥0) • aux_sym_6440.aux_sym_294 (x.eval V.val)) :=
    (aux_sym_8186.ind 1 _ 0 h_step_33896 aux_sym_8921 hK.aux_le_lem_9556 (aux_sym_8186.mono 0 1 0 aux_sym_8186.zero zero_le_one)).1
  have h_step_27897 := aux_sym_8186.mv (a.mv z)⁻¹ _ h_step_20049.1
  have hmid := h_step_27897.2.2.2.2 h_step_20049
  have h_step_29594 : AuxNs96.auxDef_12039 K.S a.F (((1 : ℕ) : ℝ≥0) • aux_sym_6440.aux_sym_294 (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    aux_sym_4109 K.S a.F _ _ _ _ _ _ _ (h_step_17052 1) le_rfl (by linarith [hK.aux_sym_10912.1])
      (mul_le_mul_of_nonneg_right (hK.aux_le_lem_42 (by norm_num)) hK.aux_le_lem_9047)
  have h_step_45126 := aux_sym_5564 K.S a.F z (a.mv z) _ _ _ _ _ a.aux_sym_662.1 (a.fld_1858 z hz) h_step_29594
  have htop := a.top _ _ hmid (by positivity) h_step_45126
  have hvol : (A.pl a.q).aux_sym_10069 (a.mv z • a.Λ) = 0 := (A.aux_eq_lem_12039 a.q (a.mv z) a.Λ).1.trans a.aux_sym_10069
  have h₃ := (aux_sym_8572.exact.aux_sym_9222 A d a.q (a.mv z • a.Λ) hvol).1 (x.eval V.val) ((1 : ℕ) : ℝ≥0)
  have h₁ := (aux_sym_8572.exact.t1 A d a.q (a.mv z) a.Λ).2.2.1 _ hmid.1
  have hgy : A.toAuxStruct53.aux_sym_192 (a.mv z) ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • aux_sym_6440.aux_sym_294 (x.eval V.val)) =
      ((1 : ℕ) : ℝ≥0) • aux_sym_6440.aux_sym_294 (x.eval V.val) := smul_inv_smul (a.mv z) _
  rw [hgy, h₃] at h₁
  have hΨ : a.auxDef_140 z (x.eval V.val) =
      -logDef_120 d a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • aux_sym_6440.aux_sym_294 (x.eval V.val)) := by
    rw [← h₁]
    simp [AuxNs97.auxDef_140]
  have hn : aux_sym_2804 ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • aux_sym_6440.aux_sym_294 (x.eval V.val)).aux_sym_2728 ≤ 1 := by
    rw [h_step_27897.2.1, aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871]
    simpa using aux_le_lem_2336 A a.q (x.eval V.val)
  have aux_sym_5952 := hK.aux_lt_lem_956
  have e₁ : K.aux_sym_5656 10 * K.J * aux_sym_2804 ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • aux_sym_6440.aux_sym_294 (x.eval V.val)).aux_sym_2728 ≤
      K.aux_sym_5656 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.aux_lt_lem_457 10).le aux_sym_5952.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.aux_sym_5656 4 * K.J := by
    have := hK.aux_lt_lem_883 15
    have := hK.aux_lt_lem_883 4
    simp only [aux_sym_190.aux_sym_5656, aux_sym_190.lam, Nat.cast_one]
    field_simp
  have e₃ : K.aux_sym_5656 10 + K.aux_sym_5656 4 + K.aux_sym_5656 40 ≤ K.aux_sym_5656 2 := by
    linarith [hK.aux_le_lem_9100 (i := 3) (j := 10) (by norm_num), hK.aux_le_lem_9100 (i := 3) (j := 4) (by norm_num),
      hK.aux_le_lem_9100 (i := 3) (j := 40) (by norm_num), hK.aux_le_lem_760 (i := 2) (j := 3) (by norm_num), hK.aux_lt_lem_457 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ aux_sym_5952.le
  rw [hΨ]
  linarith
end aux_sym_5167.E.AuxStruct286
