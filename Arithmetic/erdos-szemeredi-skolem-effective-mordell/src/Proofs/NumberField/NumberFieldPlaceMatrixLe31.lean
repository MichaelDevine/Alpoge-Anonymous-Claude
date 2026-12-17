module
public import Proofs.NumberField.NumberFieldPlaceMatrix27
public import Proofs.General.AuxLemmas515

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField Finset

private theorem log_le_lem_46 (m : ℕ) : Real.log m ≤ m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · have := Real.log_le_sub_one_of_pos (Nat.cast_pos.2 h : (0 : ℝ) < m)
    linarith

private theorem log_le_lem_297 (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 := by
  have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos m) h1
  rw [Real.log_pow] at h2
  calc Real.log (m.factorial : ℝ) ≤ m * Real.log m := h2
    _ ≤ m * m := mul_le_mul_of_nonneg_left (log_le_lem_46 m) (Nat.cast_nonneg _)
    _ = (m : ℝ) ^ 2 := by ring

private theorem aux_le_lem_8115 (n R d : ℕ) :
    5 * d * n ^ 2 + d ^ 2 * n ^ 2 ≤ aux_decl_475 n R d ∧ d * n ≤ aux_decl_475 n R d ∧
      n ≤ aux_decl_475 n R d ∧
      (d * d + d * R ^ n) * n ^ 2 + d * n ^ 2 ≤ aux_decl_475 n R d ∧
      (d * d + d * R ^ n) * n ≤ aux_decl_475 n R d := by
  set X := R ^ n with hX
  set Q := (n + 1) ^ 2 * (d + 1) ^ 2 * (X + d + 2) with hQ
  have hC : aux_decl_475 n R d = 6 * Q := rfl
  have hn2 : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hn1 : n ≤ (n + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (n + 1))
  have aux_sym_1538 : d ≤ (d + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow two_ne_zero (d + 1))
  have h_step_17414 : d * (d + X + 1) ≤ (d + 1) ^ 2 * (X + d + 2) := Nat.mul_le_mul aux_sym_1538 (by omega)
  have h_step_47249 : d * (d + X) ≤ (d + 1) ^ 2 * (X + d + 2) := Nat.mul_le_mul aux_sym_1538 (by omega)
  have h_step_35987 : d * (d + 5) ≤ 6 * (d + 1) ^ 2 := by
    calc d * (d + 5) ≤ (d + 1) * (6 * (d + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * (d + 1) ^ 2 := by ring
  have hd : d ≤ (d + 1) ^ 2 * (X + d + 2) :=
    le_trans aux_sym_1538 (Nat.le_mul_of_pos_right _ (by omega))
  have h_step_8187 : (n + 1) ^ 2 * (d + 1) ^ 2 ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc 5 * d * n ^ 2 + d ^ 2 * n ^ 2 = (d * (d + 5)) * n ^ 2 := by ring
      _ ≤ (6 * (d + 1) ^ 2) * (n + 1) ^ 2 := Nat.mul_le_mul h_step_35987 hn2
      _ = 6 * ((n + 1) ^ 2 * (d + 1) ^ 2) := by ring
      _ ≤ 6 * Q := Nat.mul_le_mul_left _ h_step_8187
      _ = _ := hC.symm
  · calc d * n ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul hd hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc n ≤ (n + 1) ^ 2 := hn1
      _ ≤ (n + 1) ^ 2 * ((d + 1) ^ 2 * (X + d + 2)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n ^ 2 + d * n ^ 2 = (d * (d + X + 1)) * n ^ 2 := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul h_step_17414 hn2
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm
  · calc (d * d + d * X) * n = (d * (d + X)) * n := by ring
      _ ≤ ((d + 1) ^ 2 * (X + d + 2)) * (n + 1) ^ 2 := Nat.mul_le_mul h_step_47249 hn1
      _ = Q := by ring
      _ ≤ 6 * Q := by omega
      _ = _ := hC.symm

theorem aux_lem_5239 (hP : matrixComplexNormDef_18) : numberFieldPlaceFinrankDef_34 aux_decl_475 := by
  intro n R d K _ _ hd L h₁ hL hh T h_step_14247 aux_sym_5389 hF a b x lam hS
  have h_step_46850 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (NumberField.discr_ne_zero (K := K))
    exact_mod_cast this
  have hs1 : 1 ≤ numberFieldLogDef_7 K h₁ := by unfold numberFieldLogDef_7; linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hV : placeLogSumDef (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b = 0 := by simp [placeLogSumDef]
    rw [hV]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Real.log_one, mul_zero, add_zero,
      abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_step_17339 : ∀ w, ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).inf w).det ≠ 0 := fun w =>
    ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit
      (A := Matrix.of fun i j => L (h_step_14247 w i) j)).mp (hF.1 w))).ne_zero
  have aux_sym_6910 := lt_of_place_det_lem _ a b x lam hS h_step_17339
  have h_step_5230 : 0 < ∏ j, lam j := prod_pos fun j _ => aux_sym_6910 j
  have h_step_7190 : ∀ v : FinitePlace K, 0 < placeIdealDef_2 v := fun v => lt_trans one_pos (lt_of_place_lem_12 v)
  have h_step_50882 : 0 < ∏ v ∈ T, ∏ i, placeIdealDef_2 v ^ a v i :=
    prod_pos fun v _ => prod_pos fun i _ => pow_pos (h_step_7190 v) _
  have h_step_53945 : Real.log (∏ v ∈ T, ∏ i, placeIdealDef_2 v ^ a v i) =
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (placeIdealDef_2 v) := by
    rw [Real.log_prod fun v _ => (prod_pos fun i _ => pow_pos (h_step_7190 v) _).ne']
    refine sum_congr rfl fun v _ => ?_
    rw [Real.log_prod fun i _ => (pow_pos (h_step_7190 v) _).ne']
    exact sum_congr rfl fun i _ => Real.log_pow _ _
  have hV : placeLogSumDef (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b =
      (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
        Real.log (∏ v ∈ T, ∏ i, placeIdealDef_2 v ^ a v i) := by
    rw [h_step_53945]; rfl
  have h_step_46416 := place_det_le_lem (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b x lam hS
  have h_step_41976 := place_det_le_of_finset_lem L h₁ hL hh T h_step_14247 aux_sym_5389 hF
  rw [hd] at h_step_46416 h_step_41976
  have hF0 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h_step_6725 : ∏ v ∈ T, ∏ i, placeIdealDef_2 v ^ a v i ≤
      ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
        ((n.factorial : ℝ) ^ d * Real.exp (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) *
          (∏ j, lam j) ^ d) := by
    calc ∏ v ∈ T, ∏ i, placeIdealDef_2 v ^ a v i ≤
          (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K, w ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).inf w).det ^ w.mult) *
              ∏ v ∈ T, v ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).fin v).det)) *
            ∏ v ∈ T, ∏ i, placeIdealDef_2 v ^ a v i := le_mul_of_one_le_left h_step_50882.le h_step_41976
      _ = ((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d * d + d * R ^ n) *
            ((∏ w : InfinitePlace K, w ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).inf w).det ^ w.mult) *
              (∏ v ∈ T, v ((aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389).fin v).det) *
              ∏ v ∈ T, ∏ i, placeIdealDef_2 v ^ a v i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_step_46416
            (pow_nonneg (mul_nonneg hF0.le (Real.exp_pos _).le) _)
  have h_step_42983 := place_finrank_le_of_det_lem hP (aux_sym_10109.placeMatrixFinsetDef_3 L T h_step_14247 aux_sym_5389) a b x lam hS h_step_17339
    (fun v _ i j => (hL _ _).1) (fun w i j => (hL _ _).2) hn
  rw [hd] at h_step_42983
  set P := ∏ j, lam j with h_step_45036
  set NT := ∏ v ∈ T, ∏ i, placeIdealDef_2 v ^ a v i with h_step_24665
  set aux_sym_5898 := ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i with h_step_43592
  set aux_sym_6270 := Real.log |(discr K : ℝ)| with h_step_6363
  set F := (n.factorial : ℝ) with h_step_29193
  set aux_sym_4628 := F * Real.exp (n * h₁) with h_step_34179
  set c0 : ℝ := 2 * n * 2 ^ n with h_step_17458
  set aux_sym_4940 := ((d * n).factorial : ℝ) with h_step_33468
  set aux_sym_11009 := (2 * n * Real.exp h₁) ^ (d * n) with h_step_25319
  set AuxNs4330 := Real.sqrt |(discr K : ℝ)| ^ n with h_step_49654
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hdn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h2n : (0 : ℝ) < 2 * n := by have : (0 : ℝ) < n := Nat.cast_pos.2 hn; linarith
  have hc0 : 0 < c0 := mul_pos h2n (pow_pos two_pos n)
  have hFa : 0 < aux_sym_4940 := by rw [h_step_33468]; exact_mod_cast Nat.factorial_pos _
  have h_step_15045 : 0 < aux_sym_11009 := pow_pos (mul_pos h2n (Real.exp_pos _)) _
  have hsq : 0 < Real.sqrt |(discr K : ℝ)| := Real.sqrt_pos.2 (abs_pos.2
    (by exact_mod_cast NumberField.discr_ne_zero (K := K)))
  have h_step_36126 : 0 < AuxNs4330 := pow_pos hsq n
  have h_step_40486 : 0 < aux_sym_4628 := mul_pos hF0 (Real.exp_pos _)
  have aux_sym_10764 : P ^ d / (c0 ^ n) ^ d ≤ Real.exp (-aux_sym_5898) * (aux_sym_4940 * aux_sym_11009) * (NT * AuxNs4330) := by
    have h := h_step_42983
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_pow] at h
    exact h
  have h_step_38087 : P ^ d ≤ (c0 ^ n) ^ d * (Real.exp (-aux_sym_5898) * (aux_sym_4940 * aux_sym_11009) * (NT * AuxNs4330)) := by
    rwa [div_le_iff₀ (pow_pos (pow_pos hc0 n) d), mul_comm] at aux_sym_10764
  have hR1 : 0 < Real.exp (-aux_sym_5898) * (aux_sym_4940 * aux_sym_11009) := mul_pos (Real.exp_pos _) (mul_pos hFa h_step_15045)
  have h_step_2433 : 0 < NT * AuxNs4330 := mul_pos h_step_50882 h_step_36126
  have h_step_33487 : Real.log ((c0 ^ n) ^ d * (Real.exp (-aux_sym_5898) * (aux_sym_4940 * aux_sym_11009) * (NT * AuxNs4330))) =
      Real.log ((c0 ^ n) ^ d) + -aux_sym_5898 + Real.log aux_sym_4940 + Real.log aux_sym_11009 + Real.log NT + Real.log AuxNs4330 := by
    rw [Real.log_mul (pow_pos (pow_pos hc0 n) d).ne' (mul_pos hR1 h_step_2433).ne',
      Real.log_mul hR1.ne' h_step_2433.ne', Real.log_mul (Real.exp_pos _).ne' (mul_pos hFa h_step_15045).ne',
      Real.log_exp, Real.log_mul hFa.ne' h_step_15045.ne', Real.log_mul h_step_50882.ne' h_step_36126.ne']
    ring
  have h_step_31137 : Real.log ((c0 ^ n) ^ d) = ((n : ℝ) * d) * Real.log c0 := by
    rw [← pow_mul, Real.log_pow]
    push_cast
    ring
  have h_step_46640 : Real.log aux_sym_11009 = ((d : ℝ) * n) * (Real.log (2 * n) + h₁) := by
    rw [h_step_25319, Real.log_pow, Real.log_mul h2n.ne' (Real.exp_pos _).ne', Real.log_exp]
    push_cast
    ring
  have h_step_48823 : Real.log AuxNs4330 = n * (aux_sym_6270 / 2) := by
    rw [h_step_49654, Real.log_pow, Real.log_sqrt (abs_nonneg _)]
  have h_step_54328 := Real.log_le_log (pow_pos h_step_5230 d) h_step_38087
  rw [Real.log_pow, h_step_33487, h_step_31137, h_step_46640, h_step_48823] at h_step_54328
  have aux_sym_9303 : 0 < F ^ d * Real.exp aux_sym_5898 := mul_pos (pow_pos hF0 d) (Real.exp_pos _)
  have hL2 : 0 < F ^ d * Real.exp aux_sym_5898 * P ^ d := mul_pos aux_sym_9303 (pow_pos h_step_5230 d)
  have h_step_44524 := Real.log_le_log h_step_50882 h_step_6725
  rw [Real.log_mul (pow_pos h_step_40486 _).ne' hL2.ne', Real.log_pow, Real.log_mul aux_sym_9303.ne'
      (pow_pos h_step_5230 d).ne', Real.log_mul (pow_pos hF0 d).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow, Real.log_pow, h_step_34179, Real.log_mul hF0.ne' (Real.exp_pos _).ne',
    Real.log_exp] at h_step_44524
  push_cast at h_step_44524
  have h_step_46597 : Real.log F ≤ (n : ℝ) ^ 2 := log_le_lem_297 n
  have h_step_10234 : Real.log aux_sym_4940 ≤ ((d : ℝ) * n) ^ 2 := by
    have := log_le_lem_297 (d * n)
    push_cast at this
    exact this
  have h_step_21462 : Real.log (2 * n) ≤ 2 * n := by
    have := log_le_lem_46 (2 * n)
    push_cast at this
    exact this
  have aux_sym_7560 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h_step_55529 : Real.log c0 ≤ 3 * n := by
    rw [h_step_17458, Real.log_mul h2n.ne' (pow_pos two_pos n).ne', Real.log_pow]
    have := mul_le_mul_of_nonneg_left aux_sym_7560 hnn
    linarith
  obtain ⟨aux_sym_4055, aux_sym_5581, qc, aux_sym_10135, aux_sym_8398⟩ := aux_le_lem_8115 n R d
  set aux_sym_2857 : ℝ := (aux_decl_475 n R d : ℝ) with h_step_2826
  have aux_sym_5026 : (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) ≤ aux_sym_2857 := by rw [h_step_2826]; exact_mod_cast aux_sym_4055
  have aux_sym_8370 : ((d : ℝ) * n) ≤ aux_sym_2857 := by rw [h_step_2826]; exact_mod_cast aux_sym_5581
  have rc : (n : ℝ) ≤ aux_sym_2857 := by rw [h_step_2826]; exact_mod_cast qc
  have aux_sym_3555 : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n ^ 2 + d * n ^ 2 : ℝ) ≤ aux_sym_2857 := by
    rw [h_step_2826]; exact_mod_cast aux_sym_10135
  have re : (((d : ℝ) * d + d * (R : ℝ) ^ n) * n : ℝ) ≤ aux_sym_2857 := by rw [h_step_2826]; exact_mod_cast aux_sym_8398
  have aux_sym_9176 : 0 ≤ aux_sym_2857 := Nat.cast_nonneg _
  have hCs : aux_sym_2857 * (1 + h₁ + aux_sym_6270) = aux_sym_2857 + aux_sym_2857 * h₁ + aux_sym_2857 * aux_sym_6270 := by ring
  have h_step_16031 : 0 ≤ aux_sym_2857 * aux_sym_6270 := mul_nonneg aux_sym_9176 h_step_46850
  rw [hV]
  unfold numberFieldLogDef_7
  rw [← h_step_6363, abs_le]
  constructor
  ·
    set aux_sym_8950 : ℝ := (d : ℝ) * d + d * (R : ℝ) ^ n with h_step_52888
    have aux_sym_5336 : -(d * Real.log P + (aux_sym_5898 - Real.log NT)) ≤
        aux_sym_8950 * (Real.log F + n * h₁) + d * Real.log F := by linarith
    have aux_sym_5555 : aux_sym_8950 * (Real.log F + n * h₁) + d * Real.log F ≤
        (aux_sym_8950 * n ^ 2 + d * n ^ 2) + (aux_sym_8950 * n) * h₁ := by
      have e1 : aux_sym_8950 * Real.log F ≤ aux_sym_8950 * n ^ 2 := mul_le_mul_of_nonneg_left h_step_46597 (by positivity)
      have e2 : (d : ℝ) * Real.log F ≤ d * n ^ 2 := mul_le_mul_of_nonneg_left h_step_46597 hdn
      have aux_sym_7858 : aux_sym_8950 * (Real.log F + n * h₁) = aux_sym_8950 * Real.log F + (aux_sym_8950 * n) * h₁ := by ring
      linarith
    have aux_sym_3657 : (aux_sym_8950 * n ^ 2 + d * n ^ 2) + (aux_sym_8950 * n) * h₁ ≤ aux_sym_2857 + aux_sym_2857 * h₁ := by
      have aux_sym_755 : (aux_sym_8950 * n) * h₁ ≤ aux_sym_2857 * h₁ := mul_le_mul_of_nonneg_right re hh
      linarith
    linarith
  ·
    have aux_sym_5336 : (d : ℝ) * Real.log P + (aux_sym_5898 - Real.log NT) ≤ ((n : ℝ) * d) * Real.log c0 +
        Real.log aux_sym_4940 + ((d : ℝ) * n) * (Real.log (2 * n) + h₁) + n * (aux_sym_6270 / 2) := by linarith
    have e1 : ((n : ℝ) * d) * Real.log c0 ≤ ((n : ℝ) * d) * (3 * n) :=
      mul_le_mul_of_nonneg_left h_step_55529 (mul_nonneg hnn hdn)
    have e2 : ((d : ℝ) * n) * (Real.log (2 * n) + h₁) ≤ ((d : ℝ) * n) * (2 * n + h₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hdn hnn)
    have aux_sym_7858 : ((n : ℝ) * d) * (3 * n) + ((d : ℝ) * n) ^ 2 + ((d : ℝ) * n) * (2 * n + h₁) =
        (5 * d * n ^ 2 + d ^ 2 * n ^ 2 : ℝ) + ((d : ℝ) * n) * h₁ := by ring
    have aux_sym_755 : ((d : ℝ) * n) * h₁ ≤ aux_sym_2857 * h₁ := mul_le_mul_of_nonneg_right aux_sym_8370 hh
    have aux_sym_6595 : (n : ℝ) * (aux_sym_6270 / 2) ≤ aux_sym_2857 * aux_sym_6270 := by
      have : (n : ℝ) * aux_sym_6270 ≤ aux_sym_2857 * aux_sym_6270 := mul_le_mul_of_nonneg_right rc h_step_46850
      have : (0 : ℝ) ≤ n * aux_sym_6270 := mul_nonneg hnn h_step_46850
      linarith
    linarith

end aux_sym_5167.AuxNs191.AuxNs380
