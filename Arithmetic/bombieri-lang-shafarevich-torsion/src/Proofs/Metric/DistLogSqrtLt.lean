import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124

theorem aux_lt_lem_863 : ∀ x : ℕ, x < 2 ^ x
  | 0 => Nat.one_pos
  | x + 1 => by
    have h := aux_lt_lem_863 x
    rw [pow_succ]
    linarith

theorem log_le_lem_841 (Q : ℕ) : Q ^ 19 ≤ 2 ^ (19 * (Nat.log 2 Q + 1)) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num) Q).le 19

theorem log_le_lem_625 {Q : ℕ} (hQ : 16 ≤ Q) : 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 ≤ Q ^ 50 := by
  have h1 : 2 ^ (Nat.log 2 Q + 1) ≤ 2 * Q := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h2 : 2 ^ 39 ≤ Q ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 12)
  have h3 : 2 * (19 * (Nat.log 2 Q + 1)) = (Nat.log 2 Q + 1) * 38 := by ring
  calc 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 = (2 ^ (Nat.log 2 Q + 1)) ^ 38 * 2 := by
        rw [h3, pow_mul]
    _ ≤ (2 * Q) ^ 38 * 2 := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left h1 38)
    _ = 2 ^ 39 * Q ^ 38 := by ring
    _ ≤ Q ^ 12 * Q ^ 38 := Nat.mul_le_mul_right _ h2
    _ = Q ^ 50 := by ring

theorem log_le_lem_512 {Q : ℕ} (hQ : 1 ≤ Q) : 2 * (19 * (Nat.log 2 Q + 1)) ≤ 38 * Q := by
  have h : Nat.log 2 Q < Q := (aux_lt_lem_863 _).trans_le (Nat.pow_log_le_self 2 (by omega))
  omega

theorem aux_lem_9768 : auxDef_3055 := by
  intro aux_sym_8572 aux_sym_2777 aux_sym_7707 aux_sym_2413 aux_sym_7979 A d n ι _ _ K dep τ hN hS R q m hG
  unfold auxDef_10952
  intro y e h_step_8966 he h_step_19881
  have hML : NnrealStruct3 K := aux_sym_2777 K hN
  obtain ⟨h_step_37007, -, -⟩ := aux_sym_7707 K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := h_step_37007
  obtain ⟨-, -, -, -, h_step_16343, -, -, h_step_35562, -⟩ := aux_sym_8572.aux_sym_10485
  have h_step_19722 : AuxNs96.auxDef_200 K.S R.I (g • y) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := by
    have h := h_step_35562 K.S R.I R.F g⁻¹ y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) 1 h_step_19881
      (aux_sym_2413 K dep τ hN hS R q m g hoff)
    rwa [inv_inv] at h
  have aux_sym_6640 := log_le_lem_841 K.Q
  have aux_sym_969 := log_le_lem_625 (le_trans (by norm_num) hN.fld_374)
  have aux_sym_9068 := log_le_lem_512 (le_trans (by norm_num) hN.fld_374)
  generalize 19 * (Nat.log 2 K.Q + 1) = k at aux_sym_6640 aux_sym_969 aux_sym_9068
  have h_step_12079 : (K.Q : ℝ) ^ 19 ≤ 2 ^ k := by exact_mod_cast aux_sym_6640
  have h_step_22335 : (2 : ℝ) ^ (2 * k) * 2 ≤ (K.Q : ℝ) ^ 50 := by exact_mod_cast aux_sym_969
  have h_step_26573 : ((2 * k : ℕ) : ℝ) ≤ 38 * K.Q := by exact_mod_cast aux_sym_9068
  have h_step_54948 : Real.sqrt 2 ^ (2 * k) = 2 ^ k := by
    rw [pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h_step_54861 := hML.mv g y h_step_8966.1
  have h_step_23076 : K.aux_sym_7899 (g • y) := h_step_54861.2.2.2.2 h_step_8966
  have hY : 0 ≤ aux_sym_2804 y.aux_sym_2728 := aux_sym_6881 _
  have h_step_51115 : 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.S.aux_sym_4644 :=
    calc 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 50 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ ((le_mul_of_one_le_right (Nat.zero_le _) (by norm_num)).trans aux_sym_969)
      _ = K.Q ^ 60 * K.ρ := by ring
      _ ≤ K.S.aux_sym_4644 := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.aux_le_lem_9556
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.aux_lt_lem_780.le (one_le_mul_of_one_le_of_one_le (hN.aux_le_lem_73 10) hρ)
  have hc : 2 * K.S.c₀ * (K.S.aux_sym_4644 : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.aux_sym_9945.trans (div_le_self hN.aux_lt_lem_956.le (hN.aux_le_lem_73 60))).trans hN.low.2.2.1).trans hX
  have h_step_48837 : (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.aux_sym_4644 : ℝ) ^ 2) ≤ K.S.aux_sym_9049 :=
    calc (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + 2 * K.S.c₀ * (K.S.aux_sym_4644 : ℝ) ^ 2)
        ≤ (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + (K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((2 : ℝ) ^ (2 * k) * 2) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 50 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) :=
          mul_le_mul_of_nonneg_right h_step_22335 (by linarith [hN.aux_lt_lem_780])
      _ = (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.aux_sym_9049 := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + 2 * ((2 * k : ℕ) : ℝ) * K.S.aux_sym_5341 < K.S.W.card := by
    apply hN.card_lt_lem_9
    have e1 : (K.Q : ℝ) ^ 10 + 1 + 76 * K.Q ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.aux_le_lem_2126 (i := 1) (j := 10) (by norm_num)
      have a2 := hN.aux_le_lem_2126 (i := 10) (j := 60) (by norm_num)
      have a3 := hN.aux_le_lem_73 10
      rw [pow_one] at a1
      linarith [hN.aux_lt_lem_1298]
    have e2 : 2 * ((2 * k : ℕ) : ℝ) * K.S.aux_sym_5341 ≤ 2 * (38 * K.Q) * K.μ :=
      mul_le_mul (by linarith) hN.aux_sym_5341.2.1 hN.aux_sym_5341.1 (by positivity)
    have aux_sym_7858 := mul_le_mul_of_nonneg_right e1 hN.aux_le_lem_9047
    linarith [hN.aux_le_lem_3133]
  have ha : 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.aux_lt_lem_883 8).le hN.aux_sym_9855.le) hN.aux_lt_lem_956.le
  have ha' : 0 ≤ K.aux_sym_5656 60 * K.J := mul_nonneg (hN.aux_lt_lem_457 60).le hN.aux_lt_lem_956.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.aux_lt_lem_956.le (hN.aux_lt_lem_883 60).le
  have main : -logDef_120 d q (R.aux_sym_283 q m) (g • y) ≤
      ((K.Q : ℝ) ^ 8 * K.lam * K.J / Real.sqrt 2 ^ (2 * k) + 2 * (K.aux_sym_5656 60 * K.J)) * aux_sym_2804 (g • y).aux_sym_2728 +
        4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.aux_sym_5656 60 * K.J)) * (e + K.S.aux_sym_79) +
        K.J / (K.Q : ℝ) ^ 60 :=
    h_step_16343 K.S R.I _ _ _ _ (aux_sym_7979 K dep τ hN hS R q m hG) ha ha' hμ hN.aux_sym_5341.1 (2 * k) (g • y)
      (K.Q ^ 10 * K.ρ) _ e _ h_step_23076.1 h_step_23076.2.1 h_step_23076.2.2 h_step_51115 h_step_48837 h_step_19722 he hcard
  rw [h_step_54948, h_step_54861.2.1] at main
  have hvol : (A.pl q).aux_sym_10069 (R.aux_sym_283 q m) = 0 := ((A.pl q).dist_nnreal_eq_zero_lem ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have h_step_39881 : (A.pl q).aux_sym_10069 (g • R.aux_sym_283 q m) = 0 := (A.aux_eq_lem_12039 q g _).1.trans hvol
  have aux_sym_9572 : logDef_120 d q (g • R.aux_sym_283 q m) (g • y) = logDef_120 d q (R.aux_sym_283 q m) y :=
    (aux_sym_8572.exact.t1 A d q g (R.aux_sym_283 q m)).2.2.1 y h_step_8966.1
  have aux_sym_10464 := (aux_sym_8572.exact.t2 A d q (g • R.aux_sym_283 q m) (R.aux_sym_283 q m) h_step_39881 hvol).2.1 (g • y)
  rw [h_step_54861.2.1] at aux_sym_10464
  have aux_sym_5417 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have h_step_49257 : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.aux_sym_9445.1])
  have h_step_36575 : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.aux_sym_5656 11 * K.J := by
    have h1 := aux_sym_190.AuxNs2514.aux_eq_lem_15160 (K := K) 0
    have h2 := hN.aux_eq_lem_9808 (a := 2) (i := 11) (j := 13) rfl
    rw [aux_sym_190.AuxNs2514.aux_eq_lem_16061] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.aux_sym_5656 13) * K.J := by rw [h1]; ring
      _ = 2 * K.aux_sym_5656 11 * K.J := by rw [h2]
  have aux_sym_4717 : Real.log (q : ℕ) * (aux_sym_2804 y.aux_sym_2728 * dist (g • R.aux_sym_283 q m) (R.aux_sym_283 q m)) ≤ 2 * K.aux_sym_5656 11 * K.J * aux_sym_2804 y.aux_sym_2728 :=
    calc Real.log (q : ℕ) * (aux_sym_2804 y.aux_sym_2728 * dist (g • R.aux_sym_283 q m) (R.aux_sym_283 q m))
        ≤ Real.log (q : ℕ) * (aux_sym_2804 y.aux_sym_2728 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) aux_sym_5417
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * aux_sym_2804 y.aux_sym_2728 := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * aux_sym_2804 y.aux_sym_2728 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_49257
            (mul_nonneg (by positivity) hN.aux_sym_9855.le)) hY
      _ = 2 * K.aux_sym_5656 11 * K.J * aux_sym_2804 y.aux_sym_2728 := by rw [h_step_36575]
  have s1 : -logDef_120 d q (R.aux_sym_283 q m) y ≤ -logDef_120 d q (R.aux_sym_283 q m) (g • y) + 2 * K.aux_sym_5656 11 * K.J * aux_sym_2804 y.aux_sym_2728 := by
    have := (abs_le.1 aux_sym_10464).1
    rw [aux_sym_9572] at this
    linarith
  have h_step_17208 : (K.Q : ℝ) ≠ 0 := hN.aux_lt_lem_1298.ne'
  have c0 : (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ K.aux_sym_5656 11 * K.J :=
    calc (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / (K.Q : ℝ) ^ 19 :=
          div_le_div_of_nonneg_left ha (hN.aux_lt_lem_883 19) h_step_12079
      _ = K.aux_sym_5656 11 * K.J := by
          rw [aux_sym_190.AuxNs2514.aux_eq_lem_12762]
          field_simp
  have c1 : ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2 ^ k + 2 * (K.aux_sym_5656 60 * K.J) + 2 * K.aux_sym_5656 11 * K.J) * aux_sym_2804 y.aux_sym_2728 ≤
      K.aux_sym_5656 10 * K.J * aux_sym_2804 y.aux_sym_2728 := by
    apply mul_le_mul_of_nonneg_right _ hY
    have a1 := hN.aux_le_lem_760 (i := 11) (j := 60) (by norm_num)
    have a2 := hN.aux_le_lem_760 (i := 10) (j := 11) (by norm_num)
    have a3 : K.aux_sym_5656 60 * K.J ≤ K.aux_sym_5656 11 * K.J := mul_le_mul_of_nonneg_right (hN.aux_le_lem_9100 (by norm_num)) hN.aux_lt_lem_956.le
    have aux_sym_6438 : 100 * (K.aux_sym_5656 11 * K.J) ≤ K.aux_sym_5656 10 * K.J := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right a2 hN.aux_lt_lem_956.le
    have aux_sym_6135 := hN.aux_lt_lem_457 11
    nlinarith [hN.aux_lt_lem_956]
  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.aux_sym_5656 60 * K.J)) ≤
      (K.Q : ℝ) ^ 11 * K.lam * K.J := by
    have hP : 0 < K.lam * K.J := mul_pos hN.aux_sym_9855 hN.aux_lt_lem_956
    have aux_sym_8407 : (K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.aux_sym_5656 60 * K.J) ≤ 3 * (K.Q : ℝ) ^ 8 * (K.lam * K.J) := by
      have f1 : K.aux_sym_5656 60 ≤ K.lam := (hN.aux_le_lem_9100 (Nat.zero_le 60)).trans_eq aux_sym_190.AuxNs2514.aux_eq_lem_16061
      have f2 : K.aux_sym_5656 60 * K.J ≤ K.lam * K.J := mul_le_mul_of_nonneg_right f1 hN.aux_lt_lem_956.le
      have aux_sym_2616 : K.lam * K.J ≤ (K.Q : ℝ) ^ 8 * (K.lam * K.J) := le_mul_of_one_le_left hP.le (hN.aux_le_lem_73 8)
      linarith
    have aux_sym_6691 : 4 * ((2 * k : ℕ) : ℝ) ≤ 152 * K.Q := by linarith
    have aux_sym_5404 : 456 * (K.Q : ℝ) ^ 9 ≤ (K.Q : ℝ) ^ 11 := by
      have g1 := hN.aux_le_lem_2126 (i := 9) (j := 10) (by norm_num)
      have g2 := hN.aux_le_lem_2126 (i := 10) (j := 11) (by norm_num)
      have aux_sym_8244 := hN.aux_lt_lem_883 9
      linarith
    calc 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.aux_sym_5656 60 * K.J))
        ≤ (152 * K.Q) * (3 * (K.Q : ℝ) ^ 8 * (K.lam * K.J)) :=
          mul_le_mul aux_sym_6691 aux_sym_8407 (by positivity) (by positivity)
      _ = 456 * (K.Q : ℝ) ^ 9 * (K.lam * K.J) := by ring
      _ ≤ (K.Q : ℝ) ^ 11 * (K.lam * K.J) := mul_le_mul_of_nonneg_right aux_sym_5404 hP.le
      _ = (K.Q : ℝ) ^ 11 * K.lam * K.J := by ring
  have hB0 : 0 ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.aux_sym_5656 60 * K.J)) := by positivity
  have c2 := mul_le_mul_of_nonneg_right hB he
  have aux_sym_10146 : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.aux_sym_5656 60 * K.J)) * K.S.aux_sym_79 ≤ K.aux_sym_5656 49 * K.J :=
    calc 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.aux_sym_5656 60 * K.J)) * K.S.aux_sym_79
        ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.lam * K.J + 2 * (K.aux_sym_5656 60 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.tr.1 hB0
      _ ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K.aux_sym_5656 49 * K.J := by
          rw [aux_sym_190.AuxNs2514.aux_eq_lem_12762]
          field_simp
  have aux_sym_10046 : K.aux_sym_5656 49 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.aux_sym_5656 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.aux_sym_5656 60 * K.J := by
      rw [aux_sym_190.AuxNs2514.aux_eq_lem_12762, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.aux_lt_lem_956.le hN.aux_le_lem_6335) (hN.aux_lt_lem_883 60).le
    have f2 : K.aux_sym_5656 49 * K.J ≤ K.aux_sym_5656 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.aux_le_lem_9100 (by norm_num)) hN.aux_lt_lem_956.le
    have aux_sym_2616 : K.aux_sym_5656 60 * K.J ≤ K.aux_sym_5656 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.aux_le_lem_9100 (by norm_num)) hN.aux_lt_lem_956.le
    have aux_sym_9157 : 100 * (K.aux_sym_5656 41 * K.J) ≤ K.aux_sym_5656 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.aux_le_lem_760 (by norm_num)) hN.aux_lt_lem_956.le
    have aux_sym_3991 : 0 ≤ K.aux_sym_5656 41 * K.J := mul_nonneg (hN.aux_lt_lem_457 41).le hN.aux_lt_lem_956.le
    linarith
  linarith [main, s1, c1, c2, aux_sym_10146, aux_sym_10046]

end aux_sym_5167.E.AuxStruct286
