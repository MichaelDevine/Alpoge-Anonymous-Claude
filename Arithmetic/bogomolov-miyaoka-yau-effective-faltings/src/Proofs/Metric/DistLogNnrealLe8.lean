import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

namespace AuxNs4787

theorem aux_le_lem_5723 {Q : ℝ} {j : ℕ} (hQ : 0 ≤ Q) (h : Q ^ 42 ≤ 2 ^ j) :
    Q ^ 21 ≤ √2 ^ j := by
  have e : (√2 ^ j) ^ 2 = 2 ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h' : (Q ^ 21) ^ 2 ≤ (√2 ^ j) ^ 2 := by
    rw [e, ← pow_mul]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h'

end AuxNs4787

open AuxNs4787 in
theorem aux_lem_9768 : auxDef_3055 := by
  intro aux_sym_6500 aux_sym_8940 aux_sym_2777 aux_sym_7707 aux_sym_2413 aux_sym_7979 A n ι _ _ K dep τ
    hN hS R q m hG
  unfold auxDef_10952
  intro y e h_step_8966 he h_step_19881
  have hML : NnrealStruct3 K := aux_sym_2777 K hN
  obtain ⟨h_step_37007, -, -⟩ := aux_sym_7707 K dep τ hN hS R q m hG
  obtain ⟨g, hoff, hdist⟩ := h_step_37007
  have h_step_19722 : K.S.distFinsetDef_3 R.I₀ R.I (g • y) (2 * (aux_sym_2804 y.aux_sym_2728 + e)) e ((K.Q : ℝ) ^ 10 * K.μ + 1) :=
    aux_sym_6500 K.S R.F R.I₀ R.I g y e (10 * K.π) _ 1 h_step_19881
      (aux_sym_2413 K dep τ hN hS R q m g hoff)
  obtain ⟨aux_sym_1538, aux_sym_5488, h_step_56180⟩ := hN.depth
  have h_step_47959 : (K.Q : ℝ) ^ 42 ≤ 2 ^ K.j₀ := by exact_mod_cast aux_sym_1538
  have h_step_54728 : (2 : ℝ) ^ K.j₀ ≤ 2 * (K.Q : ℝ) ^ 42 := by exact_mod_cast aux_sym_5488
  have h_step_18527 : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast h_step_56180
  have hs : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := aux_le_lem_5723 hN.aux_lt_lem_1298.le h_step_47959
  have hs0 : 0 < √2 ^ K.j₀ := (hN.aux_lt_lem_883 21).trans_le hs
  have h_step_54861 := hML.mv g y h_step_8966.1
  have h_step_23076 : K.aux_sym_7899 (g • y) := h_step_54861.2.2.2.2 h_step_8966
  have hY : 0 ≤ aux_sym_2804 y.aux_sym_2728 := aux_sym_6881 _
  have hδ : 0 ≤ 2 * (aux_sym_2804 y.aux_sym_2728 + e) := by positivity
  have h_step_51115 : 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.S.aux_sym_4644 := by
    have h2 : 2 * K.Q ^ 42 ≤ K.Q ^ 43 :=
      calc 2 * K.Q ^ 42 ≤ K.Q * K.Q ^ 42 := Nat.mul_le_mul_right _ (by have := hN.fld_374; omega)
        _ = K.Q ^ 43 := by ring
    calc 2 ^ K.j₀ * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 43 * (K.Q ^ 10 * K.ρ) :=
          Nat.mul_le_mul_right _ (aux_sym_5488.trans h2)
      _ = K.Q ^ 53 * K.ρ := by ring
      _ ≤ K.Q ^ 200 * K.ρ :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hN.fld_374; omega) (by norm_num))
      _ ≤ K.S.aux_sym_4644 := hN.low.1
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.aux_le_lem_9556
  have hX : K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    le_mul_of_one_le_left hN.aux_lt_lem_780.le (one_le_mul_of_one_le_of_one_le (hN.aux_le_lem_73 10) hρ)
  have aux_sym_6613 : K.S.aux_sym_9945 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
    ((hN.aux_sym_9945.trans (div_le_self hN.aux_lt_lem_956.le (hN.aux_le_lem_73 60))).trans hN.low.2.2.1).trans hX
  have h_step_2539 : 0 ≤ K.S.aux_sym_9945 := by
    have := K.S.aux_sym_8186.nonneg
    unfold AuxNs218.aux_sym_9945
    positivity
  have h_step_48837 : (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.aux_sym_9945) ≤ K.S.aux_sym_9049 := by
    have h_step_54353 : 0 ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := hN.aux_lt_lem_780.le.trans hX
    have h4 : 4 * (K.Q : ℝ) ^ 42 ≤ (K.Q : ℝ) ^ 190 :=
      le_trans (by linarith [hN.aux_lt_lem_883 42]) (hN.aux_le_lem_2126 (i := 42) (j := 190) (by norm_num))
    calc (2 : ℝ) ^ K.j₀ * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ + K.S.aux_sym_9945)
        ≤ (2 * (K.Q : ℝ) ^ 42) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) :=
          mul_le_mul h_step_54728 (by linarith) (by linarith) (by positivity)
      _ = (4 * (K.Q : ℝ) ^ 42) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 190 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := mul_le_mul_of_nonneg_right h4 h_step_54353
      _ = (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := by ring
      _ ≤ K.S.aux_sym_9049 := hN.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + ((K.j₀ : ℝ) + 1) * K.S.aux_sym_5341 < K.S.card := by
    apply hN.card_lt_lem_9
    have e1 : (K.Q : ℝ) ^ 10 + 1 + ((K.Q : ℝ) ^ 2 + 1) ≤ (K.Q : ℝ) ^ 60 := by
      have a1 := hN.aux_le_lem_2126 (i := 2) (j := 10) (by norm_num)
      have a2 := hN.aux_le_lem_2126 (i := 10) (j := 60) (by norm_num)
      have a3 := hN.aux_le_lem_73 2
      linarith
    have e2 : ((K.j₀ : ℝ) + 1) * K.S.aux_sym_5341 ≤ ((K.Q : ℝ) ^ 2 + 1) * K.μ :=
      mul_le_mul (by linarith) hN.aux_le_lem_2325 hN.aux_sym_5341.1 (by positivity)
    have aux_sym_7858 := mul_le_mul_of_nonneg_right e1 hN.aux_le_lem_9047
    linarith [hN.aux_le_lem_3133]
  have ha0 : 0 ≤ K.aux_sym_5656 11 * K.J := mul_nonneg (hN.aux_lt_lem_457 11).le hN.aux_lt_lem_956.le
  have aux_sym_4153 : 0 ≤ (K.Q : ℝ) ^ 10 * K.lam * K.J :=
    mul_nonneg (mul_nonneg (hN.aux_lt_lem_883 10).le hN.aux_sym_9855.le) hN.aux_lt_lem_956.le
  have ha' : 0 ≤ K.aux_sym_5656 60 * K.J := mul_nonneg (hN.aux_lt_lem_457 60).le hN.aux_lt_lem_956.le
  have hμ : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.aux_lt_lem_956.le (hN.aux_lt_lem_883 60).le
  have main := aux_sym_8940 K.S R.I₀ R.I _ _ _ _ _ _ R.side.1 (fun l => R.side.2.2 l)
    (aux_sym_7979 K dep τ hN hS R q m hG) ha0 aux_sym_4153 ha' hμ
    K.j₀ (g • y) (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) (2 * (aux_sym_2804 y.aux_sym_2728 + e)) e _
    h_step_23076 h_step_51115 h_step_48837 h_step_19722 hδ he hcard
  simp only [h_step_54861.2.1] at main
  have hvol : (A.aux_sym_68 q).aux_sym_10069 (R.aux_sym_283 q m) = 0 :=
    ((A.aux_sym_68 q).dist_nnreal_eq_zero_lem ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.y₀)).2.1
  have h_step_39881 : (A.aux_sym_68 q).aux_sym_10069 (g • R.aux_sym_283 q m) = 0 := (A.aux_eq_lem_12039 q g _).1.trans hvol
  have aux_sym_9572 : A.logDef_120 q (g • R.aux_sym_283 q m) (g • y) = A.logDef_120 q (R.aux_sym_283 q m) y :=
    (K.S.aux_sym_8186.twist.inv q g (R.aux_sym_283 q m)).2 y h_step_8966.1
  have aux_sym_10464 := (K.S.aux_sym_8186.twist.aux_sym_10973 q (g • R.aux_sym_283 q m) (R.aux_sym_283 q m) h_step_39881 hvol).2.1 (g • y)
  rw [h_step_54861.2.1, aux_sym_9572] at aux_sym_10464
  have aux_sym_5417 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have h_step_49257 : (m : ℝ) * Real.log (q : ℕ) ≤ K.L := hG.hi.trans (by linarith [hN.aux_sym_9445.1])
  have h_step_36575 : K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * K.aux_sym_5656 11 * K.J := by
    have h1 := aux_sym_190.AuxNs2514.aux_eq_lem_15160 (K := K) 0
    have h2 := hN.aux_eq_lem_9808 (a := 2) (i := 11) (j := 13) rfl
    rw [aux_sym_190.AuxNs2514.aux_eq_lem_16061] at h1
    calc K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) = 2 * (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
      _ = 2 * ((K.Q : ℝ) ^ 2 * K.aux_sym_5656 13) * K.J := by rw [h1]; ring
      _ = 2 * K.aux_sym_5656 11 * K.J := by rw [h2]
  have aux_sym_4717 : Real.log (q : ℕ) * (aux_sym_2804 y.aux_sym_2728 * dist (g • R.aux_sym_283 q m) (R.aux_sym_283 q m)) ≤
      2 * K.aux_sym_5656 11 * K.J * aux_sym_2804 y.aux_sym_2728 :=
    calc Real.log (q : ℕ) * (aux_sym_2804 y.aux_sym_2728 * dist (g • R.aux_sym_283 q m) (R.aux_sym_283 q m))
        ≤ Real.log (q : ℕ) * (aux_sym_2804 y.aux_sym_2728 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hY) aux_sym_5417
      _ = ((m : ℝ) * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.lam) * aux_sym_2804 y.aux_sym_2728 := by ring
      _ ≤ K.L * (2 * (K.Q : ℝ) ^ 2 * K.lam) * aux_sym_2804 y.aux_sym_2728 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_49257
            (mul_nonneg (by positivity) hN.aux_sym_9855.le)) hY
      _ = 2 * K.aux_sym_5656 11 * K.J * aux_sym_2804 y.aux_sym_2728 := by rw [h_step_36575]
  have s1 : -A.logDef_120 q (R.aux_sym_283 q m) y ≤
      -A.logDef_120 q (R.aux_sym_283 q m) (g • y) + 2 * K.aux_sym_5656 11 * K.J * aux_sym_2804 y.aux_sym_2728 := by
    have := (abs_le.1 aux_sym_10464).1
    linarith
  set P := (K.Q : ℝ) ^ 10 * K.lam * K.J with hP
  set s := √2 ^ K.j₀ with h_step_18713
  have hJY : 0 ≤ K.J * aux_sym_2804 y.aux_sym_2728 := mul_nonneg hN.aux_lt_lem_956.le hY
  have c0 : P / s ≤ K.aux_sym_5656 11 * K.J :=
    calc P / s ≤ P / (K.Q : ℝ) ^ 21 := div_le_div_of_nonneg_left aux_sym_4153 (hN.aux_lt_lem_883 21) hs
      _ = K.aux_sym_5656 11 * K.J := by
          rw [hP, aux_sym_190.AuxNs2514.aux_eq_lem_12762]
          field_simp
  have c1 : (K.j₀ : ℝ) * (K.aux_sym_5656 60 * K.J) * aux_sym_2804 y.aux_sym_2728 ≤ K.aux_sym_5656 11 * K.J * aux_sym_2804 y.aux_sym_2728 := by
    have g1 : (K.j₀ : ℝ) * K.aux_sym_5656 60 ≤ K.aux_sym_5656 11 :=
      calc (K.j₀ : ℝ) * K.aux_sym_5656 60 ≤ (K.Q : ℝ) ^ 2 * K.aux_sym_5656 60 :=
            mul_le_mul_of_nonneg_right h_step_18527 (hN.aux_lt_lem_457 60).le
        _ = K.aux_sym_5656 58 := hN.aux_eq_lem_9808 rfl
        _ ≤ K.aux_sym_5656 11 := hN.aux_le_lem_9100 (by norm_num)
    calc (K.j₀ : ℝ) * (K.aux_sym_5656 60 * K.J) * aux_sym_2804 y.aux_sym_2728 = ((K.j₀ : ℝ) * K.aux_sym_5656 60) * (K.J * aux_sym_2804 y.aux_sym_2728) := by
          ring
      _ ≤ K.aux_sym_5656 11 * (K.J * aux_sym_2804 y.aux_sym_2728) := mul_le_mul_of_nonneg_right g1 hJY
      _ = K.aux_sym_5656 11 * K.J * aux_sym_2804 y.aux_sym_2728 := by ring
  have c2 : P * (2 * (2 * (aux_sym_2804 y.aux_sym_2728 + e)) / s + 2 * (e + K.S.aux_sym_79)) =
      4 * (P / s) * aux_sym_2804 y.aux_sym_2728 + (4 * (P / s) + 2 * P) * e + 2 * (P * K.S.aux_sym_79) := by ring
  have aux_sym_10146 : 4 * (P / s) * aux_sym_2804 y.aux_sym_2728 ≤ 4 * (K.aux_sym_5656 11 * K.J) * aux_sym_2804 y.aux_sym_2728 :=
    mul_le_mul_of_nonneg_right (by linarith) hY
  have h_step_55011 : K.aux_sym_5656 11 * K.J ≤ P := by
    rw [hP, aux_sym_190.AuxNs2514.aux_eq_lem_12762, div_mul_eq_mul_div]
    exact (div_le_self (mul_nonneg hN.aux_sym_9855.le hN.aux_lt_lem_956.le) (hN.aux_le_lem_73 11)).trans
      (by nlinarith [hN.aux_le_lem_73 10, mul_pos hN.aux_sym_9855 hN.aux_lt_lem_956])
  have aux_sym_10046 : (4 * (P / s) + 2 * P) * e ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J * e := by
    apply mul_le_mul_of_nonneg_right _ he
    have aux_sym_8407 := hN.aux_le_lem_2126 (i := 10) (j := 11) (by norm_num)
    have aux_sym_6691 : 100 * P ≤ (K.Q : ℝ) ^ 11 * K.lam * K.J := by
      rw [hP]
      have := mul_le_mul_of_nonneg_right aux_sym_8407 (mul_nonneg hN.aux_sym_9855.le hN.aux_lt_lem_956.le)
      linarith
    linarith
  have aux_sym_4544 : P * K.S.aux_sym_79 ≤ K.aux_sym_5656 50 * K.J :=
    calc P * K.S.aux_sym_79 ≤ P * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hN.tr.1 aux_sym_4153
      _ = K.aux_sym_5656 50 * K.J := by
          rw [hP, aux_sym_190.AuxNs2514.aux_eq_lem_12762]
          field_simp
  have aux_sym_6327 : 8 * (K.aux_sym_5656 11 * K.J) * aux_sym_2804 y.aux_sym_2728 ≤ K.aux_sym_5656 10 * K.J * aux_sym_2804 y.aux_sym_2728 := by
    apply mul_le_mul_of_nonneg_right _ hY
    have := mul_le_mul_of_nonneg_right (hN.aux_le_lem_760 (i := 10) (j := 11) (by norm_num)) hN.aux_lt_lem_956.le
    linarith [ha0]
  have aux_sym_6317 : 2 * (K.aux_sym_5656 50 * K.J) + K.J / (K.Q : ℝ) ^ 60 ≤ K.aux_sym_5656 40 * K.J := by
    have f1 : K.J / (K.Q : ℝ) ^ 60 ≤ K.aux_sym_5656 60 * K.J := by
      rw [aux_sym_190.AuxNs2514.aux_eq_lem_12762, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hN.aux_lt_lem_956.le hN.aux_le_lem_6335)
        (hN.aux_lt_lem_883 60).le
    have f2 : K.aux_sym_5656 50 * K.J ≤ K.aux_sym_5656 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.aux_le_lem_9100 (by norm_num)) hN.aux_lt_lem_956.le
    have aux_sym_2616 : K.aux_sym_5656 60 * K.J ≤ K.aux_sym_5656 41 * K.J :=
      mul_le_mul_of_nonneg_right (hN.aux_le_lem_9100 (by norm_num)) hN.aux_lt_lem_956.le
    have aux_sym_9157 : 100 * (K.aux_sym_5656 41 * K.J) ≤ K.aux_sym_5656 40 * K.J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hN.aux_le_lem_760 (by norm_num)) hN.aux_lt_lem_956.le
    have aux_sym_3991 : 0 ≤ K.aux_sym_5656 41 * K.J := mul_nonneg (hN.aux_lt_lem_457 41).le hN.aux_lt_lem_956.le
    linarith
  rw [c2] at main
  linarith [main, s1, c1, aux_sym_10146, aux_sym_10046, aux_sym_4544, aux_sym_6327, aux_sym_6317]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
