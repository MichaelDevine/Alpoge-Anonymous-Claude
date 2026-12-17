import Proofs.General.AuxLemmas1399
import Proofs.General.CardLe14
import Proofs.General.AuxLemmas511

section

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
  have h_step_19722 : K.S.auxDef_200 R.I (g • y) (2 * (aux_sym_2804 y.aux_sym_2728 + e)) e ((K.Q : ℝ) ^ 10 * K.μ + 1) :=
    (aux_sym_6500 K.S R.F).sym R.I g y e (10 * K.π) _ 1 h_step_19881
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
  have main := aux_sym_8940 K.S R.I _ _ _ _ _ _ (aux_sym_7979 K dep τ hN hS R q m hG) ha0 aux_sym_4153 ha' hμ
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

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

section
variable {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n}

private theorem aux_le_lem_1347 (h : K.AuxNs2514) {ℓ N X₀ h_step_54820 : ℝ} (hN : 1 ≤ N) (hℓ : 0 ≤ ℓ)
    (h_step_25557 : ℓ ≤ K.L) (h_step_36059 : 0 ≤ X₀) (h_step_15696 : K.L * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2)
    (h_step_33437 : 0 ≤ h_step_54820) (h_step_45848 : h_step_54820 ≤ N * (K.Q * K.lam)) :
    ℓ * (N * K.aux_sym_5656 50 * X₀ + K.aux_sym_5656 60 * (h_step_54820 + 2 * (N * K.aux_sym_5656 50)) + 1) ≤
      N * ((K.aux_sym_5656 9 - 2 * K.aux_sym_5656 10) * K.lam * K.J) := by
  have aux_sym_5952 := h.aux_lt_lem_956
  have aux_sym_6910 := h.aux_sym_9855
  have hQ := h.aux_lt_lem_1298
  have hL := h.aux_sym_9473
  have aux_sym_6804 : 0 ≤ N := zero_le_one.trans hN
  have hP : 0 ≤ N * (K.lam * K.J) := mul_nonneg aux_sym_6804 (mul_nonneg aux_sym_6910.le aux_sym_5952.le)
  have h_step_22920 : (K.Q : ℝ) ^ 8 * K.aux_sym_5656 50 = K.aux_sym_5656 42 :=
    h.aux_eq_lem_9808 (a := 8) (i := 42) (j := 50) (by norm_num)
  have h_step_43772 : (K.Q : ℝ) ^ 31 * K.aux_sym_5656 73 = K.aux_sym_5656 42 :=
    h.aux_eq_lem_9808 (a := 31) (i := 42) (j := 73) (by norm_num)
  have eL : K.L * K.aux_sym_5656 60 = K.aux_sym_5656 73 * K.J := aux_sym_190.AuxNs2514.aux_eq_lem_15160 60
  have b₁ : ℓ * (N * K.aux_sym_5656 50 * X₀) ≤ K.aux_sym_5656 42 * (N * (K.lam * K.J)) / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 :=
      (mul_le_mul_of_nonneg_right h_step_25557 h_step_36059).trans h_step_15696
    calc ℓ * (N * K.aux_sym_5656 50 * X₀) = (N * K.aux_sym_5656 50) * (ℓ * X₀) := by ring
      _ ≤ (N * K.aux_sym_5656 50) * ((K.Q : ℝ) ^ 8 * K.lam * K.J / 2) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg aux_sym_6804 (h.aux_lt_lem_457 50).le)
      _ = K.aux_sym_5656 42 * (N * (K.lam * K.J)) / 2 := by rw [← h_step_22920]; ring
  have b₂ : ℓ * (K.aux_sym_5656 60 * (h_step_54820 + 2 * (N * K.aux_sym_5656 50))) ≤ K.aux_sym_5656 42 * (N * (K.lam * K.J)) := by
    have h_step_28278 : K.aux_sym_5656 50 ≤ K.lam := (h.aux_le_lem_9100 (Nat.zero_le 50)).trans_eq aux_sym_190.AuxNs2514.aux_eq_lem_16061
    have aux_sym_7472 : h_step_54820 + 2 * (N * K.aux_sym_5656 50) ≤ N * (K.Q * K.lam) + 2 * (N * K.lam) := by
      have := mul_le_mul_of_nonneg_left h_step_28278 aux_sym_6804
      linarith
    have h_step_21208 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have h1 := h.aux_le_lem_2126 (i := 1) (j := 31) (by norm_num)
      rw [pow_one] at h1
      linarith [h.aux_le_lem_5674]
    have h_step_14821 := (h.aux_lt_lem_457 60).le
    have h_step_8553 := (h.aux_lt_lem_457 73).le
    calc ℓ * (K.aux_sym_5656 60 * (h_step_54820 + 2 * (N * K.aux_sym_5656 50)))
        ≤ K.L * (K.aux_sym_5656 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) :=
          mul_le_mul h_step_25557 (mul_le_mul_of_nonneg_left aux_sym_7472 h_step_14821)
            (mul_nonneg h_step_14821 (add_nonneg h_step_33437
              (mul_nonneg zero_le_two (mul_nonneg aux_sym_6804 (h.aux_lt_lem_457 50).le)))) hL.le
      _ = (K.aux_sym_5656 73 * ((K.Q : ℝ) + 2)) * (N * (K.lam * K.J)) := by
          rw [show K.L * (K.aux_sym_5656 60 * (N * (K.Q * K.lam) + 2 * (N * K.lam))) =
            (K.L * K.aux_sym_5656 60) * ((K.Q : ℝ) + 2) * (N * K.lam) by ring, eL]; ring
      _ ≤ (K.aux_sym_5656 73 * (K.Q : ℝ) ^ 31) * (N * (K.lam * K.J)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_21208 h_step_8553) hP
      _ = K.aux_sym_5656 42 * (N * (K.lam * K.J)) := by rw [← h_step_43772]; ring
  have b₃ : ℓ ≤ K.aux_sym_5656 42 * (N * (K.lam * K.J)) := by
    have h_step_3617 : K.L ≤ K.J := div_le_self aux_sym_5952.le (h.aux_le_lem_73 13)
    have h1 : 1 ≤ K.aux_sym_5656 42 * N * K.lam :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.aux_le_lem_8983 (by norm_num)) hN) h.aux_le_lem_6335
    calc ℓ ≤ K.J := h_step_25557.trans h_step_3617
      _ ≤ (K.aux_sym_5656 42 * N * K.lam) * K.J := le_mul_of_one_le_left aux_sym_5952.le h1
      _ = K.aux_sym_5656 42 * (N * (K.lam * K.J)) := by ring
  have hm : 2 * K.aux_sym_5656 10 + 3 * K.aux_sym_5656 42 ≤ K.aux_sym_5656 9 := by
    have c₁ := h.aux_le_lem_760 (i := 9) (j := 10) (by norm_num)
    have c₂ := h.aux_le_lem_760 (i := 41) (j := 42) (by norm_num)
    have c₃ := h.aux_le_lem_9100 (i := 9) (j := 41) (by norm_num)
    linarith [h.aux_lt_lem_457 9, h.aux_lt_lem_457 10, h.aux_lt_lem_457 42]
  have h_step_44034 := mul_le_mul_of_nonneg_right hm hP
  have h_step_18237 : 0 ≤ K.aux_sym_5656 42 * (N * (K.lam * K.J)) := mul_nonneg (h.aux_lt_lem_457 42).le hP
  have hsplit : ℓ * (N * K.aux_sym_5656 50 * X₀ + K.aux_sym_5656 60 * (h_step_54820 + 2 * (N * K.aux_sym_5656 50)) + 1) =
      ℓ * (N * K.aux_sym_5656 50 * X₀) + ℓ * (K.aux_sym_5656 60 * (h_step_54820 + 2 * (N * K.aux_sym_5656 50))) + ℓ := by ring
  have hgoal : N * ((K.aux_sym_5656 9 - 2 * K.aux_sym_5656 10) * K.lam * K.J) =
      K.aux_sym_5656 9 * (N * (K.lam * K.J)) - 2 * (K.aux_sym_5656 10 * (N * (K.lam * K.J))) := by ring
  have h_step_32948 : 2 * (K.aux_sym_5656 10 * (N * (K.lam * K.J))) + 3 * (K.aux_sym_5656 42 * (N * (K.lam * K.J))) ≤
      K.aux_sym_5656 9 * (N * (K.lam * K.J)) := by
    have : (2 * K.aux_sym_5656 10 + 3 * K.aux_sym_5656 42) * (N * (K.lam * K.J)) =
        2 * (K.aux_sym_5656 10 * (N * (K.lam * K.J))) + 3 * (K.aux_sym_5656 42 * (N * (K.lam * K.J))) := by ring
    linarith
  rw [hsplit, hgoal]
  linarith
end

theorem aux_lem_31659 : auxDef_7192 := by
  intro aux_sym_9492 aux_sym_5956 aux_sym_3845 aux_sym_8396 aux_sym_7655 aux_sym_4745 A n ι _ _ K dep τ h hs R q m hg N s t y
    hN hst hy
  have aux_sym_8801 := aux_sym_9492 K dep τ h hs
  have aux_sym_4045 := aux_sym_5956 K dep τ h hs
  have hq : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
  have aux_sym_5417 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg hq
  have h_step_6812 : 0 ≤ (m : ℝ) * Real.log ((q : ℕ) : ℝ) := mul_nonneg (Nat.cast_nonneg _) aux_sym_5417
  have h_step_25557 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hg.hi.trans (by linarith [h.aux_sym_9445.1])
  obtain ⟨a, h_step_48214, h_step_35578, h_step_2669, h_step_48953⟩ :=
    aux_sym_3845 K dep τ h hs N s t ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) hst hg.lo
  have h_step_23164 : K.aux_sym_8586 R.Z (K.aux_sym_6674 (aux_sym_6119 K dep)) a y (N * K.aux_sym_5656 50) 10 (K.Q ^ 10) :=
    aux_sym_8396 K h (aux_sym_363 K dep τ) R.Z a ((N : ℝ≥0) • G.wt dep s t) y _ _ _ R.aux_sym_662.1 aux_sym_8801.aux_sym_11033 aux_sym_8801.kind.2
      h_step_48214 h_step_35578 hy
  have aux_sym_425 : K.S.AuxStruct302 R.Z ((10 : ℕ) * K.π) :=
    ((aux_sym_7655 K h).2 R.Z (aux_decl_53 K dep) R.aux_sym_662 aux_sym_8801.card.1).1 (fun α => (aux_sym_8801.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have h1 := h.aux_le_lem_7539 (i := 10) (j := 59) (by norm_num)
    have h2 := h.aux_le_lem_971 10
    omega
  have dst := (aux_sym_4745 K h R.Z (K.aux_sym_6674 (aux_sym_6119 K dep)) a (aux_decl_275 K dep τ) y R.y₀ (N * K.aux_sym_5656 50) (K.aux_sym_5656 60)
    10 100 (K.Q ^ 10) 1 aux_sym_425 h_step_23164 R.fld_1797 le_rfl (by norm_num) hc).2.1
  have aux_sym_5047 := ((A.aux_sym_68 q).dist_eq_zero_lem_4 y ((m : ℝ≥0) • R.y₀)).1
  rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_sym_10020.eq_of_nnreal_lem_359, NNReal.coe_natCast] at aux_sym_5047
  have hb : Real.log ((q : ℕ) : ℝ) * ((m : ℝ) * aux_sym_6129 y.aux_sym_2728 R.y₀.aux_sym_2728) ≤
      Real.log ((q : ℕ) : ℝ) * (A.aux_sym_68 q).b y (R.aux_sym_283 q m) :=
    mul_le_mul_of_nonneg_left aux_sym_5047 aux_sym_5417
  have h_step_36059 : 0 ≤ aux_sym_1573 K.S (aux_decl_275 K dep τ) 0 := by unfold aux_sym_1573; exact Real.sqrt_nonneg _
  have h_step_33437 : 0 ≤ aux_sym_1573 K.S a 0 := by unfold aux_sym_1573; exact Real.sqrt_nonneg _
  have hI : (m : ℝ) * Real.log ((q : ℕ) : ℝ) * (aux_decl_973 K.S (fun x => (a x : ℝ))
      (fun x => (aux_decl_275 K dep τ x : ℝ)) - (N * K.aux_sym_5656 50 * aux_sym_1573 K.S (aux_decl_275 K dep τ) 0 +
        K.aux_sym_5656 60 * (aux_sym_1573 K.S a 0 + 2 * (N * K.aux_sym_5656 50)) + 1)) ≤
      (m : ℝ) * Real.log ((q : ℕ) : ℝ) * aux_sym_6129 y.aux_sym_2728 R.y₀.aux_sym_2728 :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 dst).1]) h_step_6812
  have h_step_1806 := aux_le_lem_1347 h (N := N) (Nat.one_le_cast.2 hN) h_step_6812 h_step_25557 h_step_36059 aux_sym_4045.all h_step_33437 h_step_2669
  linarith [h_step_48953, hI, hb, h_step_1806]

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387 AuxNs163)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

private theorem aux_lem_1750 {σ : Type} [Finite σ] (Z : σ → auxDef_263) (aux_sym_5944 : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (aux_sym_1256.Loc.aux_decl_151 aux_sym_5944).comp f

private theorem aux_eq_lem_16069 {σ τ : Type} (g : aux_sym_4202) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → auxDef_263) :
    auxDef_1178 g (aux_sym_387 φ Z) = aux_sym_387 φ (auxDef_1178 g Z) :=
  rfl

theorem aux_lem_9562 : auxDef_343 := by
  intro h_step_45265 h_step_14868 h_step_25942 h_step_4834 A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, h_step_23605, -, -, -, -, h_step_54579, hComp, -, -, -, -, -, -, -, -, -, -, -, -, h_step_34248,
    h_step_47995, -, -, -, -, -⟩ := aux_sym_5167.E.aux_lem_24737
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨aux_sym_8722, h_step_37022, h_step_30822⟩, h_step_16045, -⟩ := h_step_4834 K dep τ hN hS R q m hG
  have h_step_18731 := h_step_45265 K dep τ hN hS
  have aux_sym_9614 := h_step_14868 K dep τ hN hS
  have aux_sym_5944 : ∀ α, Loc (R.Z α) := R.aux_sym_662.1
  have hπ := hN.aux_sym_10912.1
  have h_step_7988 : AuxNs163 (fun β : aux_sym_788 dep => (Sum.inr (β, false) : aux_sym_6119 K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have h_step_15592 : ∀ (β : aux_sym_788 dep) (I : K.C), |((y (G.aux_sym_788.aux_sym_73 β) I : ℤ) : ℝ)| *
      Real.exp (aux_decl_53 K dep (.inr (β, true)) + 2 * K.x * K.r + K.aux_sym_10236) ≤
        Real.exp (aux_decl_53 K dep (.inr (β, false))) := by
    intro β I
    simp only [aux_decl_53]
    calc |((y (G.aux_sym_788.aux_sym_73 β) I : ℤ) : ℝ)| * Real.exp (K.aux_sym_10236 + 2 * K.x * K.r + K.aux_sym_10236)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.aux_sym_10236 + 2 * K.x * K.r + K.aux_sym_10236) :=
          mul_le_mul_of_nonneg_right (hy _ _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.aux_sym_10236 + 2 * K.x * K.r) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.aux_sym_1296 := Real.exp_le_exp.2 (by linarith [hN.aux_sym_9445.1, hN.aux_sym_9445.2.2.2.1])
  obtain ⟨aux_sym_3884, h_step_46954⟩ := ((h_step_25942 K hN).2 R.Z (aux_decl_53 K dep) R.aux_sym_662 h_step_18731.card.1).2.2
    (fun β : aux_sym_788 dep => (Sum.inr (β, false) : aux_sym_6119 K dep)) (fun β => .inr (β, true))
    (fun β => y (G.aux_sym_788.aux_sym_73 β)) h_step_7988 h_step_15592
  have hW : aux_sym_10349 (auxDef_1178 aux_sym_3884 R.Z) (aux_sym_387 (auxDef_13614 K dep y) R.Z) (K.π / 4) := h_step_46954
  have h_step_1476 : aux_sym_10349 (auxDef_1178 aux_sym_3884 (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : aux_sym_404 K dep × K.C) (ω : aux_sym_1797) => aux_sym_387 (auxDef_13614 K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    h_step_23605 _ _ _ hW fun (x : aux_sym_404 K dep × K.C) v => v (.inl x.1, x.2)
  have h_step_46409 : (fun (x : aux_sym_404 K dep × K.C) (ω : aux_sym_1797) => aux_sym_387 (auxDef_13614 K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact aux_sym_9614.fld_2439 y _ x.1 x.2
  rw [h_step_46409] at h_step_1476
  have h_step_2235 : dist (aux_sym_3884 • R.aux_sym_283 q m) (R.aux_sym_283 q m) ≤ m * (3 * K.aux_sym_5656 60) :=
    h_step_16045 aux_sym_3884 (le_trans h_step_1476 (by linarith))
  refine ⟨aux_sym_8722⁻¹ * aux_sym_3884 * aux_sym_8722, ?_, ?_⟩
  ·
    have hdist : dist ((aux_sym_8722⁻¹ * aux_sym_3884 * aux_sym_8722) • R.aux_sym_283 q m) (R.aux_sym_283 q m) ≤
        2 * dist (aux_sym_8722 • R.aux_sym_283 q m) (R.aux_sym_283 q m) + dist (aux_sym_3884 • R.aux_sym_283 q m) (R.aux_sym_283 q m) := by
      calc dist ((aux_sym_8722⁻¹ * aux_sym_3884 * aux_sym_8722) • R.aux_sym_283 q m) (R.aux_sym_283 q m)
          = dist (aux_sym_3884 • aux_sym_8722 • R.aux_sym_283 q m) (aux_sym_8722 • R.aux_sym_283 q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul aux_sym_8722, smul_inv_smul]
        _ ≤ dist (aux_sym_3884 • aux_sym_8722 • R.aux_sym_283 q m) (aux_sym_3884 • R.aux_sym_283 q m) + dist (aux_sym_3884 • R.aux_sym_283 q m) (R.aux_sym_283 q m) +
            dist (R.aux_sym_283 q m) (aux_sym_8722 • R.aux_sym_283 q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (aux_sym_8722 • R.aux_sym_283 q m) (R.aux_sym_283 q m) + dist (aux_sym_3884 • R.aux_sym_283 q m) (R.aux_sym_283 q m) := by
            rw [_root_.dist_smul, dist_comm (R.aux_sym_283 q m)]; ring
    have aux_sym_5417 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have h_step_23570 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.aux_sym_9445.1])
    have aux_sym_5952 := hN.aux_lt_lem_956
    have h_step_19138 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.aux_sym_5656 11 * K.J := by
      have h1 : K.L * K.aux_sym_5656 0 = K.aux_sym_5656 13 * K.J := aux_sym_190.AuxNs2514.aux_eq_lem_15160 0
      have h2 : (K.Q : ℝ) ^ 2 * K.aux_sym_5656 13 = K.aux_sym_5656 11 := hN.aux_eq_lem_9808 rfl
      rw [aux_sym_190.AuxNs2514.aux_eq_lem_16061] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.aux_sym_5656 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have h_step_43772 : K.L * K.aux_sym_5656 60 = K.aux_sym_5656 73 * K.J := aux_sym_190.AuxNs2514.aux_eq_lem_15160 60
    have h_step_8553 : K.aux_sym_5656 73 ≤ K.aux_sym_5656 11 := hN.aux_le_lem_9100 (by norm_num)
    have h_step_11541 : 100 * K.aux_sym_5656 11 ≤ K.aux_sym_5656 10 := hN.aux_le_lem_760 (by norm_num)
    have h_step_48702 := hN.aux_lt_lem_457 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.aux_sym_5656 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.aux_lt_lem_1298.le 2) hN.aux_sym_9855.le))
        (mul_nonneg (by norm_num) (hN.aux_lt_lem_457 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((aux_sym_8722⁻¹ * aux_sym_3884 * aux_sym_8722) • R.aux_sym_283 q m) (R.aux_sym_283 q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.aux_sym_5656 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) aux_sym_5417
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.aux_sym_5656 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.aux_sym_5656 60) := mul_le_mul_of_nonneg_right h_step_23570 hB
      _ = (4 * K.aux_sym_5656 11 + 3 * K.aux_sym_5656 73) * K.J := by
          linear_combination 4 * h_step_19138 + 3 * h_step_43772
      _ ≤ K.aux_sym_5656 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) aux_sym_5952.le
  ·
    have aux_sym_10280 : aux_sym_10349 (auxDef_1178 aux_sym_8722 R.F) (fun (x : AuxStruct196 dep × K.C) (ω : aux_sym_1797) =>
        aux_sym_805 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (aux_sym_363 K dep τ x.1, x.2))
        (K.π / 4) :=
      h_step_23605 _ _ _ h_step_37022 fun (x : AuxStruct196 dep × K.C) v => v (aux_sym_363 K dep τ x.1, x.2)
    have h_step_1337 : ∀ x, Loc (auxDef_1178 aux_sym_8722 R.F x) := fun x => (aux_sym_5944 _).aux_decl_574 aux_sym_8722
    have h_step_55310 : ∀ x : AuxStruct196 dep × K.C, Loc (fun ω : aux_sym_1797 =>
        aux_sym_805 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (aux_sym_363 K dep τ x.1, x.2)) :=
      fun x => aux_lem_1750 R.Z aux_sym_5944 fun v =>
        aux_sym_805 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) v (aux_sym_363 K dep τ x.1, x.2)
    have E2 := h_step_54579 _ _ _ aux_sym_3884 h_step_1337 h_step_55310 aux_sym_10280
    have aux_sym_6929 : aux_sym_10349 (auxDef_1178 aux_sym_3884 (fun (x : AuxStruct196 dep × K.C) (ω : aux_sym_1797) =>
          aux_sym_805 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (aux_sym_363 K dep τ x.1, x.2)))
        (fun (x : AuxStruct196 dep × K.C) (ω : aux_sym_1797) =>
          aux_sym_805 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) (auxDef_13614 K dep y fun α => R.Z α ω)
            (aux_sym_363 K dep τ x.1, x.2)) (K.π / 4) :=
      h_step_23605 _ _ _ hW fun (x : AuxStruct196 dep × K.C) v =>
        aux_sym_805 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) v (aux_sym_363 K dep τ x.1, x.2)
    have aux_sym_3065 : (fun (x : AuxStruct196 dep × K.C) (ω : aux_sym_1797) =>
          aux_sym_805 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) (auxDef_13614 K dep y fun α => R.Z α ω)
            (aux_sym_363 K dep τ x.1, x.2)) =
        aux_sym_387 (auxDef_1630 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * aux_sym_74 K τ l))
          (fun (x : AuxStruct196 dep × K.C) (ω : aux_sym_1797) =>
            aux_sym_805 (aux_sym_3809 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (aux_sym_363 K dep τ x.1, x.2)) := by
      funext x ω
      have h := congrFun (aux_sym_9614.fld_1804 (((q : ℕ) : ℤ) ^ m) y fun α => R.Z α ω) x
      simp only [pow_mul]
      exact h
    rw [aux_sym_3065] at aux_sym_6929
    have E6 := h_step_23605 _ _ _ (h_step_34248 _ _ _ aux_sym_10280) fun (x : AuxStruct196 dep × K.C) v =>
      auxDef_1630 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * aux_sym_74 K τ l)) v x
    have T : aux_sym_10349 (auxDef_1178 aux_sym_3884 (auxDef_1178 aux_sym_8722 R.F))
        (aux_sym_387 (auxDef_1630 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * aux_sym_74 K τ l)) (auxDef_1178 aux_sym_8722 R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      h_step_47995 _ _ _ _ _ (h_step_47995 _ _ _ _ _ E2 aux_sym_6929) E6
    have h_step_14732 : ∀ x, Loc (auxDef_1178 aux_sym_3884 (auxDef_1178 aux_sym_8722 R.F) x) := fun x => ((aux_sym_5944 _).aux_decl_574 aux_sym_8722).aux_decl_574 aux_sym_3884
    have h_step_45424 : ∀ x, Loc (aux_sym_387 (auxDef_1630 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * aux_sym_74 K τ l))
        (auxDef_1178 aux_sym_8722 R.F) x) := fun x =>
      aux_lem_1750 (auxDef_1178 aux_sym_8722 R.F) h_step_1337 fun v =>
        auxDef_1630 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * aux_sym_74 K τ l)) v x
    have E7 := h_step_54579 _ _ _ aux_sym_8722⁻¹ h_step_14732 h_step_45424 T
    have hInv : auxDef_1178 aux_sym_8722⁻¹ (auxDef_1178 aux_sym_8722 R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : auxDef_1178 (aux_sym_8722⁻¹ * aux_sym_3884 * aux_sym_8722) R.F = auxDef_1178 aux_sym_8722⁻¹ (auxDef_1178 aux_sym_3884 (auxDef_1178 aux_sym_8722 R.F)) := by
      rw [hComp, hComp]
    rw [aux_eq_lem_16069, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388

end

end
