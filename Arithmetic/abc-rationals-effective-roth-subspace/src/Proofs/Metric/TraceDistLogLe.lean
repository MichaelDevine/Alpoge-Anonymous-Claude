import Proofs.Metric.DistLogNnrealLe11
import Proofs.Measure.MeasureZmodExp3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

namespace AuxNs2605
variable {R : aux_sym_4113 K dep τ} {q : Nat.Primes} {m : ℕ}

private theorem log_le_lem_841 (Q : ℕ) : Q ^ 19 ≤ 2 ^ (19 * (Nat.log 2 Q + 1)) := by
  rw [pow_mul']
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two Q).le 19

private theorem log_le_lem_625 {Q : ℕ} (hQ : 16 ≤ Q) :
    2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 ≤ Q ^ 50 := by
  have h₁ : 2 ^ (Nat.log 2 Q + 1) ≤ 2 * Q := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h₂ : 2 ^ 39 ≤ Q ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left hQ 12)
  calc 2 ^ (2 * (19 * (Nat.log 2 Q + 1))) * 2 = (2 ^ (Nat.log 2 Q + 1)) ^ 38 * 2 := by
        rw [← pow_mul]; ring_nf
    _ ≤ (2 * Q) ^ 38 * 2 := by gcongr
    _ = 2 ^ 39 * Q ^ 38 := by ring
    _ ≤ Q ^ 12 * Q ^ 38 := by gcongr
    _ = Q ^ 50 := by ring

theorem aux_lem_8162 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (hg : AuxNs2605 R q m) :
    auxDef_5690 K q (R.aux_decl_422 q m) R.aux_sym_288 := by
  intro y e hy he h_step_17052
  set Λ := R.aux_decl_422 q m
  obtain ⟨g, hoff, hdist⟩ := hg.aux_lem_3838 h hs
  obtain ⟨-, -, -, -, aux_sym_8940, -, -, aux_sym_4332, -⟩ := AuxNs114.aux_lem_27620 aux_lem_26229
      aux_lem_15950 AuxNs6801.aux_lem_16667
  have hsym : AuxNs114.distFinsetDef_4 K.level R.I (g • y) e ((K.Q : ℝ) ^ 10 * K.μ + 1) := by
    simpa using aux_sym_4332 K.level R.I R.aux_sym_288 g⁻¹ y e _ _ 1 h_step_17052
      (aux_lem_27305 h hs R q m g hoff)
  have hgy := hy.smul h g
  have hnorm : aux_sym_2804 (g • y).aux_sym_2728 = aux_sym_2804 y.aux_sym_2728 := AuxNs3387.aux_eq_lem_16174 g hy.1
  have hY : 0 ≤ aux_sym_2804 y.aux_sym_2728 := aux_sym_6881 _
  have hQ : 16 ≤ K.Q := le_trans (by norm_num) h.fld_374
  have hk₁ := log_le_lem_841 K.Q
  have hk₂ := log_le_lem_625 hQ
  have hk₃ : 2 * (19 * (Nat.log 2 K.Q + 1)) ≤ 38 * K.Q := by
    have := Nat.log_lt_self 2 (show K.Q ≠ 0 by omega)
    omega
  generalize 19 * (Nat.log 2 K.Q + 1) = k at hk₁ hk₂ hk₃
  have h_step_5959 : (K.Q : ℝ) ^ 19 ≤ 2 ^ k := by exact_mod_cast hk₁
  have h_step_41852 : (2 : ℝ) ^ (2 * k) * 2 ≤ (K.Q : ℝ) ^ 50 := by exact_mod_cast hk₂
  have h_step_44655 : ((2 * k : ℕ) : ℝ) ≤ 38 * K.Q := by exact_mod_cast hk₃
  have h_step_54948 : √2 ^ (2 * k) = 2 ^ k := by rw [pow_mul, Real.sq_sqrt zero_le_two]
  have h_step_51115 : 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.level.aux_sym_1745 :=
    calc 2 ^ (2 * k) * (K.Q ^ 10 * K.ρ) ≤ K.Q ^ 50 * (K.Q ^ 10 * K.ρ) :=
        Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ two_pos).trans hk₂)
      _ = K.Q ^ 60 * K.ρ := by ring
      _ ≤ K.level.aux_sym_1745 := h.low.1
  have hD := h.aux_lt_lem_780
  have hρ : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.aux_le_lem_9556
  have hX : (1 : ℝ) ≤ (K.Q : ℝ) ^ 10 * K.ρ :=
    one_le_mul_of_one_le_of_one_le (h.aux_le_lem_4665 10) hρ
  have hc : 2 * K.level.aux_sym_9884 * (K.level.aux_sym_1745 : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 10 * K.ρ *
      K.D₀ :=
    calc _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.aux_sym_2476
      _ ≤ K.J := div_le_self h.aux_lt_lem_956.le (h.aux_le_lem_4665 60)
      _ ≤ K.D₀ := h.low.2.2.1
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := le_mul_of_one_le_left hD.le hX
  have h_step_48837 : (2 : ℝ) ^ (2 * k) * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀ +
      2 * K.level.aux_sym_9884 * (K.level.aux_sym_1745 : ℝ) ^ 2) ≤ K.level.aux_sym_8016 :=
    calc _ ≤ (2 : ℝ) ^ (2 * k) * (2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀)) := by gcongr; linarith
      _ = (2 : ℝ) ^ (2 * k) * 2 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by ring
      _ ≤ (K.Q : ℝ) ^ 50 * ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) := by gcongr
      _ = (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ := by ring
      _ ≤ K.level.aux_sym_8016 := h.low.2.1
  have hcard : (K.Q : ℝ) ^ 10 * K.μ + 1 + 2 * ((2 * k : ℕ) : ℝ) * K.level.auxDef_1307 <
      K.level.aux_sym_5528.card := by
    apply h.card_lt_lem_20
    have e₁ := h.aux_le_lem_5181 (i := 1) (j := 10) (by norm_num)
    have e₂ := h.aux_le_lem_5181 (i := 10) (j := 60) (by norm_num)
    have e₃ : 2 * ((2 * k : ℕ) : ℝ) * K.level.auxDef_1307 ≤ 2 * (38 * K.Q) * K.μ := by
      gcongr
      exacts [h.aux_sym_5341.1, h.aux_sym_5341.2.1]
    rw [pow_one] at e₁
    nlinarith [h.aux_le_lem_4665 10, h.aux_le_lem_3133, h.aux_lt_lem_1298]
  have ha : 0 ≤ (K.Q : ℝ) ^ 8 * K.auxDef_482 * K.J := by
    have := h.aux_lt_lem_508; have := h.aux_lt_lem_956; positivity
  have ha' : 0 ≤ K.auxDef_10380 60 * K.J := mul_nonneg (h.aux_lt_lem_1327 60).le h.aux_lt_lem_956.le
  have main := aux_sym_8940 K.level R.I _ _ _ _ (hg.AuxNs336 h hs) ha ha'
    (div_nonneg h.aux_lt_lem_956.le (h.aux_lt_lem_170 60).le) h.aux_sym_5341.1 (2 * k) (g • y) _ _ e _
    hgy.1 hgy.2.1 hgy.2.2 h_step_51115 h_step_48837 hsym he hcard
  rw [h_step_54948, hnorm] at main
  have hvol : (A.pl q).aux_sym_10069 Λ = 0 := ((A.pl q).dist_nnreal_eq_zero_lem ((m : ℝ≥0) • R.y₀) 0).2.1
  have h_step_39881 : (A.pl q).aux_sym_10069 (g • Λ) = 0 := (A.aux_eq_lem_12039 q g _).1.trans hvol
  have hinv : AuxNs4466.logDef_98 d q (g • Λ) (g • y) = AuxNs4466.logDef_98 d q Λ y :=
    (AuxNs4466.aux_lem_18608 A d q g Λ).2.2.1 y hy.1
  have hlip := (abs_le.1 ((AuxNs4466.aux_lem_31082 A d q _ _ h_step_39881 hvol).2.1 (g • y))).1
  rw [hinv, hnorm] at hlip
  have aux_sym_4717 : Real.log (q : ℕ) * (aux_sym_2804 y.aux_sym_2728 * dist (g • Λ) Λ) ≤
      2 * K.auxDef_10380 11 * K.J * aux_sym_2804 y.aux_sym_2728 :=
    calc _ ≤ Real.log (q : ℕ) * (aux_sym_2804 y.aux_sym_2728 * (m * (2 * (K.Q : ℝ) ^ 2 * K.auxDef_482))) := by
          gcongr
      _ = (m * Real.log (q : ℕ)) * (2 * (K.Q : ℝ) ^ 2 * K.auxDef_482) * aux_sym_2804 y.aux_sym_2728 := by ring
      _ ≤ K.auxDef_12364 * (2 * (K.Q : ℝ) ^ 2 * K.auxDef_482) * aux_sym_2804 y.aux_sym_2728 := by
          have := h.aux_lt_lem_508
          gcongr
          linarith [hg.hi, h.aux_sym_2227.1]
      _ = 2 * K.auxDef_10380 11 * K.J * aux_sym_2804 y.aux_sym_2728 := by
          have h₁ := K.aux_eq_lem_12789 0
          rw [zero_add, K.aux_eq_lem_5984] at h₁
          rw [← h.aux_eq_lem_4604 (a := 2) (i := 11) (j := 13) rfl]
          linear_combination (2 * (K.Q : ℝ) ^ 2 * aux_sym_2804 y.aux_sym_2728) * h₁
  have aux_sym_5952 := h.aux_lt_lem_956
  have hE : ∀ {i j : ℕ}, i ≤ j → K.auxDef_10380 j * K.J ≤ K.auxDef_10380 i * K.J :=
    fun hij => mul_le_mul_of_nonneg_right (h.aux_le_lem_2386 hij) aux_sym_5952.le
  have h_step_42058 : ∀ {i j : ℕ}, i < j → 100 * (K.auxDef_10380 j * K.J) ≤ K.auxDef_10380 i * K.J :=
    fun hij => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.aux_le_lem_731 hij) aux_sym_5952.le
  have c₀ : (K.Q : ℝ) ^ 8 * K.auxDef_482 * K.J / 2 ^ k ≤ K.auxDef_10380 11 * K.J :=
    calc _ ≤ (K.Q : ℝ) ^ 8 * K.auxDef_482 * K.J / (K.Q : ℝ) ^ 19 :=
          div_le_div_of_nonneg_left ha (h.aux_lt_lem_170 19) h_step_5959
      _ = K.auxDef_10380 11 * K.J := by
          have := h.aux_lt_lem_1298.ne'
          rw [K.aux_eq_lem_1283]
          field_simp
  have c₁ : ((K.Q : ℝ) ^ 8 * K.auxDef_482 * K.J / 2 ^ k + 2 * (K.auxDef_10380 60 * K.J) +
      2 * K.auxDef_10380 11 * K.J) * aux_sym_2804 y.aux_sym_2728 ≤ K.auxDef_10380 10 * K.J * aux_sym_2804 y.aux_sym_2728 := by
    gcongr
    linarith [hE (i := 11) (j := 60) (by norm_num), h_step_42058 (i := 10) (j := 11) (by norm_num),
      mul_pos (h.aux_lt_lem_1327 11) aux_sym_5952]
  have hB : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.auxDef_482 * K.J +
      2 * (K.auxDef_10380 60 * K.J)) ≤ (K.Q : ℝ) ^ 11 * K.auxDef_482 * K.J := by
    have hP : 0 < K.auxDef_482 * K.J := mul_pos h.aux_lt_lem_508 aux_sym_5952
    have b₁ : K.auxDef_10380 60 * K.J ≤ (K.Q : ℝ) ^ 8 * K.auxDef_482 * K.J := by
      have := hE (Nat.zero_le 60)
      rw [K.aux_eq_lem_5984] at this
      exact (this.trans (le_mul_of_one_le_left hP.le (h.aux_le_lem_4665 8))).trans_eq (by ring)
    have b₂ := h.aux_le_lem_5181 (i := 9) (j := 10) (by norm_num)
    have b₃ := h.aux_le_lem_5181 (i := 10) (j := 11) (by norm_num)
    calc _ ≤ (152 * K.Q) * (3 * ((K.Q : ℝ) ^ 8 * K.auxDef_482 * K.J)) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
      _ = 456 * (K.Q : ℝ) ^ 9 * (K.auxDef_482 * K.J) := by ring
      _ ≤ (K.Q : ℝ) ^ 11 * (K.auxDef_482 * K.J) := by
          gcongr
          linarith [h.aux_lt_lem_170 9]
      _ = (K.Q : ℝ) ^ 11 * K.auxDef_482 * K.J := by ring
  have c₂ : 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.auxDef_482 * K.J +
      2 * (K.auxDef_10380 60 * K.J)) * K.level.auxDef_9810 ≤ K.auxDef_10380 49 * K.J :=
    calc _ ≤ 4 * ((2 * k : ℕ) : ℝ) * ((K.Q : ℝ) ^ 8 * K.auxDef_482 * K.J +
          2 * (K.auxDef_10380 60 * K.J)) * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left h.trace.1 (mul_nonneg (by positivity) (by linarith))
      _ ≤ (K.Q : ℝ) ^ 11 * K.auxDef_482 * K.J * (1 / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
      _ = K.auxDef_10380 49 * K.J := by
          have := h.aux_lt_lem_1298.ne'
          rw [K.aux_eq_lem_1283]
          field_simp
  have c₃ : K.auxDef_10380 49 * K.J + K.J / (K.Q : ℝ) ^ 60 ≤ K.auxDef_10380 40 * K.J := by
    have f : K.J / (K.Q : ℝ) ^ 60 ≤ K.auxDef_10380 60 * K.J := by
      rw [K.aux_eq_lem_1283, div_mul_eq_mul_div]
      gcongr
      exact le_mul_of_one_le_left aux_sym_5952.le h.aux_le_lem_4513
    linarith [hE (i := 41) (j := 49) (by norm_num), hE (i := 41) (j := 60) (by norm_num),
      h_step_42058 (i := 40) (j := 41) (by norm_num), mul_pos (h.aux_lt_lem_1327 41) aux_sym_5952]
  linarith [mul_le_mul_of_nonneg_right hB he]

end AuxNs2605

end aux_sym_4781.AuxStruct286
