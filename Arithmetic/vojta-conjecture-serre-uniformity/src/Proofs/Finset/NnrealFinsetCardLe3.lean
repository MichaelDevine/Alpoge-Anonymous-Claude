import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124

theorem sum_le_of_nnreal_lem_12 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    AuxNs1028.aux_sym_127 n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold AuxNs1028.aux_sym_127
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

theorem aux_sym_505 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) : 0 ≤ AuxNs1028.aux_sym_127 n κ a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (a j).2 (by positivity)) hκ

theorem aux_sym_190.sum_le_of_nnreal_lem_9 {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (K : aux_sym_190 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) {B : ℝ} (hz : ∀ α, 0 ≤ z α ∧ z α ≤ B) :
    0 ≤ K.aux_decl_372 z a ∧ K.aux_decl_372 z a ≤ B * (n * K.S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := K.S.fld_2906
  unfold aux_sym_190.aux_decl_372
  refine ⟨Finset.sum_nonneg fun α _ => mul_nonneg (aux_sym_505 hκ _) (hz α).1, ?_⟩
  calc ∑ α, AuxNs1028.aux_sym_127 n K.S.κ (fun j => a (α, j)) * z α
      ≤ ∑ α, (n * K.S.κ * ∑ j, (a (α, j) : ℝ)) * B :=
        Finset.sum_le_sum fun α _ => mul_le_mul (sum_le_of_nnreal_lem_12 hκ _) (hz α).2 (hz α).1
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hκ) (Finset.sum_nonneg fun j _ => (a (α, j)).2))
    _ = B * (n * K.S.κ) * ∑ α, ∑ j, (a (α, j) : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by ring
    _ = B * (n * K.S.κ) * ∑ x, (a x : ℝ) := by rw [Fintype.sum_prod_type]

theorem aux_lem_29996 : auxDef_7072 := by
  intro aux_sym_8572 h_step_55255 h_step_208 A d n S b C J t Q hpre
  have hN : (auxDef_14240 S b J t Q).AuxNs2514 := h_step_208 S b C J t Q hpre
  obtain ⟨h_step_42167, -, hlt, aux_sym_8993, -⟩ := h_step_55255 S b C J t Q hpre
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h_step_30786, _⟩ := aux_sym_8572.rep
  obtain ⟨_, h_step_55487⟩ := aux_sym_8572.aux_sym_8335
  intro σ _ _ Z z a hz hcard hsum
  have hQ : (1 : ℝ) ≤ Q := hN.aux_le_lem_5674
  have h_step_18664 : (0 : ℝ) < Q := hN.aux_lt_lem_1298
  have h_step_53021 : ∀ i : ℕ, (0 : ℝ) < (Q : ℝ) ^ i := hN.aux_lt_lem_883
  have aux_sym_3753 : ∀ i : ℕ, (1 : ℝ) ≤ (Q : ℝ) ^ i := hN.aux_le_lem_73
  have h_step_49394 : ∀ {i j : ℕ}, i ≤ j → (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hN.aux_le_lem_42
  have h_step_5564 : ∀ {i j : ℕ}, i < j → 100 * (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hN.aux_le_lem_2126
  have h_step_53527 : ∀ {x : ℝ}, 0 ≤ x → ∀ {i j : ℕ}, i < j → 100 * (x / (Q : ℝ) ^ j) ≤ x / (Q : ℝ) ^ i :=
    fun hx _ _ hij => hN.aux_le_lem_17 hx hij
  have h_step_32492 : ∀ (x : ℝ) {a i j : ℕ}, j = i + a → (Q : ℝ) ^ a * (x / (Q : ℝ) ^ j) = x / (Q : ℝ) ^ i :=
    fun x _ _ _ e => hN.aux_lem_21413 x e
  have ht : (Q : ℝ) ^ 200 ≤ t := hpre.fld_360
  have aux_sym_799 : (1 : ℝ) ≤ t := by linarith
  have h_step_12154 : (0 : ℝ) < t := by linarith
  have hJ1 : (1 : ℝ) ≤ J := hN.aux_le_lem_4201
  have h_step_15765 : (0 : ℝ) < J := by linarith
  have h_step_14704 : (0 : ℝ) ≤ (S.lam : ℝ) := S.lam.2
  set L : ℝ := (S.lam : ℝ) with h_step_47527
  set s : ℝ := ∑ x, (a x : ℝ) with h_step_2211
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have h_step_1917 : s ≤ (Q : ℝ) ^ 28 := hsum
  have h_step_40429 : ∀ i ≤ 200, (Q : ℝ) ^ i ≤ t := fun i hi => (h_step_49394 hi).trans ht
  have h_step_31557 : (Fintype.card σ : ℝ) ≤ (Q : ℝ) ^ 15 := by exact_mod_cast hcard
  have aux_sym_7077 : (Fintype.card σ : ℝ) * n ≤ t ^ 7 := by
    calc (Fintype.card σ : ℝ) * n ≤ (Q : ℝ) ^ 15 * Q :=
          mul_le_mul h_step_31557 hN.aux_le_lem_7795 (Nat.cast_nonneg n) (h_step_53021 15).le
      _ = (Q : ℝ) ^ 16 := by ring
      _ ≤ t := h_step_40429 16 (by norm_num)
      _ ≤ t ^ 7 := le_self_pow₀ aux_sym_799 (by norm_num)
  have hst : s ≤ t ^ 3 := h_step_1917.trans ((h_step_40429 28 (by norm_num)).trans (le_self_pow₀ aux_sym_799 (by norm_num)))
  obtain ⟨y, aux_sym_7634, h_step_23094, -, hD, h_step_10557⟩ :=
    h_step_55487 S b C J t Z z 0 a hpre.num hpre.aux_sym_7269 hz (Real.rpow_nonneg h_step_15765.le _) aux_sym_7077 hst
  have h_step_1806 : L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L / (Q : ℝ) ^ 60 := by
    have h1 : 4 * s / t ^ 3 ≤ 4 * (Q : ℝ) ^ 28 / t :=
      div_le_div₀ (by positivity) (by linarith) h_step_12154 (le_self_pow₀ aux_sym_799 (by norm_num))
    have h2 : (1 + s) / t ^ 4 ≤ 2 * (Q : ℝ) ^ 28 / t :=
      div_le_div₀ (by positivity) (by linarith [aux_sym_3753 28]) h_step_12154 (le_self_pow₀ aux_sym_799 (by norm_num))
    have h3 : 6 * (Q : ℝ) ^ 28 / t ≤ 6 * (Q : ℝ) ^ 28 / (Q : ℝ) ^ 200 :=
      div_le_div_of_nonneg_left (by positivity) (h_step_53021 200) ht
    have h4 : 6 * (Q : ℝ) ^ 28 / (Q : ℝ) ^ 200 ≤ 1 / (Q : ℝ) ^ 60 := by
      rw [div_le_div_iff₀ (h_step_53021 200) (h_step_53021 60)]
      calc 6 * (Q : ℝ) ^ 28 * (Q : ℝ) ^ 60 = 6 * (Q : ℝ) ^ 88 := by ring
        _ ≤ 100 * (Q : ℝ) ^ 88 := by linarith [h_step_53021 88]
        _ ≤ (Q : ℝ) ^ 200 := h_step_5564 (by norm_num)
        _ = 1 * (Q : ℝ) ^ 200 := (one_mul _).symm
    calc L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L * (1 / (Q : ℝ) ^ 60) := by
          refine mul_le_mul_of_nonneg_left ?_ h_step_14704
          have : 4 * (Q : ℝ) ^ 28 / t + 2 * (Q : ℝ) ^ 28 / t = 6 * (Q : ℝ) ^ 28 / t := by ring
          linarith
      _ = L / (Q : ℝ) ^ 60 := by ring
  have h_step_25180 : (100 : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) := by
    have h1 : (4000 : ℝ) ≤ J ^ (1 / 10 : ℝ) :=
      h_step_42167.trans ((le_self_pow₀ aux_sym_799 (by omega : b + 30 ≠ 0)).trans aux_sym_8993)
    have h2 : J ^ (1 / 10 : ℝ) ≤ J ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h3 : J ^ (-1 / 3 : ℝ) = J ^ (1 / 6 : ℝ) * J ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add h_step_15765]; norm_num
    rw [h3]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h_step_15765.le _)
  have h_step_31160 : ∀ α, 0 ≤ z α ∧ z α ≤ 2 * J := fun α =>
    ⟨S.fld_812 _ (hz α).1, (hpre.num.sizes _ (hz α).1).2⟩
  obtain ⟨hg0, hg⟩ := (auxDef_14240 S b J t Q).sum_le_of_nnreal_lem_9 z a h_step_31160
  set X : ℝ := L ^ 2 * J with h_step_47152
  have h_step_54353 : 0 ≤ X := by positivity
  have h_step_40088 : (auxDef_14240 S b J t Q).aux_decl_372 z a ≤ (Q : ℝ) ^ 29 * X := by
    have hnk : n * S.κ ≤ 2 / 5 * Q * L ^ 2 := hN.aux_le_lem_1047
    calc (auxDef_14240 S b J t Q).aux_decl_372 z a ≤ 2 * J * (n * S.κ) * s := hg
      _ ≤ 2 * J * (2 / 5 * Q * L ^ 2) * (Q : ℝ) ^ 28 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnk (by positivity)) h_step_1917 hs0 (by positivity)
      _ = 4 / 5 * ((Q : ℝ) ^ 29 * X) := by rw [h_step_47152]; ring
      _ ≤ (Q : ℝ) ^ 29 * X := by linarith [mul_nonneg (h_step_53021 29).le h_step_54353]
  have h_step_54948 : (Q : ℝ) ^ 100 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact ht)
  have h_step_17992 : d.D y ≤ (auxDef_14240 S b J t Q).aux_decl_372 z a + X / (Q : ℝ) ^ 60 := by
    have e1 : 3 / √t * (auxDef_14240 S b J t Q).aux_decl_372 z a ≤ 3 * (X / (Q : ℝ) ^ 71) := by
      calc 3 / √t * (auxDef_14240 S b J t Q).aux_decl_372 z a ≤ 3 / (Q : ℝ) ^ 100 * ((Q : ℝ) ^ 29 * X) :=
            mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (h_step_53021 100) h_step_54948) h_step_40088 hg0 (by positivity)
        _ = 3 * ((Q : ℝ) ^ 29 * (X / (Q : ℝ) ^ 100)) := by ring
        _ = 3 * (X / (Q : ℝ) ^ 71) := by rw [h_step_32492 X (by norm_num : 100 = 71 + 29)]
    have e2 : L ^ 2 * J / t ^ 13 ≤ X / (Q : ℝ) ^ 71 :=
      div_le_div_of_nonneg_left h_step_54353 (h_step_53021 71) ((h_step_40429 71 (by norm_num)).trans (le_self_pow₀ aux_sym_799 (by norm_num)))
    have aux_sym_7858 : 100 * (X / (Q : ℝ) ^ 71) ≤ X / (Q : ℝ) ^ 60 := h_step_53527 h_step_54353 (by norm_num)
    have aux_sym_755 : 0 ≤ X / (Q : ℝ) ^ 71 := div_nonneg h_step_54353 (h_step_53021 71).le
    have hD' : d.D y ≤ (1 + 3 / √t) * (auxDef_14240 S b J t Q).aux_decl_372 z a + L ^ 2 * J / t ^ 13 := hD
    nlinarith
  have hD1 : d.D y ≤ J ^ (5 / 4 : ℝ) := by
    have h_step_44441 : L * t ^ 29 ≤ J ^ (1 / 10 : ℝ) := hlt
    have h_step_50024 : 1 ≤ t ^ 29 := one_le_pow₀ aux_sym_799
    have h_step_3617 : L ≤ J ^ (1 / 10 : ℝ) := le_trans (le_mul_of_one_le_right h_step_14704 h_step_50024) h_step_44441
    have h_step_15018 : 2 * (Q : ℝ) ^ 29 ≤ t ^ 29 := by
      calc 2 * (Q : ℝ) ^ 29 ≤ 100 * (Q : ℝ) ^ 29 := by linarith [h_step_53021 29]
        _ ≤ (Q : ℝ) ^ 30 := h_step_5564 (by norm_num)
        _ ≤ t := h_step_40429 30 (by norm_num)
        _ ≤ t ^ 29 := le_self_pow₀ aux_sym_799 (by norm_num)
    have h_step_41736 : X / (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 29 * X := by
      calc X / (Q : ℝ) ^ 60 ≤ X := div_le_self h_step_54353 (aux_sym_3753 60)
        _ ≤ (Q : ℝ) ^ 29 * X := le_mul_of_one_le_left h_step_54353 (aux_sym_3753 29)
    calc d.D y ≤ (auxDef_14240 S b J t Q).aux_decl_372 z a + X / (Q : ℝ) ^ 60 := h_step_17992
      _ ≤ 2 * (Q : ℝ) ^ 29 * X := by linarith
      _ = (2 * (Q : ℝ) ^ 29 * L) * L * J := by rw [h_step_47152]; ring
      _ ≤ (L * t ^ 29) * L * J := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ h_step_14704) h_step_15765.le
          nlinarith
      _ ≤ J ^ (1 / 10 : ℝ) * J ^ (1 / 10 : ℝ) * J :=
          mul_le_mul_of_nonneg_right (mul_le_mul h_step_44441 h_step_3617 h_step_14704 (Real.rpow_nonneg h_step_15765.le _)) h_step_15765.le
      _ = J ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_add h_step_15765, ← Real.rpow_add_one h_step_15765.ne']
          norm_num
      _ ≤ J ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have aux_sym_8433 : d.D y ≤ J ^ 2 := by
    calc d.D y ≤ J ^ (5 / 4 : ℝ) := hD1
      _ ≤ J ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
      _ = J ^ 2 := Real.rpow_two J
  have hρ : ⌊t ^ (b + 16)⌋₊ ≤ 1 * ⌊J ^ (1 / 10 : ℝ)⌋₊ := by
    rw [one_mul]
    exact Nat.floor_le_floor ((pow_le_pow_right₀ aux_sym_799 (by omega)).trans aux_sym_8993)
  refine ⟨y, ⟨h_step_23094, hD1⟩, ⟨⟨aux_sym_7634, h_step_23094.mono hρ, ?_⟩, ?_⟩, ?_⟩
  · show d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
    rw [Nat.cast_one, one_mul]
    exact aux_sym_8433
  · have h_step_26848 : L * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + s) / t ^ 4) ≤ L / (Q : ℝ) ^ 60 := by
      rw [← Finset.sum_div, ← mul_div_assoc]
      exact h_step_1806
    refine h_step_30786 S Z (fun P E => S.ζ P E a) y _ _ _ _ _ _ h_step_10557 h_step_26848 ?_ ?_
    · show ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ)
      exact_mod_cast h_step_25180
    · show J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6
      rw [Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
  · show d.D y ≤ (auxDef_14240 S b J t Q).aux_decl_372 z a + L / (Q : ℝ) ^ 60 * L * J
    have : L / (Q : ℝ) ^ 60 * L * J = X / (Q : ℝ) ^ 60 := by rw [h_step_47152]; ring
    rw [this]
    exact h_step_17992

end aux_sym_5167.E.AuxStruct286
