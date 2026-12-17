import Proofs.Finset.TraceExpNnrealEq
import Proofs.General.Nnreal25

open scoped NNReal
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020

private theorem aux_sym_505 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    0 ≤ AuxNs1028.aux_sym_127 n κ a :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) hκ

private theorem sum_le_of_nnreal_lem_12 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    AuxNs1028.aux_sym_127 n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  rw [AuxNs1028.aux_sym_127, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

namespace AuxNs3387
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} (K : AuxNs3387 d n)

private theorem sum_le_of_nnreal_lem_10 {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0)
    {B : ℝ} (hz : ∀ α, 0 ≤ z α ∧ z α ≤ B) :
    0 ≤ K.auxDef_8140 z a ∧ K.auxDef_8140 z a ≤ B * (n * K.level.κ) * ∑ x, (a x : ℝ) := by
  have hκ := K.level.fld_2906
  refine ⟨Finset.sum_nonneg fun α _ => mul_nonneg (aux_sym_505 hκ _) (hz α).1, ?_⟩
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hs : 0 ≤ ∑ j, (a (α, j) : ℝ) := Finset.sum_nonneg fun j _ => (a (α, j)).2
  calc AuxNs1028.aux_sym_127 n K.level.κ (fun j => a (α, j)) * z α
      ≤ (n * K.level.κ * ∑ j, (a (α, j) : ℝ)) * B :=
        mul_le_mul (sum_le_of_nnreal_lem_12 hκ _) (hz α).2 (hz α).1 (by positivity)
    _ = B * (n * K.level.κ) * ∑ j, (a (α, j) : ℝ) := by ring

end AuxNs3387

namespace AuxNs940
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {S : AuxNs2854 d n} {b C : ℕ} {J t : ℝ} {Q : ℕ}

theorem aux_sym_6509 (h : AuxNs940 S b C J t Q) :
    (auxDef_13504 S b J t Q).nnrealCardSumDef := by
  intro σ _ _ Z z a hz hcard hsum
  have hU := h.aux_sym_3841
  obtain ⟨h_step_42167, -, hlt, aux_sym_8993, -⟩ := h.aux_sym_5639
  obtain ⟨-, h_step_151⟩ := AuxNs6801.aux_lem_20859
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h_step_30786, _⟩ := AuxNs6801.aux_lem_16667
  have h_step_50266 : ∀ i : ℕ, (0 : ℝ) < (Q : ℝ) ^ i := hU.aux_lt_lem_170
  have h_step_25582 : ∀ i : ℕ, (1 : ℝ) ≤ (Q : ℝ) ^ i := hU.aux_le_lem_4665
  have h_step_53575 : ∀ {i j : ℕ}, i < j → 100 * (Q : ℝ) ^ i ≤ (Q : ℝ) ^ j := hU.aux_le_lem_5181
  have h_step_25380 : ∀ {x : ℝ}, 0 ≤ x → ∀ {i j : ℕ}, i < j → 100 * (x / (Q : ℝ) ^ j) ≤ x / (Q : ℝ) ^ i :=
    fun hx _ _ hij => hU.aux_le_lem_4366 hx hij
  have h_step_26586 : ∀ (x : ℝ) {a i j : ℕ}, j = i + a →
      (Q : ℝ) ^ a * (x / (Q : ℝ) ^ j) = x / (Q : ℝ) ^ i :=
    fun x _ _ _ e => hU.aux_eq_lem_14878 x e
  have h_step_40429 : ∀ i ≤ 200, (Q : ℝ) ^ i ≤ t := fun i hi => (hU.aux_le_lem_3917 hi).trans h.fld_360
  have aux_sym_799 : 1 ≤ t := (h_step_25582 0).trans (h_step_40429 0 (by norm_num))
  have h_step_12154 : 0 < t := by linarith
  have hJ1 : 1 ≤ J := hU.aux_le_lem_4201
  have h_step_15765 : 0 < J := by linarith
  set L : ℝ := (S.lam : ℝ)
  have h_step_14704 : 0 ≤ L := S.lam.2
  set s : ℝ := ∑ x, (a x : ℝ)
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun x _ => (a x).2
  have h_step_1917 : s ≤ (Q : ℝ) ^ 28 := hsum
  have aux_sym_7077 : (Fintype.card σ : ℝ) * n ≤ t ^ 7 := calc
    (Fintype.card σ : ℝ) * n ≤ (Q : ℝ) ^ 15 * Q :=
        mul_le_mul (by exact_mod_cast hcard) hU.aux_le_lem_6011 (Nat.cast_nonneg n) (h_step_50266 15).le
    _ = (Q : ℝ) ^ 16 := by ring
    _ ≤ t ^ 7 := (h_step_40429 16 (by norm_num)).trans (le_self_pow₀ aux_sym_799 (by norm_num))
  have hst : s ≤ t ^ 3 :=
    h_step_1917.trans ((h_step_40429 28 (by norm_num)).trans (le_self_pow₀ aux_sym_799 (by norm_num)))
  obtain ⟨y, aux_sym_7634, h_step_23094, -, hD, h_step_10557⟩ :=
    h_step_151 S b C J t Z z 0 a h.num h.aux_sym_7269 hz (Real.rpow_nonneg h_step_15765.le _) aux_sym_7077 hst
  have h_step_1806 : 4 * s / t ^ 3 + (1 + s) / t ^ 4 ≤ 1 / (Q : ℝ) ^ 60 := by
    have h1 : 4 * s / t ^ 3 ≤ 4 * s / t :=
      div_le_div_of_nonneg_left (by positivity) h_step_12154 (le_self_pow₀ aux_sym_799 (by norm_num))
    have h2 : (1 + s) / t ^ 4 ≤ (1 + s) / t :=
      div_le_div_of_nonneg_left (by positivity) h_step_12154 (le_self_pow₀ aux_sym_799 (by norm_num))
    have h3 : (4 * s + (1 + s)) / t ≤ 1 / (Q : ℝ) ^ 60 := by
      rw [div_le_div_iff₀ h_step_12154 (h_step_50266 60)]
      calc (4 * s + (1 + s)) * (Q : ℝ) ^ 60 ≤ 6 * (Q : ℝ) ^ 28 * (Q : ℝ) ^ 60 := by
            gcongr; linarith [h_step_25582 28]
        _ = 6 * (Q : ℝ) ^ 88 := by ring
        _ ≤ (Q : ℝ) ^ 89 := by linarith [h_step_53575 (by norm_num : 88 < 89), h_step_50266 88]
        _ ≤ 1 * t := by rw [one_mul]; exact h_step_40429 89 (by norm_num)
    rw [add_div] at h3
    linarith
  have h_step_25180 : 100 * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) := by
    have h1 : 100 ≤ J ^ (1 / 6 : ℝ) := calc
      (100 : ℝ) ≤ t := by linarith
      _ ≤ t ^ (b + 30) := le_self_pow₀ aux_sym_799 (by omega)
      _ ≤ J ^ (1 / 10 : ℝ) := aux_sym_8993
      _ ≤ J ^ (1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
    have h2 : J ^ (-1 / 3 : ℝ) = J ^ (1 / 6 : ℝ) * J ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add h_step_15765]; norm_num
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h_step_15765.le _)
  set K := auxDef_13504 S b J t Q
  have h_step_31160 : ∀ α, 0 ≤ z α ∧ z α ≤ 2 * J := fun α =>
    ⟨S.fld_812 _ (hz α).1, (h.num.sizes _ (hz α).1).2⟩
  obtain ⟨hg0, hg⟩ := K.sum_le_of_nnreal_lem_10 z a h_step_31160
  set X : ℝ := L ^ 2 * J with hX
  have h_step_54353 : 0 ≤ X := by positivity
  have h_step_40088 : K.auxDef_8140 z a ≤ (Q : ℝ) ^ 29 * X := by
    have hnk : n * S.κ ≤ 2 / 5 * Q * L ^ 2 := hU.aux_le_lem_2998
    calc K.auxDef_8140 z a ≤ 2 * J * (n * S.κ) * s := hg
      _ ≤ 2 * J * (2 / 5 * Q * L ^ 2) * (Q : ℝ) ^ 28 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnk (by positivity)) h_step_1917 hs0 (by positivity)
      _ = 4 / 5 * ((Q : ℝ) ^ 29 * X) := by ring
      _ ≤ (Q : ℝ) ^ 29 * X := by nlinarith [h_step_50266 29]
  have h_step_17992 : d.D y ≤ K.auxDef_8140 z a + X / (Q : ℝ) ^ 60 := by
    have h_step_54948 : (Q : ℝ) ^ 100 ≤ √t := Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact h.fld_360)
    have e1 : 3 / √t * K.auxDef_8140 z a ≤ 3 * (X / (Q : ℝ) ^ 71) := calc
      3 / √t * K.auxDef_8140 z a ≤ 3 / (Q : ℝ) ^ 100 * ((Q : ℝ) ^ 29 * X) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (h_step_50266 100) h_step_54948) h_step_40088 hg0
            (by positivity)
      _ = 3 * ((Q : ℝ) ^ 29 * (X / (Q : ℝ) ^ 100)) := by ring
      _ = 3 * (X / (Q : ℝ) ^ 71) := by rw [h_step_26586 X (by norm_num : 100 = 71 + 29)]
    have e2 : X / t ^ 13 ≤ X / (Q : ℝ) ^ 71 :=
      div_le_div_of_nonneg_left h_step_54353 (h_step_50266 71)
        ((h_step_40429 71 (by norm_num)).trans (le_self_pow₀ aux_sym_799 (by norm_num)))
    have aux_sym_7858 : 100 * (X / (Q : ℝ) ^ 71) ≤ X / (Q : ℝ) ^ 60 :=
      h_step_25380 h_step_54353 (by norm_num)
    have aux_sym_755 : 0 ≤ X / (Q : ℝ) ^ 71 := div_nonneg h_step_54353 (h_step_50266 71).le
    have hD' : d.D y ≤ (1 + 3 / √t) * K.auxDef_8140 z a + X / t ^ 13 := hD
    nlinarith
  have hD1 : d.D y ≤ J ^ (5 / 4 : ℝ) := by
    have h_step_3617 : L ≤ J ^ (1 / 10 : ℝ) :=
      (le_mul_of_one_le_right h_step_14704 (one_le_pow₀ aux_sym_799)).trans hlt
    have h_step_15018 : 2 * (Q : ℝ) ^ 29 ≤ t ^ 29 := calc
      2 * (Q : ℝ) ^ 29 ≤ (Q : ℝ) ^ 30 := by
          linarith [h_step_53575 (by norm_num : 29 < 30), h_step_50266 29]
      _ ≤ t ^ 29 := (h_step_40429 30 (by norm_num)).trans (le_self_pow₀ aux_sym_799 (by norm_num))
    have h_step_41736 : X / (Q : ℝ) ^ 60 ≤ (Q : ℝ) ^ 29 * X :=
      (div_le_self h_step_54353 (h_step_25582 60)).trans (le_mul_of_one_le_left h_step_54353 (h_step_25582 29))
    calc d.D y ≤ 2 * (Q : ℝ) ^ 29 * L * L * J := by rw [hX] at h_step_40088 h_step_41736 h_step_17992; nlinarith
      _ ≤ t ^ 29 * L * L * J := by gcongr
      _ = (L * t ^ 29) * L * J := by ring
      _ ≤ J ^ (1 / 10 : ℝ) * J ^ (1 / 10 : ℝ) * J := by gcongr
      _ = J ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_add h_step_15765, ← Real.rpow_add_one h_step_15765.ne']
          norm_num
      _ ≤ J ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  refine ⟨y, ⟨h_step_23094, hD1⟩, ⟨⟨aux_sym_7634, h_step_23094.mono ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [one_mul]
    exact Nat.floor_le_floor ((pow_le_pow_right₀ aux_sym_799 (by omega)).trans aux_sym_8993)
  · change d.D y ≤ ((1 : ℕ) : ℝ) * J ^ 2
    rw [Nat.cast_one, one_mul, ← Real.rpow_two]
    exact hD1.trans (Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num))
  · refine h_step_30786 S Z _ y _ _ _ _ _ _ h_step_10557 ?_ ?_ ?_
    · rw [← Finset.sum_div, ← mul_div_assoc]
      calc L * (4 * s / t ^ 3 + (1 + s) / t ^ 4) ≤ L * (1 / (Q : ℝ) ^ 60) :=
            mul_le_mul_of_nonneg_left h_step_1806 h_step_14704
        _ = L / (Q : ℝ) ^ 60 := mul_one_div L _
    · change ((100 : ℕ) : ℝ) * J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ)
      exact_mod_cast h_step_25180
    · change J ^ 5 ≤ ((1 : ℕ) : ℝ) * J ^ 6
      rw [Nat.cast_one, one_mul]
      exact pow_le_pow_right₀ hJ1 (by norm_num)
  · change d.D y ≤ K.auxDef_8140 z a + L / (Q : ℝ) ^ 60 * L * J
    calc d.D y ≤ K.auxDef_8140 z a + X / (Q : ℝ) ^ 60 := h_step_17992
      _ = K.auxDef_8140 z a + L / (Q : ℝ) ^ 60 * L * J := by rw [hX]; ring

end AuxNs940

end aux_sym_4781.AuxStruct286
