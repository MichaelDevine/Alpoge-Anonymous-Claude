module
public import Proofs.NumberField.NumberFieldDerivationMvpoly6

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6565
open aux_sym_5167.V.aux_sym_7037

private theorem aux_le_lem_10459 {s : ℝ} (hs : 0 ≤ s) : s + 1 ≤ (s + 1) ^ 2 ∧ 1 ≤ (s + 1) ^ 3 ∧ s + 1 ≤ (s + 1) ^ 3 ∧
    s ^ 2 ≤ (s + 1) ^ 3 ∧ s ^ 3 ≤ (s + 1) ^ 3 := by
  have h1 : 1 ≤ s + 1 := by linarith
  have h2 : s ^ 2 ≤ (s + 1) ^ 2 := pow_le_pow_left₀ hs (by linarith) 2
  have h3 : (s + 1) ^ 2 ≤ (s + 1) ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  exact ⟨le_self_pow₀ h1 (by norm_num), one_le_pow₀ h1, le_self_pow₀ h1 (by norm_num), h2.trans h3,
    pow_le_pow_left₀ hs (by linarith) 3⟩

private theorem aux_le_lem_10683 {g k s : ℝ} (hk : 0 ≤ k) (h_step_5822 : k ≤ g) (hgs : g ≤ s) :
    g * k ≤ (s + 1) ^ 2 ∧ g * s ≤ (s + 1) ^ 2 ∧ g ≤ (s + 1) ^ 2 ∧ g * (1 + g - k) ≤ (g + 1) ^ 2 ∧
      g ≤ (g + 1) ^ 2 ∧ g + 2 ≤ 2 * (g + 1) ^ 2 ∧ g * s ^ 2 ≤ s ^ 3 := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

set_option maxHeartbeats 1600000 in
public theorem aux_lem_1477 : auxDef_7354 := by
  intro s aux_sym_9204 g n k k₁ m c e d' X aux_sym_4818 h_step_37613 hπ hG hD hW h_step_5822 hgs hns hsK hc he hd hX h_step_44293 h1 h2 h3 h4 h5 aux_sym_10106
  have h_step_1833 : (k : ℝ) ≤ g := by exact_mod_cast h_step_5822
  have hgs' : (g : ℝ) ≤ s := by exact_mod_cast hgs
  have h_step_48661 : (n : ℝ) ≤ s := by exact_mod_cast hns
  have h_step_27665 : 8 * ((s : ℝ) + 1) ^ 3 ≤ aux_sym_9204 := by exact_mod_cast hsK
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  set ε : ℝ := 1 / (aux_sym_2476 g n + 1 : ℝ) with hε
  set u : ℝ := 1 / (n + 1 : ℝ) with hu
  have hε0 : 0 < ε := by positivity
  have hu0 : 0 < u := by positivity
  set δ : ℝ := 1 / (aux_sym_9204 + 1 : ℝ) with hδ
  have aux_sym_6035 : 0 < δ := by positivity
  obtain ⟨hgk, h_step_11416, hg2, hgg, hgg', h_step_18635, aux_sym_4226⟩ := aux_le_lem_10683 aux_sym_6142 h_step_1833 hgs'
  obtain ⟨hsq, aux_sym_3940, h_step_40029, aux_sym_6691, aux_sym_5404⟩ := aux_le_lem_10459 (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
  have h_step_32829 : ε * (100 * (g + 1) ^ 2 * (n + 1) + 1) = 1 := by
    rw [hε]; unfold aux_sym_2476; push_cast; field_simp
  have h_step_41054 : δ * (aux_sym_9204 + 1) = 1 := by rw [hδ]; field_simp
  have hum : u * (n + 1) = 1 := by rw [hu]; field_simp
  have h2' : hD + (g - k) * hW ≤ hπ + (g - k) * (k₁ + 1) * (e * X) + (hπ + e * X + h_step_37613) * δ + c := by
    rw [hδ, mul_one_div]; exact h2
  have h_step_54981 : hG ≤ ((m + 1 + δ) * X + aux_sym_4818 + c) * e := (div_le_iff₀ (by linarith)).1 h3
  have h_step_17449 : ε * (g + 1) ^ 2 * (n + 1) ≤ 1 / 100 := by
    have e2 : ε * (100 * (g + 1) ^ 2 * (n + 1) + 1) = 100 * (ε * (g + 1) ^ 2 * (n + 1)) + ε := by ring
    linarith
  have h_step_22102 : ε * (g + 1) ^ 2 ≤ u / 100 := by
    have := mul_le_mul_of_nonneg_right h_step_17449 hu0.le
    have e1 : ε * (g + 1) ^ 2 * (n + 1) * u = ε * (g + 1) ^ 2 := by
      rw [mul_assoc, mul_comm (n + 1 : ℝ) u, hum, mul_one]
    linarith
  have hu1 : u ≤ 1 := by rw [hu, div_le_one (by positivity)]; linarith
  have h_step_17506 : δ * (8 * ((s : ℝ) + 1) ^ 3) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h_step_27665 aux_sym_6035.le
    linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hs1 : (1 : ℝ) ≤ s + 1 := by linarith
  have h_step_25264 : δ * ((s : ℝ) + 1) ^ 2 ≤ u / 8 := by
    have a : δ * ((s : ℝ) + 1) ^ 2 * (n + 1) ≤ 1 / 8 := by
      have b : δ * ((s : ℝ) + 1) ^ 2 * (n + 1) ≤ δ * ((s : ℝ) + 1) ^ 2 * (s + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e2 : δ * ((s : ℝ) + 1) ^ 2 * (s + 1) = δ * (8 * ((s : ℝ) + 1) ^ 3) / 8 := by ring
      linarith
    have := mul_le_mul_of_nonneg_right a hu0.le
    have e1 : δ * ((s : ℝ) + 1) ^ 2 * (n + 1) * u = δ * ((s : ℝ) + 1) ^ 2 := by
      rw [mul_assoc, mul_comm (n + 1 : ℝ) u, hum, mul_one]
    linarith
  have h_step_25360 : δ * ((s : ℝ) + 1) ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hsq aux_sym_6035.le
    linarith
  have hδ1 : δ ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hs1 aux_sym_6035.le
    linarith
  have h_step_54754 : (s : ℝ) * δ ≤ δ * ((s : ℝ) + 1) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) aux_sym_6035.le
  have hsδ : (s : ℝ) * δ ≤ 1 / 8 := by linarith
  have h_step_42458 : (k : ℝ) * δ ≤ s * δ := mul_le_mul_of_nonneg_right (h_step_1833.trans hgs') aux_sym_6035.le
  have h_step_21612 : (k : ℝ) * δ ≤ 1 / 8 := by linarith
  have aux_sym_3785 : ε * (g + 2) ≤ 1 / 50 := by
    have := mul_le_mul_of_nonneg_left h_step_18635 hε0.le
    linarith
  have h_step_53579 : ε * (1 + g - k) ≤ 1 / 50 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) + g - k ≤ g + 2) hε0.le
    linarith
  have hε2 : ε ≤ 1 / 50 := by
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ g + 2) hε0.le
    linarith
  have s1 : 2 * hπ ≤ e * X * (2 * k + k * δ + ε) + k * e * aux_sym_4818 + k * e * c + c * d' := by
    have := mul_le_mul_of_nonneg_left h_step_54981 aux_sym_6142
    linarith
  have s2 : (k + 2 - ε * (1 + g - k)) * (e * X) ≤ hπ + (hπ + e * X + h_step_37613) * δ + c + (1 + g - k) * s * d' := by
    have := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ g - k)
    linarith
  have aux_sym_7098 : (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * X ≤ ((1 + δ) * k + 2 * δ * s) * aux_sym_4818 + ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) := by
    have a := mul_le_mul_of_nonneg_left s1 (by linarith : (0 : ℝ) ≤ 1 + δ)
    have b := mul_le_mul_of_nonneg_left aux_sym_10106 aux_sym_6035.le
    have hcd : c * d' ≤ c * s := mul_le_mul_of_nonneg_left hd hc
    have h_step_13589 : (1 + δ) * (c * d') ≤ (1 + δ) * (c * s) := mul_le_mul_of_nonneg_left hcd (by linarith)
    have aux_sym_4289 : (1 + g - k) * s * d' ≤ (1 + g) * s * s := by
      have : (1 + g - k) * s * d' ≤ (1 + g - k) * s * s :=
        mul_le_mul_of_nonneg_left hd (mul_nonneg (by linarith) (Nat.cast_nonneg s))
      have h2 : ((1 : ℝ) + g - k) * s * s ≤ (1 + g) * s * s := by
        have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) + g - k ≤ 1 + g) (by positivity : (0 : ℝ) ≤ s * s)
        linarith
      linarith
    have key : e * ((4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * X) ≤ e * (((1 + δ) * k + 2 * δ * s) * aux_sym_4818 + ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s)) := by
      have aux_sym_4936 : 2 * δ * s * X ≤ 2 * δ * s * (e * X) := by
        have : X ≤ e * X := by have := mul_le_mul_of_nonneg_right he hX; linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have aux_sym_1682 : 2 * δ * s * aux_sym_4818 ≤ 2 * δ * s * (e * aux_sym_4818) := by
        have : aux_sym_4818 ≤ e * aux_sym_4818 := by have := mul_le_mul_of_nonneg_right he h_step_44293; linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h_step_11352 : (1 + δ) * (c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s ≤
          e * ((1 + δ) * (c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) := by
        have : 0 ≤ (1 + δ) * (c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s := by positivity
        have := mul_le_mul_of_nonneg_right he this
        linarith
      linarith
    exact le_of_mul_le_mul_left key (by linarith)
  have aux_sym_8200 : (1 + δ) * (k * δ + ε) ≤ 9 / 8 * (1 / 8 + 1 / 50) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
  have h_step_4993 : 3 ≤ (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by linarith
  have f1 : (g : ℝ) * (ε * (1 + g - k)) ≤ u / 100 := by
    have := mul_le_mul_of_nonneg_left hgg hε0.le
    linarith
  have aux_sym_3991 : (g : ℝ) * ε ≤ u / 100 := by
    have := mul_le_mul_of_nonneg_left hgg' hε0.le
    linarith
  have f2 : (g : ℝ) * (k * δ) ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hgk aux_sym_6035.le
    linarith
  have aux_sym_2616 : (g : ℝ) * δ ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hg2 aux_sym_6035.le
    linarith
  have aux_sym_9157 : (g : ℝ) * (δ * s) ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h_step_11416 aux_sym_6035.le
    linarith
  have aux_sym_2362 : (g : ℝ) * ((1 + δ) * (k * δ + ε)) ≤ 9 / 8 * (g * (k * δ) + g * ε) := by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 + δ ≤ 9 / 8)
      (by positivity : (0 : ℝ) ≤ g * (k * δ + ε))
    linarith
  have aux_sym_1203 : (s : ℝ) * δ ≤ δ * ((s : ℝ) + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq aux_sym_6035.le
    linarith
  have aux_sym_8625 := mul_le_mul_of_nonneg_left h_step_4993 hu0.le
  have h_step_35973 : 2 * ((1 + δ) * k + 2 * δ * s) ≤ ((g : ℝ) / 2 + u) * (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by
    linarith only [h_step_1833, f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, aux_sym_1203, aux_sym_8625, h_step_25264, h_step_42458, hu0]
  have hK1 : 0 ≤ (10 * ((s : ℝ) + 1) ^ 3 * (c + 1)) := by positivity
  have hRK : 2 * ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) ≤ (10 * ((s : ℝ) + 1) ^ 3 * (c + 1)) * (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by
    have a : ((1 + δ) * (k * c + c * s) + 2 * c + 2 * (1 + g) * s ^ 2 + 2 * δ * s) ≤ (10 * ((s : ℝ) + 1) ^ 3 * (c + 1)) := by
      have aux_sym_3389 : (k : ℝ) * c ≤ s * c := mul_le_mul_of_nonneg_right (h_step_1833.trans hgs') hc
      have aux_sym_8407 : (1 + δ) * (k * c + c * s) ≤ 9 / 8 * (2 * (s * c)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
      have aux_sym_9087 : (s : ℝ) * c ≤ ((s : ℝ) + 1) ^ 3 * c := mul_le_mul_of_nonneg_right (by linarith [h_step_40029]) hc
      have aux_sym_7089 : c ≤ ((s : ℝ) + 1) ^ 3 * c := by
        have := mul_le_mul_of_nonneg_right aux_sym_3940 hc; linarith
      have aux_sym_1136 : δ * s ≤ 1 / 8 := by linarith
      linarith only [aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226, aux_sym_3940, aux_sym_1136, hc]
    have := mul_le_mul_of_nonneg_left h_step_4993 hK1
    linarith only [a, this, hK1]
  have hP0 : 0 < (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) := by linarith
  have fin : (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * (2 * X) ≤ (4 - 2 * ε * (1 + g - k) - 2 * k * δ - (1 + δ) * (k * δ + ε) - 2 * δ - 2 * δ * s) * (((g : ℝ) / 2 + u) * aux_sym_4818 + (10 * ((s : ℝ) + 1) ^ 3 * (c + 1))) := by
    have := mul_le_mul_of_nonneg_right h_step_35973 h_step_44293
    linarith only [aux_sym_7098, this, hRK]
  exact le_of_mul_le_mul_left fin hP0

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs6565
