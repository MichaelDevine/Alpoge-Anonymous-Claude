module
public import Proofs.Measure.MeasureExpLogDefs4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_9833.AuxNs1094

theorem aux_lem_11320 {κ aux_sym_6518 : ℕ} {ω : AuxNs26} {m : ℕ} {ℓ S wd : ℝ} {q : ℕ} (hS : 1 ≤ S)
    (hw : 1 ≤ wd) (hm : 1 ≤ (m : ℝ)) (hκ : aux_sym_6518 ≤ κ) (h : AuxNs5372 κ ω m ℓ S wd 1 q) :
    AuxNs5372 aux_sym_6518 ω m ℓ S wd 1 q := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun P hP => le_trans ?_ (h1 P hP), h2⟩
  have aux_sym_3668 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm
  have ha : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le aux_sym_3668 hw
  have hx : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) ha) hS
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hκ) (by positivity)

theorem aux_le_lem_2251 {κ : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) :
    1 ≤ S ∧ 1 ≤ wd ∧ (1 : ℝ) ≤ m ∧ 1 ≤ 200 * ℓ ∧ (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S ∧
      ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 30)⁻¹ + 1 / S ≤ 1 ∧ ((m : ℝ) ^ 30)⁻¹ ≤ 1 ∧
      10 * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) ≤ S ^ 3 ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ G → (x + S ^ 31) ^ 2 ≤ ω.Λ) ∧
      ∀ q : ℕ, AuxNs5372 κ ω m ℓ S wd 1 q → Real.log q ≤ (m : ℝ) * ℓ ^ 2 ∧ 0 ≤ Real.log q ∧ Real.log q ≤ S ∧
        ∀ P ∈ ω.S, 4 * (P : ℝ) ^ 1 * S ^ 20 ≤ q := by
  have h_step_46769 : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) h_step_46769
  have hm0 : (0 : ℝ) < m := by linarith
  have h_step_50624 : (m : ℝ) ^ (40 * κ) ≤ S := hR.fld_1307
  have h_step_55572 : ∀ j ≤ 40 * κ, (m : ℝ) ^ j ≤ S := fun j hj => le_trans (pow_le_pow_right₀ hm hj) h_step_50624
  have hS1 : 1 ≤ S := le_trans (one_le_pow₀ hm) h_step_50624
  have h_step_714 : 1 ≤ g.expDef_36 L := by
    unfold aux_sym_6503.expDef_36
    exact Real.one_le_exp (by have := g.fld_2681; positivity)
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS1 h_step_714)) hR.fld_2737
  have aux_sym_1391 : 1 ≤ g.auxDef_4211 L := by
    unfold aux_sym_6503.auxDef_4211
    exact one_le_mul_of_one_le_of_one_le hβ h_step_714
  have h_step_40688 : 1 ≤ wd := le_trans (one_le_mul_of_one_le_of_one_le aux_sym_1391 (one_le_pow₀ hm)) hR.fld_1878
  have ha : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) h_step_40688
  have hA : ((2 ^ h : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ 6 := by
    push_cast
    exact hR.aux_sym_4136
  have h_step_37854 : 0 ≤ ((2 ^ h : ℕ) : ℝ) := by positivity
  have h_step_26068 : 0 < (m : ℝ) ^ 12 := by positivity
  have h_step_32521 : 40 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
    have e : (m : ℝ) ^ 13 = m * m ^ 12 := by ring
    rw [e]
    nlinarith
  have h_step_32488 : (m : ℝ) ^ 13 ≤ S := h_step_55572 13 (by omega)
  have hA2 : ((2 ^ h : ℕ) : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := by
    calc ((2 ^ h : ℕ) : ℝ) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := pow_le_pow_left₀ h_step_37854 hA 2
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have h_step_47870 : 1 ≤ 200 * ℓ := by linarith [hR.fld_1188]
  refine ⟨hS1, h_step_40688, hm, h_step_47870, by nlinarith, ?_, inv_le_one_of_one_le₀ (one_le_pow₀ hm), ?_, ?_, ?_⟩
  · have h_step_43846 : (8 : ℝ) ≤ (m : ℝ) ^ 24 := le_trans (by linarith) (le_self_pow₀ hm (by norm_num))
    have h_step_38790 : ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 30)⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have e : (m : ℝ) ^ 30 = (m : ℝ) ^ 6 * (m : ℝ) ^ 24 := by ring
      have aux_sym_10106 : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
      rw [e]
      nlinarith
    have hS' : 1 / S ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [hR.aux_sym_2732.1])
    linarith
  · have aux_sym_6639 : S ≤ S ^ 3 := le_self_pow₀ hS1 (by norm_num)
    nlinarith
  · intro x hx0 h_step_50430
    obtain ⟨h_step_40367, h_step_28278, -, h_step_47979⟩ := hR.aux_sym_2732
    have h_step_5689 : S ^ 31 ≤ G := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) h_step_28278
    have h_step_50900 : S ≤ G := le_trans (le_self_pow₀ hS1 (by norm_num)) h_step_28278
    have aux_sym_4670 : 4 ≤ G := by linarith
    have h_step_24868 : 0 ≤ S ^ 31 := by positivity
    calc (x + S ^ 31) ^ 2 ≤ (2 * G) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 4 * G ^ 2 := by ring
      _ ≤ G ^ 3 := by nlinarith [sq_nonneg G]
      _ ≤ G ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ ω.Λ := h_step_47979
  · intro q hq
    obtain ⟨h1, h2⟩ := hq
    have h_step_6812 : 0 ≤ ℓ := by linarith [hR.fld_1188]
    have h_step_20545 : ℓ ≤ m := by
      have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h_step_47870 (by omega)
      linarith [hR.fld_581]
    have aux_sym_5417 : (m : ℝ) * ℓ ^ 2 ≤ S := by
      have h3 : (m : ℝ) ^ 3 ≤ S := h_step_55572 3 (by omega)
      have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ h_step_6812 h_step_20545 2
      have e : (m : ℝ) ^ 3 = m * m ^ 2 := by ring
      nlinarith
    refine ⟨h2, Real.log_natCast_nonneg q, le_trans h2 aux_sym_5417, fun P hP => ?_⟩
    have hb : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) ha) hS1
    have h_step_17716 : 4 * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by nlinarith
    have h_step_2030 : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := by
      calc 4 * S ^ 20 ≤ (4 * S) ^ 20 := by
            rw [mul_pow]
            have : (4 : ℝ) ≤ 4 ^ 20 := by norm_num
            nlinarith [pow_pos (by linarith : (0 : ℝ) < S) 20]
        _ ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 20 := pow_le_pow_left₀ (by positivity) h_step_17716 20
        _ ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := pow_le_pow_right₀ hb (by omega)
    have hP0 : (0 : ℝ) ≤ (P : ℝ) ^ 1 := by positivity
    calc 4 * (P : ℝ) ^ 1 * S ^ 20 = (P : ℝ) ^ 1 * (4 * S ^ 20) := by ring
      _ ≤ (P : ℝ) ^ 1 * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := mul_le_mul_of_nonneg_left h_step_2030 hP0
      _ ≤ q := h1 P hP

theorem aux_le_lem_3575 {κ : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) :
    (10 : ℝ) ^ 6 ≤ m ∧ 0 ≤ ℓ ∧ 200 * ℓ ≤ m ∧ 1 ≤ 200 * ℓ ∧ (m : ℝ) ^ 6 ≤ ((2 ^ h : ℕ) : ℝ) ∧
      ((2 ^ h : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ 6 ∧ (m : ℝ) ^ 5 ≤ (m : ℝ) ^ 2 * wd ∧
      (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 ≤ G ∧ S ^ 31 ≤ (m : ℝ) ^ 2 * wd ∧ 0 < g.η ∧
      g.η ≤ ((m : ℝ) ^ 40)⁻¹ ∧ (m : ℝ) ^ 30 ≤ S ∧ 1 ≤ S := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hℓ : 200 ≤ ℓ := hR.fld_1188
  have h_step_18002 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have h_step_20545 : 200 * ℓ ≤ m := le_trans (le_self_pow₀ h_step_18002 (by omega)) hR.fld_581
  have h_step_30459 : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; ring
  have hS1 : 1 ≤ S := le_trans (one_le_pow₀ hm1) hR.fld_1307
  have h_step_714 : 1 ≤ g.expDef_36 L := by
    unfold aux_sym_6503.expDef_36
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le)
  have hβ : S ^ 31 ≤ g.β := by
    calc S ^ 31 ≤ S ^ κ := pow_le_pow_right₀ hS1 hκ
      _ ≤ (S * g.expDef_36 L) ^ κ := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) h_step_714
      _ ≤ g.β := hR.fld_2737
  have h_step_24868 : 1 ≤ S ^ 31 := one_le_pow₀ hS1
  have aux_sym_1391 : S ^ 31 ≤ g.auxDef_4211 L := by
    unfold aux_sym_6503.auxDef_4211
    exact le_trans hβ (le_mul_of_one_le_right g.fld_2271.le h_step_714)
  have aux_sym_5406 : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ hm1
  have h_step_40688 : S ^ 31 * (m : ℝ) ^ (40 * κ + 2) ≤ wd :=
    le_trans (mul_le_mul_of_nonneg_right aux_sym_1391 (by positivity)) hR.fld_1878
  have aux_sym_3668 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have h_step_45511 : 0 ≤ wd := le_trans (by positivity) h_step_40688
  have hwa : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left h_step_45511 aux_sym_3668
  refine ⟨hm, by linarith, h_step_20545, h_step_18002, ?_, ?_, ?_, hR.fld_46, ?_, g.fld_2681, hR.fld_1681, ?_, hS1⟩
  · rw [h_step_30459]; exact hR.aux_sym_10029
  · rw [h_step_30459]; exact hR.aux_sym_4136
  · calc (m : ℝ) ^ 5 ≤ (m : ℝ) ^ (40 * κ + 2) := pow_le_pow_right₀ hm1 (by omega)
      _ ≤ S ^ 31 * (m : ℝ) ^ (40 * κ + 2) := le_mul_of_one_le_left (by positivity) h_step_24868
      _ ≤ wd := h_step_40688
      _ ≤ _ := hwa
  · calc S ^ 31 ≤ S ^ 31 * (m : ℝ) ^ (40 * κ + 2) := le_mul_of_one_le_right (by positivity) aux_sym_5406
      _ ≤ wd := h_step_40688
      _ ≤ _ := hwa
  · exact le_trans (pow_le_pow_right₀ hm1 (by omega)) hR.fld_1307

theorem aux_le_lem_8038 {m A η c s e ℓ : ℝ} (hm : 10 ^ 6 ≤ m) (h_step_55556 : m ^ 6 ≤ A) (h_step_22744 : A ≤ 2 * m ^ 6)
    (h_step_25833 : 0 ≤ η) (hη : η * m ^ 40 ≤ 1) (hc0 : 0 ≤ c) (hc : c * m ^ 30 = 1) (hs : s ≤ c)
    (he : e ≤ c) (h_step_6812 : 0 ≤ ℓ) (hℓ : ℓ ≤ m) :
    (A * (2 + 4 * A * η) + 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ) * m ^ 4 ≤ A ^ 2 := by
  have hm1 : 1 ≤ m := le_trans (by norm_num) hm
  have hm0 : 0 ≤ m := by linarith
  have hA1 : 1 ≤ A := le_trans (one_le_pow₀ hm1) h_step_55556
  have h_step_37854 : 0 ≤ A := by linarith
  have h_step_12318 : 0 ≤ m ^ 4 := by positivity
  have h_step_504 : 6 * m ^ 4 ≤ A := by
    have aux_sym_3668 : 6 ≤ m ^ 2 := by nlinarith
    calc 6 * m ^ 4 ≤ m ^ 2 * m ^ 4 := by nlinarith
      _ = m ^ 6 := by ring
      _ ≤ A := h_step_55556
  have t1 : 2 * A * m ^ 4 ≤ A ^ 2 / 3 := by nlinarith [mul_le_mul_of_nonneg_left h_step_504 h_step_37854]
  have h_step_48463 : 12 ≤ m ^ 36 := le_trans (by linarith) (le_self_pow₀ hm1 (by norm_num))
  have h_step_29504 : η * m ^ 4 * 12 ≤ 1 := by
    have h1 : η * m ^ 4 * 12 ≤ η * m ^ 4 * m ^ 36 := mul_le_mul_of_nonneg_left h_step_48463 (by positivity)
    have h2 : η * m ^ 4 * m ^ 36 = η * m ^ 40 := by ring
    linarith
  have t2 : 4 * A ^ 2 * η * m ^ 4 ≤ A ^ 2 / 3 := by
    have hA2 : 0 ≤ A ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h_step_29504 hA2]
  have hsum : A * c + s + e ≤ 3 * (A * c) := by
    have : c ≤ A * c := le_mul_of_one_le_left hc0 hA1
    linarith
  have h_step_20545 : ℓ * m ^ 4 ≤ m ^ 5 := by
    calc ℓ * m ^ 4 ≤ m * m ^ 4 := mul_le_mul_of_nonneg_right hℓ h_step_12318
      _ = m ^ 5 := by ring
  have aux_sym_5044 : A ^ 3 ≤ 8 * m ^ 18 := by
    calc A ^ 3 ≤ (2 * m ^ 6) ^ 3 := pow_le_pow_left₀ h_step_37854 h_step_22744 3
      _ = 8 * m ^ 18 := by ring
  have h_step_18030 : 10 ^ 6 ≤ m ^ 7 := le_trans hm (le_self_pow₀ hm1 (by norm_num))
  have aux_sym_7610 : c * m ^ 23 * 10 ^ 6 ≤ 1 := by
    have h1 : c * m ^ 23 * 10 ^ 6 ≤ c * m ^ 23 * m ^ 7 := mul_le_mul_of_nonneg_left h_step_18030 (by positivity)
    have h2 : c * m ^ 23 * m ^ 7 = c * m ^ 30 := by ring
    linarith
  have h_step_2030 : A ^ 3 * c * m ^ 5 ≤ 8 * (c * m ^ 23) := by
    calc A ^ 3 * c * m ^ 5 ≤ 8 * m ^ 18 * c * m ^ 5 := by gcongr
      _ = 8 * (c * m ^ 23) := by ring
  have aux_sym_9222 : 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ * m ^ 4 ≤ A ^ 2 / 3 := by
    have aux_sym_9466 : 0 ≤ 10 ^ 4 * (A * A) ^ 2 := by positivity
    have h_step_43020 : 0 ≤ ℓ * m ^ 4 := by positivity
    calc 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ * m ^ 4
        = 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * (ℓ * m ^ 4) := by ring
      _ ≤ 10 ^ 4 * (A * A) ^ 2 * (3 * (A * c)) * m ^ 5 := by gcongr
      _ = 3 * 10 ^ 4 * A ^ 2 * (A ^ 3 * c * m ^ 5) := by ring
      _ ≤ 3 * 10 ^ 4 * A ^ 2 * (8 * (c * m ^ 23)) := by gcongr
      _ ≤ A ^ 2 / 3 := by nlinarith [sq_nonneg A]
  have e1 : (A * (2 + 4 * A * η) + 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ) * m ^ 4 =
      2 * A * m ^ 4 + 4 * A ^ 2 * η * m ^ 4 + 10 ^ 4 * (A * A) ^ 2 * (A * c + s + e) * ℓ * m ^ 4 := by ring
  rw [e1]
  linarith

theorem le_of_exp_lem_36 {κ aux_sym_6518 : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) (h_step_30784 : aux_sym_6518 ≤ κ) {U : ℝ} (h_step_23455 : 0 ≤ U)
    (hU : U ≤ ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η)) :
    0 ≤ (m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ aux_sym_6518 ∧
      ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ aux_sym_6518) ≤ G := by
  obtain ⟨hm, h_step_6812, h_step_20545, h_step_18002, h_step_55556, h_step_22744, h_step_47245, hG, -, -, -, -, -⟩ := aux_le_lem_3575 hR hκ
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have h_step_37854 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by positivity
  have ha0 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd := le_trans (by positivity) h_step_47245
  have aux_sym_9176 : (0 : ℝ) ≤ (200 * ℓ) ^ aux_sym_6518 := by positivity
  have hC : (200 * ℓ) ^ aux_sym_6518 ≤ (m : ℝ) := le_trans (pow_le_pow_right₀ h_step_18002 h_step_30784) hR.fld_581
  have aux_sym_4200 : Real.exp g.η ≤ 3 := by
    have h1 : Real.exp g.η ≤ Real.exp 1 := Real.exp_le_exp.mpr (le_trans g.fld_1681 (by norm_num))
    have h2 := Real.exp_one_lt_d9
    linarith
  have hU' : U ≤ ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) := by
    calc U ≤ ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) := hU
      _ ≤ ((2 ^ h : ℕ) : ℝ) * (1.3 * ((m : ℝ) ^ 2 * wd) * 3) := by gcongr
      _ ≤ ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) := by
          apply mul_le_mul_of_nonneg_left _ h_step_37854
          nlinarith
  have h_step_30142 : ℓ ≤ (m : ℝ) := by linarith
  have h_step_44469 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ h_step_6812 h_step_30142 2
    nlinarith
  have h_step_35697 : (0 : ℝ) ≤ (m : ℝ) * ℓ ^ 2 := by positivity
  refine ⟨add_nonneg (mul_nonneg h_step_35697 (by linarith)) (mul_nonneg (mul_nonneg h_step_37854 (by linarith)) aux_sym_9176), ?_⟩
  have h_step_41257 : ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) ≤ 4 * (m : ℝ) ^ 12 := by
    calc ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) ≤ (2 * (m : ℝ) ^ 6) * (2 * (m : ℝ) ^ 6) :=
          mul_le_mul h_step_22744 h_step_22744 h_step_37854 (by positivity)
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have h_step_256 : (m : ℝ) ^ 9 ≤ (m : ℝ) ^ 15 := pow_le_pow_right₀ hm1 (by norm_num)
  have h13 : (m : ℝ) ^ 13 ≤ (m : ℝ) ^ 15 := pow_le_pow_right₀ hm1 (by norm_num)
  have h_step_8262 : (m : ℝ) ^ 15 ≤ ((m : ℝ) ^ 2 * wd) ^ 3 := by
    calc (m : ℝ) ^ 15 = ((m : ℝ) ^ 5) ^ 3 := by ring
      _ ≤ ((m : ℝ) ^ 2 * wd) ^ 3 := pow_le_pow_left₀ (by positivity) h_step_47245 3
  have aux_sym_7472 : (m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) ≤
      (m : ℝ) ^ 3 * (((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) + 2 * ((m : ℝ) ^ 2 * wd)) :=
    mul_le_mul h_step_44469 (by linarith) (by linarith) (by positivity)
  have h_step_11017 : ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ aux_sym_6518 ≤
      ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (m : ℝ) :=
    mul_le_mul_of_nonneg_left hC (by positivity)
  calc ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (U + 2 * ((m : ℝ) ^ 2 * wd)) +
        ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ aux_sym_6518)
      ≤ ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 3 * (((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) +
          2 * ((m : ℝ) ^ 2 * wd)) + ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (m : ℝ)) := by
        gcongr
    _ = 4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) +
          2 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * ((2 ^ h : ℕ) : ℝ) +
          4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) := by ring
    _ ≤ 4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * (4 * (m : ℝ) ^ 12) +
          2 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 3 * (2 * (m : ℝ) ^ 6) +
          4 * ((m : ℝ) ^ 2 * wd) * (m : ℝ) * (4 * (m : ℝ) ^ 12) := by gcongr
    _ = 16 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 15) + 4 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 9) +
          16 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 13) := by ring
    _ ≤ 36 * (((m : ℝ) ^ 2 * wd) * (m : ℝ) ^ 15) := by
        have aux_sym_1340 := mul_le_mul_of_nonneg_left h_step_256 ha0
        have h_step_28134 := mul_le_mul_of_nonneg_left h13 ha0
        linarith
    _ ≤ 36 * (((m : ℝ) ^ 2 * wd) * ((m : ℝ) ^ 2 * wd) ^ 3) := by gcongr
    _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
        have : 0 ≤ ((m : ℝ) ^ 2 * wd) * ((m : ℝ) ^ 2 * wd) ^ 3 := by positivity
        nlinarith
    _ ≤ G := hG

theorem aux_le_lem_7629 {κ aux_sym_6518 : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) (h_step_30784 : aux_sym_6518 ≤ κ) {t : ℝ}
    (ht : t ≤ 4 * ((m : ℝ) ^ 2 * wd)) :
    ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) +
        ((2 ^ h : ℕ) : ℝ) * (((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ aux_sym_6518)) + S ^ 31 ≤
      ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * (4 * ((m : ℝ) ^ 2 * wd)) * (200 * ℓ) ^ (κ + 3) := by
  obtain ⟨hm, h_step_6812, h_step_20545, h_step_18002, h_step_55556, -, h_step_47245, -, h_step_49188, -, -, -, -⟩ := aux_le_lem_3575 hR hκ
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have ha0 : (0 : ℝ) ≤ (m : ℝ) ^ 2 * wd := le_trans (by positivity) h_step_47245
  have hA1 : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := le_trans (one_le_pow₀ hm1) h_step_55556
  have h_step_37854 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by linarith
  have h_step_30142 : ℓ ≤ (m : ℝ) := by linarith
  have h_step_44469 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ h_step_6812 h_step_30142 2
    nlinarith
  have h3 : (2 : ℝ) ≤ (m : ℝ) ^ 3 := le_trans (by linarith) (le_self_pow₀ hm1 (by norm_num))
  have h_step_46769 : 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 6 := by
    calc 2 * (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 * (m : ℝ) ^ 3 := by nlinarith
      _ = (m : ℝ) ^ 6 := by ring
  have h_step_35130 : (m : ℝ) * ℓ ^ 2 * 2 ≤ ((2 ^ h : ℕ) : ℝ) := by linarith
  have aux_sym_9197 : (1 : ℝ) ≤ (200 * ℓ) ^ aux_sym_6518 := one_le_pow₀ h_step_18002
  have hX : (200 * ℓ) ^ aux_sym_6518 * (200 * ℓ) ≤ (200 * ℓ) ^ (κ + 3) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ h_step_18002 (by omega)
  have h_step_15949 : 2 + 4 * (200 * ℓ) ^ aux_sym_6518 ≤ 4 * (200 * ℓ) ^ (κ + 3) := by
    have h_step_43020 : (40000 : ℝ) ≤ 200 * ℓ := by linarith [hR.fld_1188]
    have := mul_le_mul_of_nonneg_left h_step_43020 (by linarith : (0 : ℝ) ≤ (200 * ℓ) ^ aux_sym_6518)
    linarith
  have h_step_41257 : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) := by nlinarith
  have h_step_8246 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) := by positivity
  have t1 : ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) ≤
      ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) := by
    have := mul_le_mul_of_nonneg_right h_step_35130 ha0
    have e : ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * (2 * ((m : ℝ) ^ 2 * wd))) =
        ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) * ℓ ^ 2 * 2 * ((m : ℝ) ^ 2 * wd)) := by ring
    rw [e, mul_assoc (((2 ^ h : ℕ) : ℝ)) (((2 ^ h : ℕ) : ℝ))]
    exact mul_le_mul_of_nonneg_left this h_step_37854
  have t2 : ((2 ^ h : ℕ) : ℝ) * (((2 ^ h : ℕ) : ℝ) * (t * (200 * ℓ) ^ aux_sym_6518)) ≤
      ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) * (4 * (200 * ℓ) ^ aux_sym_6518) := by
    have := mul_le_mul_of_nonneg_right ht (by linarith : (0 : ℝ) ≤ (200 * ℓ) ^ aux_sym_6518)
    have h_step_37463 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left this h_step_37463
    nlinarith
  have aux_sym_9222 : S ^ 31 ≤ ((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 2 * wd) :=
    le_trans h_step_49188 (le_mul_of_one_le_left ha0 h_step_41257)
  have hfin := mul_le_mul_of_nonneg_left h_step_15949 h_step_8246
  nlinarith

theorem sqrt_le_lem_7 {κ : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {L m h k Y : ℕ} {ℓ S G wd : ℝ}
    (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) (hκ : 31 ≤ κ) {e₁ : ℝ}
    (he₁ : e₁ ≤ ((m : ℝ) ^ 30)⁻¹) :
    Real.sqrt (((2 ^ h : ℕ) : ℝ) * (2 + 4 * ((2 ^ h : ℕ) : ℝ) * g.η) +
        10 ^ 4 * (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) ^ 2 *
          (((2 ^ h : ℕ) : ℝ) * ((m : ℝ) ^ 30)⁻¹ + 1 / S + e₁) * ℓ) ≤
      ((m : ℝ) ^ 2)⁻¹ * Real.sqrt (((2 ^ h : ℕ) : ℝ) * ((2 ^ h : ℕ) : ℝ)) := by
  obtain ⟨hm, h_step_6812, h_step_20545, -, h_step_55556, h_step_22744, -, -, -, h_step_25833, hη, h_step_52864, hS1⟩ := aux_le_lem_3575 hR hκ
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h_step_37854 : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by positivity
  rw [Real.sqrt_mul_self h_step_37854]
  have h_step_12408 : 0 ≤ ((m : ℝ) ^ 2)⁻¹ * ((2 ^ h : ℕ) : ℝ) := by positivity
  rw [← Real.sqrt_sq h_step_12408]
  apply Real.sqrt_le_sqrt
  have h_step_18102 : (0 : ℝ) < (m : ℝ) ^ 30 := by positivity
  have h_step_37308 : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have hc : ((m : ℝ) ^ 30)⁻¹ * (m : ℝ) ^ 30 = 1 := inv_mul_cancel₀ h_step_18102.ne'
  have h_step_29504 : g.η * (m : ℝ) ^ 40 ≤ 1 := by
    calc g.η * (m : ℝ) ^ 40 ≤ ((m : ℝ) ^ 40)⁻¹ * (m : ℝ) ^ 40 := mul_le_mul_of_nonneg_right hη h_step_37308.le
      _ = 1 := inv_mul_cancel₀ h_step_37308.ne'
  have hs : 1 / S ≤ ((m : ℝ) ^ 30)⁻¹ := by
    rw [one_div]; exact inv_anti₀ h_step_18102 h_step_52864
  have h_step_20283 := aux_le_lem_8038 hm h_step_55556 h_step_22744 h_step_25833.le h_step_29504 (by positivity) hc hs he₁ h_step_6812
    (by linarith)
  have h_step_12318 : (0 : ℝ) < (m : ℝ) ^ 4 := by positivity
  have hsq : (((m : ℝ) ^ 2)⁻¹ * ((2 ^ h : ℕ) : ℝ)) ^ 2 = ((2 ^ h : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
    field_simp
  rw [hsq, le_div_iff₀ h_step_12318]
  exact h_step_20283

end aux_sym_9833.AuxNs1094
