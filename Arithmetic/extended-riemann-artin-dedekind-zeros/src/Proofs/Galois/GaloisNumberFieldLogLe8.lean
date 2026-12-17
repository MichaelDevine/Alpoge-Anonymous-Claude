module
public import Proofs.Galois.GaloisNumberFieldLogLe2

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824.AuxNs5669

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824 aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

namespace GaloisNumberFieldNs68

theorem log_sqrt_le_lem_28 {w : ℝ} (hw : 0 ≤ w) : Real.log (1 + w) ≤ 2 * Real.sqrt w := by
  have h1 : 0 < Real.sqrt (1 + w) := Real.sqrt_pos.mpr (by linarith)
  have h2 : Real.log (1 + w) = 2 * Real.log (Real.sqrt (1 + w)) := by
    rw [Real.log_sqrt (by linarith)]
    ring
  have h3 := Real.log_le_sub_one_of_pos h1
  have h4 : Real.sqrt (1 + w) ≤ 1 + Real.sqrt w := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hw, Real.sqrt_nonneg w]
  rw [h2]
  linarith

theorem log_le_lem_787 {w : ℝ} (hw : 0 ≤ w) : Real.log (1 + w) ^ 2 ≤ 4 * w := by
  have h1 := log_sqrt_le_lem_28 hw
  have h0 : 0 ≤ Real.log (1 + w) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 + w) ^ 2 ≤ (2 * Real.sqrt w) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : (2 * Real.sqrt w) ^ 2 = 4 * w := by
    rw [mul_pow, Real.sq_sqrt hw]
    ring
  linarith

theorem aux_le_lem_8524 {C₀ aux_sym_9065 R aux_sym_10112 Λ b : ℝ} (hC₀ : 0 < C₀) (h_step_18879 : 1 ≤ aux_sym_9065) (hR : 1 ≤ R) (h_step_13193 : 0 ≤ aux_sym_10112)
    (h_step_24673 : 0 ≤ Λ) (aux_sym_4153 : 1 ≤ aux_sym_10112 + 1 + Λ)
    (hb : b ≤ 2 * aux_sym_9065 * (aux_sym_10112 + R * Λ + 1 + 2 * C₀ * aux_sym_9065 * R * Λ ^ 2) + (R + 8 * C₀ * aux_sym_9065 * R)) :
    b ≤ (12 * C₀ + 7) * aux_sym_9065 ^ 2 * R * (aux_sym_10112 + 1 + Λ) ^ 2 := by
  set a := aux_sym_10112 + 1 + Λ with ha
  have h_step_37978 : aux_sym_10112 ≤ a := by linarith only [ha, h_step_24673]
  have h_step_19756 : Λ ≤ a := by linarith only [ha, h_step_13193]
  have h_step_12408 : 0 ≤ R := by linarith only [hR]
  have h_step_35407 : 0 ≤ aux_sym_9065 := by linarith only [h_step_18879]
  have ha0 : 0 ≤ a := by linarith only [aux_sym_4153]
  set q := aux_sym_9065 ^ 2 * R * a ^ 2 with hq
  have hA : a ≤ a ^ 2 := by nlinarith only [aux_sym_4153]
  have hcc : aux_sym_9065 ≤ aux_sym_9065 ^ 2 := by nlinarith only [h_step_18879]
  have hm : aux_sym_9065 * a ≤ aux_sym_9065 ^ 2 * a ^ 2 := mul_le_mul hcc hA ha0 (sq_nonneg aux_sym_9065)
  have h_step_14299 : aux_sym_9065 ^ 2 * a ^ 2 ≤ q := by
    have e : q = (aux_sym_9065 ^ 2 * a ^ 2) * R := by rw [hq]; ring
    rw [e]
    exact le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hR
  have hca : aux_sym_9065 * a ≤ q := hm.trans h_step_14299
  have h_step_50650 : aux_sym_9065 * R * a ≤ q := by
    have e1 : aux_sym_9065 * R * a = R * (aux_sym_9065 * a) := by ring
    have e2 : q = R * (aux_sym_9065 ^ 2 * a ^ 2) := by rw [hq]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hm h_step_12408
  have t1 : aux_sym_9065 * aux_sym_10112 ≤ q := (mul_le_mul_of_nonneg_left h_step_37978 h_step_35407).trans hca
  have t2 : aux_sym_9065 * R * Λ ≤ q := (mul_le_mul_of_nonneg_left h_step_19756 (mul_nonneg h_step_35407 h_step_12408)).trans h_step_50650
  have aux_sym_9222 : aux_sym_9065 ≤ q := (le_mul_of_one_le_right h_step_35407 aux_sym_4153).trans hca
  have aux_sym_8421 : aux_sym_9065 ^ 2 * R * Λ ^ 2 ≤ q :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_step_24673 h_step_19756 2) (mul_nonneg (sq_nonneg _) h_step_12408)
  have aux_sym_7625 : aux_sym_9065 * R ≤ q := (le_mul_of_one_le_right (mul_nonneg h_step_35407 h_step_12408) aux_sym_4153).trans h_step_50650
  have aux_sym_9739 : R ≤ q := (le_mul_of_one_le_left h_step_12408 h_step_18879).trans aux_sym_7625
  have aux_sym_1746 := mul_le_mul_of_nonneg_left aux_sym_8421 hC₀.le
  have h_step_44757 := mul_le_mul_of_nonneg_left aux_sym_7625 hC₀.le
  have e : 2 * aux_sym_9065 * (aux_sym_10112 + R * Λ + 1 + 2 * C₀ * aux_sym_9065 * R * Λ ^ 2) + (R + 8 * C₀ * aux_sym_9065 * R) =
      2 * (aux_sym_9065 * aux_sym_10112) + 2 * (aux_sym_9065 * R * Λ) + 2 * aux_sym_9065 + 4 * (C₀ * (aux_sym_9065 ^ 2 * R * Λ ^ 2)) + R +
        8 * (C₀ * (aux_sym_9065 * R)) := by ring
  have e' : (12 * C₀ + 7) * aux_sym_9065 ^ 2 * R * a ^ 2 = 12 * (C₀ * q) + 7 * q := by rw [hq]; ring
  rw [e']
  rw [e] at hb
  linarith only [hb, t1, t2, aux_sym_9222, aux_sym_1746, aux_sym_9739, h_step_44757]

end GaloisNumberFieldNs68

open GaloisNumberFieldNs68 in
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] in
theorem log_le_lem_876 : ∃ C : ℝ, 1 ≤ C ∧ ∀ (h : AuxStruct6 L) (aux_sym_9065 : ℝ) (m0 : ℕ), AuxNs263 h aux_sym_9065 m0 →
    ∀ (p : aux_sym_360 L) (s : AuxNs343 h p) (x : h.W.M.F) (R B aux_sym_8736 δ : ℝ), 1 ≤ R → 0 < δ → δ ≤ 1 →
      s.aux_sym_272 ≤ aux_sym_8736 → h.IsRat x R (B + R * Real.log (2 * R * (1 + h.logCardDef_9 p * aux_sym_8736) / δ)) →
      aux_sym_2804 (aux_sym_10645 x) * (1 + h.logCardDef_9 p * aux_sym_8736) ≤ δ →
      (h.aux_sym_195 p).b ((auxDef_8594 h.toExt).φ x) s.aux_sym_283 ≤
        C * aux_sym_9065 ^ 2 * R * (max B 0 + 1 + Real.log (2 * R * (1 + aux_sym_8736) / δ)) ^ 2 := by
  obtain ⟨C₀, hC₀, H⟩ := log_le_lem_862 (L := L)
  refine ⟨12 * C₀ + 7, by linarith only [hC₀], ?_⟩
  intro h aux_sym_9065 m0 hL p s x R B aux_sym_8736 δ hR hδ hδ1 hlen hx h_step_14260
  set w := h.logCardDef_9 p with h_step_1823
  have aux_sym_10160 : 100 ≤ aux_sym_9065 := hL.hundred
  have h_step_35407 : 0 ≤ aux_sym_9065 := by linarith only [aux_sym_10160]
  have h_step_12408 : 0 ≤ R := by linarith only [hR]
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card h.D :=
    Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr h.b.index_nonempty)
  have hdc : (Fintype.card h.D : ℝ) ≤ aux_sym_9065 := hL.aux_sym_2988
  have hP2 : (2 : ℝ) ≤ (p.1.P : ℕ) := by exact_mod_cast p.1.P.2.two_le
  have h_step_660 : Real.log 2 ≤ Real.log (p.1.P : ℕ) := Real.log_le_log (by norm_num) hP2
  have h_step_11388 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith only [this]
  have h_step_40688 : w = Real.log (p.1.P : ℕ) / Fintype.card h.D := rfl
  have aux_sym_6653 : (0 : ℝ) < Fintype.card h.D := by linarith only [aux_sym_1538]
  have hw0 : 0 < w := by
    rw [h_step_40688]
    exact div_pos (by linarith only [h_step_11388, h_step_660]) aux_sym_6653
  have hwc : 1 ≤ 2 * aux_sym_9065 * w := by
    rw [h_step_40688, mul_div_assoc', le_div_iff₀ aux_sym_6653]
    have := mul_le_mul_of_nonneg_left (le_of_lt (h_step_11388.trans_le h_step_660)) h_step_35407
    linarith only [this, hdc]
  have hlen0 : 0 ≤ s.aux_sym_272 := s.aux_sym_596
  have h_step_8066 : 0 ≤ aux_sym_8736 := le_trans hlen0 hlen
  have h_step_5004 : 0 ≤ w * aux_sym_8736 := mul_nonneg hw0.le h_step_8066
  have h_step_19242 : 0 ≤ w * s.aux_sym_272 := mul_nonneg hw0.le hlen0
  have hwl : w * s.aux_sym_272 ≤ w * aux_sym_8736 := mul_le_mul_of_nonneg_left hlen hw0.le
  have h_step_52342 : aux_sym_2804 (aux_sym_10645 x) * (1 + w * s.aux_sym_272) ≤ 1 := by
    have aux_sym_1930 : 0 ≤ aux_sym_2804 (aux_sym_10645 x) := aux_sym_6881 _
    have h2 : aux_sym_2804 (aux_sym_10645 x) * (1 + w * s.aux_sym_272) ≤ aux_sym_2804 (aux_sym_10645 x) * (1 + w * aux_sym_8736) :=
      mul_le_mul_of_nonneg_left (by linarith only [hwl]) aux_sym_1930
    linarith only [h2, h_step_14260, hδ1]
  have key := H h aux_sym_9065 m0 hL p s x R _ hx hR h_step_52342
  set Λ := Real.log (2 * R * (1 + aux_sym_8736) / δ) with h_step_34381
  set ℓ := Real.log (1 + w) with h_step_44228
  set l1 := Real.log (2 * R * (1 + w * aux_sym_8736) / δ) with h_step_12078
  set aux_sym_1247 := Real.log (2 * R * (1 + w * s.aux_sym_272)) with h_step_22273
  have h_step_29924 : R ≤ R * (1 + aux_sym_8736) := le_mul_of_one_le_right h_step_12408 (by linarith only [h_step_8066])
  have h_step_32894 : 2 ≤ 2 * R * (1 + aux_sym_8736) / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith only [h_step_29924, hδ1, hR]
  have h_step_24673 : 0 ≤ Λ := Real.log_nonneg (by linarith only [h_step_32894])
  have h_step_6812 : 0 ≤ ℓ := Real.log_nonneg (by linarith only [hw0])
  have h_step_17108 : ℓ ≤ w := by
    have := Real.log_le_sub_one_of_pos (by linarith only [hw0] : (0 : ℝ) < 1 + w)
    linarith only [this]
  have h_step_44469 : ℓ ^ 2 ≤ 4 * w := log_le_lem_787 hw0.le
  have h_step_55469 : 0 < 2 * R * (1 + w * aux_sym_8736) := by nlinarith only [h_step_5004, hR]
  have aux_sym_2961 : l1 ≤ Λ + ℓ := by
    rw [h_step_12078, h_step_34381, h_step_44228, ← Real.log_mul (by linarith only [h_step_32894]) (by linarith only [hw0])]
    apply Real.log_le_log (div_pos h_step_55469 hδ)
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ]
    have : 0 ≤ 2 * R * (w + aux_sym_8736) := mul_nonneg (by linarith only [hR]) (by linarith only [hw0, h_step_8066])
    nlinarith only [this]
  have h_step_9755 : 1 ≤ 2 * R * (1 + w * s.aux_sym_272) := by
    have : 0 ≤ R * (w * s.aux_sym_272) := mul_nonneg h_step_12408 h_step_19242
    nlinarith only [this, hR]
  have h_step_42120 : 0 ≤ aux_sym_1247 := Real.log_nonneg h_step_9755
  have h_step_18308 : aux_sym_1247 ≤ l1 := by
    apply Real.log_le_log (by linarith only [h_step_9755])
    rw [le_div_iff₀ hδ]
    have h3 := mul_le_mul_of_nonneg_left hwl (by linarith only [hR] : (0 : ℝ) ≤ 2 * R)
    have h4 : 0 ≤ 2 * R * (1 + w * s.aux_sym_272) * (1 - δ) :=
      mul_nonneg (by linarith only [h_step_9755]) (by linarith only [hδ1])
    nlinarith only [h3, h4]
  have h_step_15894 : aux_sym_1247 ^ 2 ≤ 2 * Λ ^ 2 + 8 * w := by
    have h1 : aux_sym_1247 ^ 2 ≤ (Λ + ℓ) ^ 2 := pow_le_pow_left₀ h_step_42120 (h_step_18308.trans aux_sym_2961) 2
    nlinarith only [h1, sq_nonneg (Λ - ℓ), h_step_44469]
  have h_step_44554 : B ≤ max B 0 := le_max_left _ _
  have h_step_13193 : 0 ≤ max B 0 := le_max_right _ _
  set b := (h.aux_sym_195 p).b ((auxDef_8594 h.toExt).φ x) s.aux_sym_283 with h_step_42297
  have h_step_45180 : 0 ≤ C₀ * aux_sym_9065 * R := mul_nonneg (mul_nonneg hC₀.le h_step_35407) h_step_12408
  have h_step_33655 : 0 ≤ max B 0 + R * Λ + 1 + 2 * C₀ * aux_sym_9065 * R * Λ ^ 2 := by
    have h1 : 0 ≤ R * Λ := mul_nonneg h_step_12408 h_step_24673
    have h2 : 0 ≤ C₀ * aux_sym_9065 * R * Λ ^ 2 := mul_nonneg h_step_45180 (sq_nonneg _)
    linarith only [h1, h2, h_step_13193]
  have hwb : w * b ≤ (max B 0 + R * Λ + 1 + 2 * C₀ * aux_sym_9065 * R * Λ ^ 2) + w * (R + 8 * C₀ * aux_sym_9065 * R) := by
    have e1 : R * l1 ≤ R * Λ + R * w := by
      have h1 : l1 ≤ Λ + w := by linarith only [aux_sym_2961, h_step_17108]
      have h2 := mul_le_mul_of_nonneg_left h1 h_step_12408
      linarith only [h2, mul_add R Λ w]
    have e2 : C₀ * aux_sym_9065 * R * aux_sym_1247 ^ 2 ≤ C₀ * aux_sym_9065 * R * (2 * Λ ^ 2 + 8 * w) :=
      mul_le_mul_of_nonneg_left h_step_15894 h_step_45180
    nlinarith only [key, e1, e2, h_step_44554]
  have aux_sym_7917 : b ≤ 2 * aux_sym_9065 * (max B 0 + R * Λ + 1 + 2 * C₀ * aux_sym_9065 * R * Λ ^ 2) + (R + 8 * C₀ * aux_sym_9065 * R) := by
    have h1 := le_mul_of_one_le_left h_step_33655 hwc
    have h2 : w * b ≤ w * (2 * aux_sym_9065 * (max B 0 + R * Λ + 1 + 2 * C₀ * aux_sym_9065 * R * Λ ^ 2) +
        (R + 8 * C₀ * aux_sym_9065 * R)) := by nlinarith only [hwb, h1]
    exact le_of_mul_le_mul_left h2 hw0
  have h_step_18879 : 1 ≤ aux_sym_9065 := by linarith only [aux_sym_10160]
  have aux_sym_4153 : 1 ≤ max B 0 + 1 + Λ := by linarith only [h_step_13193, h_step_24673]
  exact aux_le_lem_8524 hC₀ h_step_18879 hR h_step_13193 h_step_24673 aux_sym_4153 aux_sym_7917

end aux_sym_10207.AuxNs1824.AuxNs5669
