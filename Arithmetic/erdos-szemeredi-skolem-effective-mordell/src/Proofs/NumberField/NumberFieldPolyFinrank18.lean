import Proofs.Polynomial.PolyComplexNormNe
import Proofs.Polynomial.PolyComplexNorm3
import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq13
import Proofs.Polynomial.PolyComplexFinset2
import Proofs.Polynomial.PolyComplexFinsetNeZero
import Proofs.Polynomial.PolyComplexTendstoEq6
import Proofs.Polynomial.PolyComplexNormLe7
import Proofs.Polynomial.PolyComplexSum
import Proofs.NumberField.NumberFieldPolyFinrank10

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

section Bounded

variable {K : Type} [Field K]

theorem aux_lem_21408 {X Y : ℝ} {x y : K} (hx : ringHomComplexNormDef_2 X x)
    (hy : ringHomComplexNormDef_2 Y y) : ringHomComplexNormDef_2 (X * Y) (x * y) :=
  ⟨hx.1.mul hy.1, fun σ => by
    rw [map_mul, norm_mul]
    exact mul_le_mul (hx.2 σ) (hy.2 σ) (norm_nonneg _) ((norm_nonneg _).trans (hx.2 σ))⟩

theorem aux_lem_27136 {X Y : ℝ} {x y : K} (hx : ringHomComplexNormDef_2 X x)
    (hy : ringHomComplexNormDef_2 Y y) : ringHomComplexNormDef_2 (X + Y) (x + y) :=
  ⟨hx.1.add hy.1, fun σ => by
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hx.2 σ) (hy.2 σ))⟩

theorem aux_lem_29498 {X Y : ℝ} {x y : K} (hx : ringHomComplexNormDef_2 X x)
    (hy : ringHomComplexNormDef_2 Y y) : ringHomComplexNormDef_2 (X + Y) (x - y) :=
  ⟨hx.1.sub hy.1, fun σ => by
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hx.2 σ) (hy.2 σ))⟩

theorem aux_lem_21390 {X : ℝ} {x : K} (hx : ringHomComplexNormDef_2 X x) (n : ℕ) :
    ringHomComplexNormDef_2 (X ^ n) (x ^ n) :=
  ⟨hx.1.pow n, fun σ => by
    rw [map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx.2 σ) n⟩

variable [NumberField K]

theorem norm_le_of_finrank_ring_hom_lem (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d) {X Y : ℝ}
    {x y : K} (hX : 1 ≤ X) (hx : ringHomComplexNormDef_2 X x) (hx0 : x ≠ 0)
    (hy : ringHomComplexNormDef_2 Y y) (hy0 : y ≠ 0) : (X ^ d * Y)⁻¹ ≤ ‖σ x / σ y‖ := by
  have h_step_10138 : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have hY : 0 < Y := h_step_10138.trans_le (hy.2 σ)
  have h_step_37235 : (X ^ d)⁻¹ ≤ ‖σ x‖ :=
    (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hX hd)).trans
      (finrank_norm_le_of_number_field_lem_7 σ hX hx hx0)
  have h_step_17675 : Y⁻¹ * ‖σ y‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ hY, mul_one]
    exact hy.2 σ
  rw [norm_div, le_div_iff₀ h_step_10138, mul_inv, mul_assoc]
  calc (X ^ d)⁻¹ * (Y⁻¹ * ‖σ y‖) ≤ (X ^ d)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h_step_17675 (inv_nonneg.mpr (pow_nonneg (by linarith) d))
    _ = (X ^ d)⁻¹ := mul_one _
    _ ≤ ‖σ x‖ := h_step_37235

theorem norm_le_of_finrank_ring_hom_lem_2 (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d) {X Y : ℝ}
    {x y : K} (hY : 1 ≤ Y) (hx : ringHomComplexNormDef_2 X x) (hy : ringHomComplexNormDef_2 Y y)
    (hy0 : y ≠ 0) : ‖σ x / σ y‖ ≤ X * Y ^ d := by
  have h_step_10138 : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have h_step_53363 : 0 < Y ^ d := pow_pos (by linarith) d
  have h_step_54353 : 0 ≤ X := (norm_nonneg _).trans (hx.2 σ)
  have hy' : (Y ^ d)⁻¹ ≤ ‖σ y‖ :=
    (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hY hd)).trans
      (finrank_norm_le_of_number_field_lem_7 σ hY hy hy0)
  rw [norm_div, div_le_iff₀ h_step_10138]
  calc ‖σ x‖ ≤ X := hx.2 σ
    _ = X * Y ^ d * (Y ^ d)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ h_step_53363.ne', mul_one]
    _ ≤ X * Y ^ d * ‖σ y‖ := mul_le_mul_of_nonneg_left hy' (mul_nonneg h_step_54353 h_step_53363.le)

theorem aux_le_lem_1862 {X Y T : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h_step_1663 : X ≤ T) (h_step_27748 : Y ≤ T)
    (d : ℕ) : X ^ d * Y ≤ T ^ (d + 1) := by
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ hX h_step_1663 d) h_step_27748 hY (pow_nonneg (hX.trans h_step_1663) d)

theorem norm_le_of_finrank_ring_hom_lem_3 (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d)
    {X Y T : ℝ} {x y : K} (hX : 1 ≤ X) (h_step_1663 : X ≤ T) (h_step_27748 : Y ≤ T)
    (hx : ringHomComplexNormDef_2 X x) (hx0 : x ≠ 0) (hy : ringHomComplexNormDef_2 Y y) (hy0 : y ≠ 0) :
    (T ^ (d + 1))⁻¹ ≤ ‖σ x / σ y‖ := by
  have h_step_10138 : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have hY : 0 < Y := h_step_10138.trans_le (hy.2 σ)
  exact (inv_anti₀ (mul_pos (pow_pos (by linarith) d) hY)
    (aux_le_lem_1862 (by linarith) hY.le h_step_1663 h_step_27748 d)).trans
      (norm_le_of_finrank_ring_hom_lem σ hd hX hx hx0 hy hy0)

end Bounded

theorem aux_le_lem_4458 {X : ℝ} (hX : 0 < X) (n : ℕ) : 1 / (X + 1) ^ n ≤ (X ^ n)⁻¹ := by
  rw [one_div]
  exact inv_anti₀ (pow_pos hX n) (pow_le_pow_left₀ hX.le (by linarith) n)

theorem number_field_finrank_ne_zero_of_poly_lem {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hrec : IsRecurrenceInternal k H a u) {r : ℕ} (hr : r < skolemPeriod_2 k) {s : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} (aux_sym_4336 : IsClassFormInternal u (skolemPeriod_2 k) r β Q) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (D : K),
      Module.finrank ℚ K ≤ k.factorial ∧ D ≠ 0 ∧
      ringHomComplexNormDef_2 ((auxDef_1235 k H : ℝ) + 1) D ∧
      ∀ i, ∃ t : K, σ t = β i ∧ ringHomComplexNormDef_2 ((auxDef_1235 k H : ℝ) + 1) t ∧
        ∀ n, ∃ y : K, ringHomComplexNormDef_2 ((auxDef_1235 k H : ℝ) + 1) y ∧
          (Q i).coeff n = σ y / σ D := by
  obtain ⟨K, h_step_43354, iN, σ, -, aux_sym_8921, -, h_step_22216⟩ :=
    aux_lem_20881 k H a u hrec
  obtain ⟨s', β', Q', D, hD0, h_step_46571, h_step_27026, hQb, h_step_13940⟩ := h_step_22216 r hr
  have hle : ((auxDef_1235 k H : ℕ) : ℝ) ≤ (auxDef_1235 k H : ℝ) + 1 := by
    linarith
  refine ⟨K, h_step_43354, iN, σ, D, aux_sym_8921, hD0, aux_lem_14782 hle h_step_46571, fun i => ?_⟩
  obtain ⟨i', hβ', hQ'⟩ := eq_of_poly_complex_lem_2 aux_lem_21004 aux_sym_4336 h_step_13940 i
  have h_step_17230 : σ (β' i') = β i := hβ'
  have h_step_16455 : C (σ D)⁻¹ * (Q' i').map σ = Q i := hQ'
  refine ⟨β' i', h_step_17230, aux_lem_14782 hle (h_step_27026 i'), fun n =>
    ⟨(Q' i').coeff n, aux_lem_14782 hle (hQb i' n), ?_⟩⟩
  rw [← h_step_16455, coeff_C_mul, coeff_map, inv_mul_eq_div]

theorem aux_lem_32426 :
    polyComplexNormDef_9 (fun k H => (auxDef_1235 k H + 1) ^ (k.factorial + 1))
      (fun k H => 2 * (auxDef_1235 k H + 1) ^ (k.factorial + 1))
      (fun k H => 2 * (auxDef_1235 k H + 1) ^ (k.factorial + 1))
      (fun k H => (5 * (auxDef_1235 k H + 1)) ^ (2 * (k.factorial + 1)))
      (fun k H => (3 * (auxDef_1235 k H + 1)) ^ (k.factorial + 1)) := by
  intro k H a' u hrec r hr s β Q aux_sym_4336 hD aux_sym_9539 hst h_step_42921
  have hcan := aux_lem_12124 aux_lem_21004 aux_lem_10684
  obtain ⟨-, hq, aux_sym_446⟩ := hcan k H a' u hrec r hr s β Q aux_sym_4336
  have hs : 0 < s := (lt_of_poly_complex_lem aux_sym_4336.2.1 hD).1
  obtain ⟨i₀, hi₀, h_step_3290⟩ := aux_lem_2327 k H a' u hrec r hr s β Q aux_sym_4336 hs h_step_42921
  obtain ⟨he, j, hj, aux_sym_1391, h_step_53498⟩ :=
    aux_lem_14054 hcan k H a' u hrec r hr s β Q aux_sym_4336 hs hst h_step_42921
  obtain ⟨j', -, h_step_50398, h_step_38824, hb1, hA, aux_sym_2961, hlr, h_step_45126⟩ :=
    complex_norm_ne_zero_of_poly_lem_2 aux_sym_4336.1 hq aux_sym_446 hi₀ h_step_3290 hj aux_sym_1391 h_step_53498 he hD aux_sym_9539 hst h_step_42921
  obtain ⟨K, h_step_43354, iN, σ, D, aux_sym_8921, hD0, h_step_46571, h_step_15124⟩ := number_field_finrank_ne_zero_of_poly_lem hrec hr aux_sym_4336
  set M : ℝ := (auxDef_1235 k H : ℝ) + 1 with h_step_20107
  have hM : 1 ≤ M := by
    rw [h_step_20107]
    linarith [(Nat.cast_nonneg (auxDef_1235 k H) : (0 : ℝ) ≤ _)]
  have aux_sym_7333 : 0 < M := by linarith
  obtain ⟨p, hp, hpb, hcp⟩ := h_step_15124 i₀
  obtain ⟨t, ht, aux_sym_8993, hct⟩ := h_step_15124 j
  obtain ⟨-, -, -, h_step_19795⟩ := h_step_15124 j'
  obtain ⟨a1, h_step_18512, aux_sym_4153⟩ := hcp 1
  obtain ⟨a0, h_step_18834, ha0⟩ := hcp 0
  obtain ⟨x1, h_step_16315, hx1⟩ := hct 1
  obtain ⟨x0, h_step_345, hx0⟩ := hct 0
  obtain ⟨aux_sym_2778, h_step_1907, hy1⟩ := h_step_19795 1
  obtain ⟨aux_sym_3129, h_step_54601, hy0⟩ := h_step_19795 0
  have h_step_22761 : σ D ≠ 0 := (map_ne_zero σ).mpr hD0
  have hp0 : p ≠ 0 := fun h => aux_sym_4336.2.1 i₀ (by rw [← hp, h, map_zero])
  have h_step_11501 : σ p ≠ 0 := (map_ne_zero σ).mpr hp0
  have h_step_24185 : starRingEnd ℂ ((Q j).coeff 1) = σ aux_sym_2778 / σ D := by rw [← hy1, h_step_50398, coeff_map]
  have h_step_3839 : starRingEnd ℂ ((Q j).coeff 0) = σ aux_sym_3129 / σ D := by rw [← hy0, h_step_50398, coeff_map]
  have aux_sym_6739 : ∀ n, ((Q i₀).coeff n).im = 0 := fun n => by
    have h := congrArg (fun P => P.coeff n) h_step_38824
    simp only [coeff_map] at h
    have h2 := congrArg Complex.im h
    rw [Complex.conj_im] at h2
    linarith
  set A := ((Q i₀).coeff 1).re with h_step_53407
  set z : ℂ := -2 * starRingEnd ℂ ((Q j).coeff 1) / (A : ℂ) with h_step_4499
  set c : ℂ := (Q j).coeff 0 * z with h_step_47321
  obtain ⟨aux_sym_10234, h_step_51935, h_step_56076, h_step_19888⟩ := h_step_45126 A z c rfl rfl rfl
  have h_step_30459 : (A : ℂ) = σ a1 / σ D := by
    rw [← aux_sym_4153]
    exact Complex.ext (by simp [h_step_53407]) (by simp [aux_sym_6739 1])
  have h_step_40696 : a1 ≠ 0 := fun h => by
    rw [h, map_zero, zero_div] at h_step_30459
    exact h_step_51935.ne' (Complex.ofReal_eq_zero.mp h_step_30459)
  have h_step_34549 : σ a1 ≠ 0 := (map_ne_zero σ).mpr h_step_40696
  have h_step_40006 : x1 ≠ 0 := fun h => hb1 (by rw [hx1, h, map_zero, zero_div])
  have h_step_42983 : ‖(Q j).coeff 1‖ ≤ M ^ (k.factorial + 1) := by
    rw [hx1, pow_succ']
    exact norm_le_of_finrank_ring_hom_lem_2 σ aux_sym_8921 hM h_step_16315 h_step_46571 hD0
  have h_step_44805 : ‖(Q j).coeff 0‖ ≤ M ^ (k.factorial + 1) := by
    rw [hx0, pow_succ']
    exact norm_le_of_finrank_ring_hom_lem_2 σ aux_sym_8921 hM h_step_345 h_step_46571 hD0
  have aux_sym_7077 : ‖c‖ = ‖(Q j).coeff 0‖ := by rw [h_step_47321, norm_mul, aux_sym_10234, mul_one]
  have hMp : 0 < M ^ (k.factorial + 1) := pow_pos aux_sym_7333 _
  refine ⟨β j / (aux_sym_10675 β : ℂ), z, A, -2 * c.im, -2 * c.re,
    ((Q i₀).coeff 0).re + 2 * c.re, aux_sym_2961, aux_sym_10234, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h_step_19888⟩
  ·
    push_cast
    rw [← h_step_20107]
    have aux_sym_8976 : (M ^ (k.factorial + 1))⁻¹ ≤ ‖(Q j).coeff 1‖ := by
      rw [hx1]
      exact norm_le_of_finrank_ring_hom_lem_3 σ aux_sym_8921 hM le_rfl le_rfl h_step_16315 h_step_40006 h_step_46571 hD0
    calc 1 / (M ^ (k.factorial + 1) + 1) ≤ (M ^ (k.factorial + 1))⁻¹ := by
          rw [one_div]
          exact inv_anti₀ hMp (by linarith)
      _ ≤ ‖(Q j).coeff 1‖ := aux_sym_8976
      _ ≤ A := by rw [hA]; linarith [norm_nonneg ((Q j).coeff 1)]
  · push_cast
    rw [← h_step_20107, hA]
    linarith
  · push_cast
    rw [← h_step_20107]
    calc |-2 * c.im| = 2 * |c.im| := by rw [abs_mul]; norm_num
      _ ≤ 2 * ‖c‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm c) (by norm_num)
      _ ≤ 2 * M ^ (k.factorial + 1) := by rw [aux_sym_7077]; linarith
  · push_cast
    rw [← h_step_20107]
    calc |-2 * c.re| = 2 * |c.re| := by rw [abs_mul]; norm_num
      _ ≤ 2 * ‖c‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm c) (by norm_num)
      _ ≤ 2 * M ^ (k.factorial + 1) := by rw [aux_sym_7077]; linarith
  ·
    intro q hq
    push_cast
    rw [← h_step_20107]
    have hlq : (β j / (aux_sym_10675 β : ℂ)) ^ q - 1 = σ (t ^ q - p ^ q) / σ (p ^ q) := by
      rw [← hi₀, ← hp, ← ht, map_sub, map_pow, map_pow, div_pow,
        div_sub_one (pow_ne_zero _ h_step_11501)]
    have htp : t ^ q - p ^ q ≠ 0 := fun h => hlr q hq (by
      rw [← sub_eq_zero, hlq, h, map_zero, zero_div])
    have hMq : 1 ≤ M ^ q := one_le_pow₀ hM
    have h3 : (3 : ℝ) ≤ 3 ^ q := le_self_pow₀ (by norm_num) hq.ne'
    have h_step_1663 : M ^ q + M ^ q ≤ (3 * M) ^ q := by
      rw [mul_pow]
      nlinarith
    have h_step_27748 : M ^ q ≤ (3 * M) ^ q := pow_le_pow_left₀ aux_sym_7333.le (by linarith) q
    have hb := norm_le_of_finrank_ring_hom_lem_3 σ aux_sym_8921 (by linarith) h_step_1663 h_step_27748
      (aux_lem_29498 (aux_lem_21390 aux_sym_8993 q) (aux_lem_21390 hpb q))
      htp (aux_lem_21390 hpb q) (pow_ne_zero q hp0)
    have e : ((3 * M) ^ q) ^ (k.factorial + 1) = ((3 * M) ^ (k.factorial + 1)) ^ q := by
      rw [← pow_mul, ← pow_mul, mul_comm q]
    rw [← hlq, e] at hb
    exact (aux_le_lem_4458 (pow_pos (by linarith) _) q).trans hb
  ·
    intro m aux_sym_8036
    push_cast
    rw [← h_step_20107]
    have hlm : (β j / (aux_sym_10675 β : ℂ)) ^ m - z =
        σ (t ^ m * a1 + (aux_sym_2778 + aux_sym_2778) * p ^ m) / σ (p ^ m * a1) := by
      rw [h_step_4499, h_step_24185, h_step_30459, ← hi₀, ← hp, ← ht]
      simp only [map_add, map_mul, map_pow, div_pow]
      field_simp
      ring
    have hnum : t ^ m * a1 + (aux_sym_2778 + aux_sym_2778) * p ^ m ≠ 0 := fun h => aux_sym_8036 (by
      rw [← sub_eq_zero, hlm, h, map_zero, zero_div])
    have h_step_24035 : 1 ≤ M ^ m := one_le_pow₀ hM
    have h3 : (3 : ℝ) ≤ 3 ^ (m + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero m)
    have h_step_1663 : M ^ m * M + (M + M) * M ^ m ≤ (3 * M) ^ (m + 1) := by
      rw [mul_pow, pow_succ M m]
      nlinarith [mul_le_mul_of_nonneg_right h3 (mul_pos (pow_pos aux_sym_7333 m) aux_sym_7333).le]
    have h_step_27748 : M ^ m * M ≤ (3 * M) ^ (m + 1) := by
      rw [← pow_succ]
      exact pow_le_pow_left₀ aux_sym_7333.le (by linarith) _
    have hb := norm_le_of_finrank_ring_hom_lem_3 σ aux_sym_8921 (by nlinarith) h_step_1663 h_step_27748
      (aux_lem_27136
        (aux_lem_21408 (aux_lem_21390 aux_sym_8993 m) h_step_18512)
        (aux_lem_21408 (aux_lem_27136 h_step_1907 h_step_1907)
          (aux_lem_21390 hpb m)))
      hnum (aux_lem_21408 (aux_lem_21390 hpb m) h_step_18512)
      (mul_ne_zero (pow_ne_zero m hp0) h_step_40696)
    have e : ((3 * M) ^ (m + 1)) ^ (k.factorial + 1) =
        ((3 * M) ^ (k.factorial + 1)) ^ (m + 1) := by
      rw [← pow_mul, ← pow_mul, mul_comm (m + 1)]
    rw [← hlm, e] at hb
    exact (aux_le_lem_4458 (pow_pos (by linarith) _) (m + 1)).trans hb
  ·
    rcases h_step_56076 with hneg | aux_sym_6647
    · left
      push_cast
      rw [← h_step_20107]
      have h_step_10447 : ((((Q i₀).coeff 0).re : ℝ) : ℂ) = (Q i₀).coeff 0 :=
        Complex.ext (by simp) (by simp [aux_sym_6739 0])
      have h_step_43559 : starRingEnd ℂ z = -2 * (Q j).coeff 1 / A := by
        rw [h_step_4499]
        simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_conj, Complex.conj_ofReal]
      have hg0 : ((((Q i₀).coeff 0).re + 2 * c.re : ℝ) : ℂ) =
          σ (a0 * a1 - ((x0 * aux_sym_2778 + x0 * aux_sym_2778) + (aux_sym_3129 * x1 + aux_sym_3129 * x1))) / σ (D * a1) := by
        calc ((((Q i₀).coeff 0).re + 2 * c.re : ℝ) : ℂ)
            = (Q i₀).coeff 0 + (c + starRingEnd ℂ c) := by
              rw [Complex.add_conj]
              push_cast
              rw [h_step_10447]
          _ = (Q i₀).coeff 0 + ((Q j).coeff 0 * z +
                starRingEnd ℂ ((Q j).coeff 0) * starRingEnd ℂ z) := by
              rw [h_step_47321, map_mul]
          _ = σ (a0 * a1 - ((x0 * aux_sym_2778 + x0 * aux_sym_2778) + (aux_sym_3129 * x1 + aux_sym_3129 * x1))) / σ (D * a1) := by
              rw [h_step_43559, h_step_4499, h_step_24185, h_step_3839, ha0, hx0, hx1, h_step_30459]
              simp only [map_sub, map_add, map_mul]
              field_simp
              ring
      have aux_sym_1930 : a0 * a1 - ((x0 * aux_sym_2778 + x0 * aux_sym_2778) + (aux_sym_3129 * x1 + aux_sym_3129 * x1)) ≠ 0 := fun h => by
        rw [h, σ.map_zero, zero_div] at hg0
        exact hneg.ne (Complex.ofReal_eq_zero.mp hg0)
      have h_step_1663 : M * M + ((M * M + M * M) + (M * M + M * M)) ≤ (5 * M) ^ 2 := by nlinarith
      have h_step_27748 : M * M ≤ (5 * M) ^ 2 := by nlinarith
      have hb := norm_le_of_finrank_ring_hom_lem_3 σ aux_sym_8921 (by nlinarith) h_step_1663 h_step_27748
        (aux_lem_29498 (aux_lem_21408 h_step_18834 h_step_18512)
          (aux_lem_27136
            (aux_lem_27136 (aux_lem_21408 h_step_345 h_step_1907)
              (aux_lem_21408 h_step_345 h_step_1907))
            (aux_lem_27136 (aux_lem_21408 h_step_54601 h_step_16315)
              (aux_lem_21408 h_step_54601 h_step_16315))))
        aux_sym_1930 (aux_lem_21408 h_step_46571 h_step_18512) (mul_ne_zero hD0 h_step_40696)
      rw [← hg0, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg, ← pow_mul] at hb
      calc 1 / ((5 * M) ^ (2 * (k.factorial + 1)) + 1)
          ≤ ((5 * M) ^ (2 * (k.factorial + 1)))⁻¹ := by
            rw [one_div]
            exact inv_anti₀ (pow_pos (by linarith) _) (by linarith)
        _ ≤ -(((Q i₀).coeff 0).re + 2 * c.re) := hb
    · exact Or.inr aux_sym_6647

theorem aux_lem_21607 : computableDef_109 := by
  have add : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p + g p :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p * g p :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have pow : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p ^ g p :=
    fun hf hg => computable_lem_229.to_comp.comp hf hg
  have hM : Computable fun p : ℕ × ℕ => auxDef_1235 p.1 p.2 + 1 :=
    add computable_lem_348 (.const 1)
  have hF : Computable fun p : ℕ × ℕ => p.1.factorial + 1 :=
    add (computable_lem_386.to_comp.comp Computable.fst) (.const 1)
  have ha : Computable fun p : ℕ × ℕ =>
      (auxDef_1235 p.1 p.2 + 1) ^ (p.1.factorial + 1) := pow hM hF
  have hb : Computable fun p : ℕ × ℕ =>
      2 * (auxDef_1235 p.1 p.2 + 1) ^ (p.1.factorial + 1) := mul (.const 2) ha
  have hg : Computable fun p : ℕ × ℕ =>
      (5 * (auxDef_1235 p.1 p.2 + 1)) ^ (2 * (p.1.factorial + 1)) :=
    pow (mul (.const 5) hM) (mul (.const 2) hF)
  have hκ : Computable fun p : ℕ × ℕ =>
      (3 * (auxDef_1235 p.1 p.2 + 1)) ^ (p.1.factorial + 1) :=
    pow (mul (.const 3) hM) hF
  exact ⟨fun k H => (auxDef_1235 k H + 1) ^ (k.factorial + 1),
    fun k H => 2 * (auxDef_1235 k H + 1) ^ (k.factorial + 1),
    fun k H => 2 * (auxDef_1235 k H + 1) ^ (k.factorial + 1),
    fun k H => (5 * (auxDef_1235 k H + 1)) ^ (2 * (k.factorial + 1)),
    fun k H => (3 * (auxDef_1235 k H + 1)) ^ (k.factorial + 1), ha, hb, hb, hg, hκ,
    aux_lem_32426⟩

end aux_sym_5167.AuxNs191.AuxNs80
