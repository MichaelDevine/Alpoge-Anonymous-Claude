import Proofs.CoreArithmetic.PositivityCoreArithmeticExists
import Proofs.CoreArithmetic.PositivityNormAbsExists
import Proofs.ArtinGalois.PositivityNatDegEq
import Proofs.CoreArithmetic.PositivityMatrixLinear1300
import Proofs.CombinatoricsGraph.PositivityCombinatoricsGraphInj
import Proofs.CoreArithmetic.PositivityTendstoSumMem
import Proofs.CoreArithmetic.PositivityCoeffNormLe
import Proofs.CoreArithmetic.PositivityNatDegSum
import Proofs.CombinatoricsGraph.PositivityCombinatoricsGraphCoeff

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

section Bounded

variable {K : Type} [Field K]

theorem combinatorics_graph_prop_lem_1026 {X Y : ℝ} {x y : K} (hx : IsNormLePred10 X x)
    (hy : IsNormLePred10 Y y) : IsNormLePred10 (X * Y) (x * y) :=
  ⟨hx.1.mul hy.1, fun σ => by
    rw [map_mul, norm_mul]
    exact mul_le_mul (hx.2 σ) (hy.2 σ) (norm_nonneg _) ((norm_nonneg _).trans (hx.2 σ))⟩

theorem core_arithmetic_prop_lem_3174 {X Y : ℝ} {x y : K} (hx : IsNormLePred10 X x)
    (hy : IsNormLePred10 Y y) : IsNormLePred10 (X + Y) (x + y) :=
  ⟨hx.1.add hy.1, fun σ => by
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hx.2 σ) (hy.2 σ))⟩

theorem core_arithmetic_prop_lem_3464 {X Y : ℝ} {x y : K} (hx : IsNormLePred10 X x)
    (hy : IsNormLePred10 Y y) : IsNormLePred10 (X + Y) (x - y) :=
  ⟨hx.1.sub hy.1, fun σ => by
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hx.2 σ) (hy.2 σ))⟩

theorem combinatorics_graph_prop_lem_1024 {X : ℝ} {x : K} (hx : IsNormLePred10 X x) (n : ℕ) :
    IsNormLePred10 (X ^ n) (x ^ n) :=
  ⟨hx.1.pow n, fun σ => by
    rw [map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx.2 σ) n⟩

variable [NumberField K]

theorem norm_le_of_finrank_lem (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d) {X Y : ℝ}
    {x y : K} (hX : 1 ≤ X) (hx : IsNormLePred10 X x) (hx0 : x ≠ 0)
    (hy : IsNormLePred10 Y y) (hy0 : y ≠ 0) : (X ^ d * Y)⁻¹ ≤ ‖σ x / σ y‖ := by
  have h_step_hyp_11542 : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have hY : 0 < Y := h_step_hyp_11542.trans_le (hy.2 σ)
  have h_mem_hyp_2866 : (X ^ d)⁻¹ ≤ ‖σ x‖ :=
    (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hX hd)).trans
      (finrank_norm_le_lem_6 σ hX hx hx0)
  have h_eq_hyp_3080 : Y⁻¹ * ‖σ y‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ hY, mul_one]
    exact hy.2 σ
  rw [norm_div, le_div_iff₀ h_step_hyp_11542, mul_inv, mul_assoc]
  calc (X ^ d)⁻¹ * (Y⁻¹ * ‖σ y‖) ≤ (X ^ d)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h_eq_hyp_3080 (inv_nonneg.mpr (pow_nonneg (by linarith) d))
    _ = (X ^ d)⁻¹ := mul_one _
    _ ≤ ‖σ x‖ := h_mem_hyp_2866

theorem norm_le_of_finrank_lem_2 (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d) {X Y : ℝ}
    {x y : K} (hY : 1 ≤ Y) (hx : IsNormLePred10 X x) (hy : IsNormLePred10 Y y)
    (hy0 : y ≠ 0) : ‖σ x / σ y‖ ≤ X * Y ^ d := by
  have h_step_hyp_11542 : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have h_tot_deg_le_hyp_96 : 0 < Y ^ d := pow_pos (by linarith) d
  have h_step_hyp_61424 : 0 ≤ X := (norm_nonneg _).trans (hx.2 σ)
  have hy' : (Y ^ d)⁻¹ ≤ ‖σ y‖ :=
    (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hY hd)).trans
      (finrank_norm_le_lem_6 σ hY hy hy0)
  rw [norm_div, div_le_iff₀ h_step_hyp_11542]
  calc ‖σ x‖ ≤ X := hx.2 σ
    _ = X * Y ^ d * (Y ^ d)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ h_tot_deg_le_hyp_96.ne', mul_one]
    _ ≤ X * Y ^ d * ‖σ y‖ := mul_le_mul_of_nonneg_left hy' (mul_nonneg h_step_hyp_61424 h_tot_deg_le_hyp_96.le)

theorem core_arithmetic_le_lem_1286 {X Y T : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (h_le_hyp_470 : X ≤ T) (h_eq_hyp_4784 : Y ≤ T)
    (d : ℕ) : X ^ d * Y ≤ T ^ (d + 1) := by
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ hX h_le_hyp_470 d) h_eq_hyp_4784 hY (pow_nonneg (hX.trans h_le_hyp_470) d)

theorem norm_le_of_finrank_lem_4 (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d)
    {X Y T : ℝ} {x y : K} (hX : 1 ≤ X) (h_le_hyp_470 : X ≤ T) (h_eq_hyp_4784 : Y ≤ T)
    (hx : IsNormLePred10 X x) (hx0 : x ≠ 0) (hy : IsNormLePred10 Y y) (hy0 : y ≠ 0) :
    (T ^ (d + 1))⁻¹ ≤ ‖σ x / σ y‖ := by
  have h_step_hyp_11542 : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have hY : 0 < Y := h_step_hyp_11542.trans_le (hy.2 σ)
  exact (inv_anti₀ (mul_pos (pow_pos (by linarith) d) hY)
    (core_arithmetic_le_lem_1286 (by linarith) hY.le h_le_hyp_470 h_eq_hyp_4784 d)).trans
      (norm_le_of_finrank_lem σ hd hX hx hx0 hy hy0)

end Bounded

theorem finrank_exists_lem_24 {X : ℝ} (hX : 0 < X) (n : ℕ) : 1 / (X + 1) ^ n ≤ (X ^ n)⁻¹ := by
  rw [one_div]
  exact inv_anti₀ (pow_pos hX n) (pow_le_pow_left₀ hX.le (by linarith) n)

theorem core_arithmetic_prop_of_finrank_lem_4 {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hrec : IsRecurrence k H a u) {r : ℕ} (hr : r < skolemPeriod k) {s : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} (sumDef_264 : IsClassForm u (skolemPeriod k) r β Q) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (D : K),
      Module.finrank ℚ K ≤ k.factorial ∧ D ≠ 0 ∧
      IsNormLePred10 ((artinGaloisDef_172 k H : ℝ) + 1) D ∧
      ∀ i, ∃ t : K, σ t = β i ∧ IsNormLePred10 ((artinGaloisDef_172 k H : ℝ) + 1) t ∧
        ∀ n, ∃ y : K, IsNormLePred10 ((artinGaloisDef_172 k H : ℝ) + 1) y ∧
          (Q i).coeff n = σ y / σ D := by
  obtain ⟨K, h_step_hyp_48996, iN, σ, -, IsPolyCoeffNatDegLePred6, -, h_mem_hyp_1784⟩ :=
    artin_galois_eq_lem_6554 k H a u hrec
  obtain ⟨s', β', Q', D, hD0, h_step_hyp_52604, h_log_hyp_264, hQb, h_step_hyp_15798⟩ := h_mem_hyp_1784 r hr
  have hle : ((artinGaloisDef_172 k H : ℕ) : ℝ) ≤ (artinGaloisDef_172 k H : ℝ) + 1 := by
    linarith
  refine ⟨K, h_step_hyp_48996, iN, σ, D, IsPolyCoeffNatDegLePred6, hD0, combinatorics_graph_prop_lem_684 hle h_step_hyp_52604, fun i => ?_⟩
  obtain ⟨i', hβ', hQ'⟩ := core_arithmetic_exists_lem_44 nat_deg_sum_eq_lem_4 sumDef_264 h_step_hyp_15798 i
  have h_step_hyp_19472 : σ (β' i') = β i := hβ'
  have h_step_hyp_18628 : C (σ D)⁻¹ * (Q' i').map σ = Q i := hQ'
  refine ⟨β' i', h_step_hyp_19472, combinatorics_graph_prop_lem_684 hle (h_log_hyp_264 i'), fun n =>
    ⟨(Q' i').coeff n, combinatorics_graph_prop_lem_684 hle (hQb i' n), ?_⟩⟩
  rw [← h_step_hyp_18628, coeff_C_mul, coeff_map, inv_mul_eq_div]

theorem core_arithmetic_eq_lem_25018 :
    IsNormAbsExistsPred10 (fun k H => (artinGaloisDef_172 k H + 1) ^ (k.factorial + 1))
      (fun k H => 2 * (artinGaloisDef_172 k H + 1) ^ (k.factorial + 1))
      (fun k H => 2 * (artinGaloisDef_172 k H + 1) ^ (k.factorial + 1))
      (fun k H => (5 * (artinGaloisDef_172 k H + 1)) ^ (2 * (k.factorial + 1)))
      (fun k H => (3 * (artinGaloisDef_172 k H + 1)) ^ (k.factorial + 1)) := by
  intro k H a' u hrec r hr s β Q sumDef_264 hD polynomialRingsDef_1086 hst h_diff_hyp_84
  have hcan := core_arithmetic_eq_lem_9380 nat_deg_sum_eq_lem_4 combinatorics_graph_eq_lem_1928
  obtain ⟨-, hq, polynomial_rings_eq_lem_148⟩ := hcan k H a' u hrec r hr s β Q sumDef_264
  have hs : 0 < s := (core_arithmetic_lt_lem_118 sumDef_264.2.1 hD).1
  obtain ⟨i₀, hi₀, h_le_hyp_922⟩ := core_arithmetic_eq_lem_1674 k H a' u hrec r hr s β Q sumDef_264 hs h_diff_hyp_84
  obtain ⟨he, j, hj, prop_fld_236, h_step_hyp_60444⟩ :=
    core_arithmetic_eq_lem_10852 hcan k H a' u hrec r hr s β Q sumDef_264 hs hst h_diff_hyp_84
  obtain ⟨j', -, h_step_hyp_56942, h_eq_hyp_6764, hb1, hA, val_fld_1682, hlr, h_coeff_eq_hyp_48⟩ :=
    core_arithmetic_exists_of_inj_nat_deg_lem_2 sumDef_264.1 hq polynomial_rings_eq_lem_148 hi₀ h_le_hyp_922 hj prop_fld_236 h_step_hyp_60444 he hD polynomialRingsDef_1086 hst h_diff_hyp_84
  obtain ⟨K, h_step_hyp_48996, iN, σ, D, IsPolyCoeffNatDegLePred6, hD0, h_step_hyp_52604, h_step_hyp_17138⟩ := core_arithmetic_prop_of_finrank_lem_4 hrec hr sumDef_264
  set M : ℝ := (artinGaloisDef_172 k H : ℝ) + 1 with h_step_hyp_22732
  have hM : 1 ≤ M := by
    rw [h_step_hyp_22732]
    linarith [(Nat.cast_nonneg (artinGaloisDef_172 k H) : (0 : ℝ) ≤ _)]
  have prop_fld_1538 : 0 < M := by linarith
  obtain ⟨p, hp, hpb, hcp⟩ := h_step_hyp_17138 i₀
  obtain ⟨t, ht, val_prod_le_lem_4, hct⟩ := h_step_hyp_17138 j
  obtain ⟨-, -, -, h_step_hyp_22396⟩ := h_step_hyp_17138 j'
  obtain ⟨a1, h_step_hyp_20924, polynomial_rings_lt_lem_106⟩ := hcp 1
  obtain ⟨a0, h_step_hyp_21308, ha0⟩ := hcp 0
  obtain ⟨x1, h_step_hyp_18458, hx1⟩ := hct 1
  obtain ⟨x0, h_step_hyp_442, hx0⟩ := hct 0
  obtain ⟨core_arithmetic_le_lem_1694, h_step_hyp_2222, hy1⟩ := h_step_hyp_22396 1
  obtain ⟨sumDef_200, h_step_hyp_61702, hy0⟩ := h_step_hyp_22396 0
  have h_eq_hyp_4036 : σ D ≠ 0 := (map_ne_zero σ).mpr hD0
  have hp0 : p ≠ 0 := fun h => sumDef_264.2.1 i₀ (by rw [← hp, h, map_zero])
  have h_le_hyp_3124 : σ p ≠ 0 := (map_ne_zero σ).mpr hp0
  have h_step_hyp_27352 : starRingEnd ℂ ((Q j).coeff 1) = σ core_arithmetic_le_lem_1694 / σ D := by rw [← hy1, h_step_hyp_56942, coeff_map]
  have h_step_hyp_4378 : starRingEnd ℂ ((Q j).coeff 0) = σ sumDef_200 / σ D := by rw [← hy0, h_step_hyp_56942, coeff_map]
  have core_arithmetic_eq_of_has_deriv_lem : ∀ n, ((Q i₀).coeff n).im = 0 := fun n => by
    have h := congrArg (fun P => P.coeff n) h_eq_hyp_6764
    simp only [coeff_map] at h
    have h2 := congrArg Complex.im h
    rw [Complex.conj_im] at h2
    linarith
  set A := ((Q i₀).coeff 1).re with h_step_hyp_60346
  set z : ℂ := -2 * starRingEnd ℂ ((Q j).coeff 1) / (A : ℂ) with h_step_hyp_5108
  set c : ℂ := (Q j).coeff 0 * z with h_step_hyp_53444
  obtain ⟨matrix_linear_eq_lem_13028, h_ne_zero_hyp_1938, h_step_hyp_63322, h_step_hyp_22504⟩ := h_coeff_eq_hyp_48 A z c rfl rfl rfl
  have h_step_hyp_34548 : (A : ℂ) = σ a1 / σ D := by
    rw [← polynomial_rings_lt_lem_106]
    exact Complex.ext (by simp [h_step_hyp_60346]) (by simp [core_arithmetic_eq_of_has_deriv_lem 1])
  have h_ne_zero_hyp_1470 : a1 ≠ 0 := fun h => by
    rw [h, map_zero, zero_div] at h_step_hyp_34548
    exact h_ne_zero_hyp_1938.ne' (Complex.ofReal_eq_zero.mp h_step_hyp_34548)
  have h_step_hyp_39096 : σ a1 ≠ 0 := (map_ne_zero σ).mpr h_ne_zero_hyp_1470
  have h_ne_zero_hyp_1438 : x1 ≠ 0 := fun h => hb1 (by rw [hx1, h, map_zero, zero_div])
  have h_step_hyp_48564 : ‖(Q j).coeff 1‖ ≤ M ^ (k.factorial + 1) := by
    rw [hx1, pow_succ']
    exact norm_le_of_finrank_lem_2 σ IsPolyCoeffNatDegLePred6 hM h_step_hyp_18458 h_step_hyp_52604 hD0
  have h_norm_le_hyp_134 : ‖(Q j).coeff 0‖ ≤ M ^ (k.factorial + 1) := by
    rw [hx0, pow_succ']
    exact norm_le_of_finrank_lem_2 σ IsPolyCoeffNatDegLePred6 hM h_step_hyp_442 h_step_hyp_52604 hD0
  have core_arithmetic_mem_lem_832 : ‖c‖ = ‖(Q j).coeff 0‖ := by rw [h_step_hyp_53444, norm_mul, matrix_linear_eq_lem_13028, mul_one]
  have hMp : 0 < M ^ (k.factorial + 1) := pow_pos prop_fld_1538 _
  refine ⟨β j / (dominantModulus β : ℂ), z, A, -2 * c.im, -2 * c.re,
    ((Q i₀).coeff 0).re + 2 * c.re, val_fld_1682, matrix_linear_eq_lem_13028, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h_step_hyp_22504⟩
  ·
    push_cast
    rw [← h_step_hyp_22732]
    have polynomial_rings_le_of_mvpoly_poly_lem_152 : (M ^ (k.factorial + 1))⁻¹ ≤ ‖(Q j).coeff 1‖ := by
      rw [hx1]
      exact norm_le_of_finrank_lem_4 σ IsPolyCoeffNatDegLePred6 hM le_rfl le_rfl h_step_hyp_18458 h_ne_zero_hyp_1438 h_step_hyp_52604 hD0
    calc 1 / (M ^ (k.factorial + 1) + 1) ≤ (M ^ (k.factorial + 1))⁻¹ := by
          rw [one_div]
          exact inv_anti₀ hMp (by linarith)
      _ ≤ ‖(Q j).coeff 1‖ := polynomial_rings_le_of_mvpoly_poly_lem_152
      _ ≤ A := by rw [hA]; linarith [norm_nonneg ((Q j).coeff 1)]
  · push_cast
    rw [← h_step_hyp_22732, hA]
    linarith
  · push_cast
    rw [← h_step_hyp_22732]
    calc |-2 * c.im| = 2 * |c.im| := by rw [abs_mul]; norm_num
      _ ≤ 2 * ‖c‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm c) (by norm_num)
      _ ≤ 2 * M ^ (k.factorial + 1) := by rw [core_arithmetic_mem_lem_832]; linarith
  · push_cast
    rw [← h_step_hyp_22732]
    calc |-2 * c.re| = 2 * |c.re| := by rw [abs_mul]; norm_num
      _ ≤ 2 * ‖c‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm c) (by norm_num)
      _ ≤ 2 * M ^ (k.factorial + 1) := by rw [core_arithmetic_mem_lem_832]; linarith
  ·
    intro q hq
    push_cast
    rw [← h_step_hyp_22732]
    have hlq : (β j / (dominantModulus β : ℂ)) ^ q - 1 = σ (t ^ q - p ^ q) / σ (p ^ q) := by
      rw [← hi₀, ← hp, ← ht, map_sub, map_pow, map_pow, div_pow,
        div_sub_one (pow_ne_zero _ h_le_hyp_3124)]
    have htp : t ^ q - p ^ q ≠ 0 := fun h => hlr q hq (by
      rw [← sub_eq_zero, hlq, h, map_zero, zero_div])
    have hMq : 1 ≤ M ^ q := one_le_pow₀ hM
    have h3 : (3 : ℝ) ≤ 3 ^ q := le_self_pow₀ (by norm_num) hq.ne'
    have h_le_hyp_470 : M ^ q + M ^ q ≤ (3 * M) ^ q := by
      rw [mul_pow]
      nlinarith
    have h_eq_hyp_4784 : M ^ q ≤ (3 * M) ^ q := pow_le_pow_left₀ prop_fld_1538.le (by linarith) q
    have hb := norm_le_of_finrank_lem_4 σ IsPolyCoeffNatDegLePred6 (by linarith) h_le_hyp_470 h_eq_hyp_4784
      (core_arithmetic_prop_lem_3464 (combinatorics_graph_prop_lem_1024 val_prod_le_lem_4 q) (combinatorics_graph_prop_lem_1024 hpb q))
      htp (combinatorics_graph_prop_lem_1024 hpb q) (pow_ne_zero q hp0)
    have e : ((3 * M) ^ q) ^ (k.factorial + 1) = ((3 * M) ^ (k.factorial + 1)) ^ q := by
      rw [← pow_mul, ← pow_mul, mul_comm q]
    rw [← hlq, e] at hb
    exact (finrank_exists_lem_24 (pow_pos (by linarith) _) q).trans hb
  ·
    intro m coeff_ne_zero_of_val_lem
    push_cast
    rw [← h_step_hyp_22732]
    have hlm : (β j / (dominantModulus β : ℂ)) ^ m - z =
        σ (t ^ m * a1 + (core_arithmetic_le_lem_1694 + core_arithmetic_le_lem_1694) * p ^ m) / σ (p ^ m * a1) := by
      rw [h_step_hyp_5108, h_step_hyp_27352, h_step_hyp_34548, ← hi₀, ← hp, ← ht]
      simp only [map_add, map_mul, map_pow, div_pow]
      field_simp
      ring
    have hnum : t ^ m * a1 + (core_arithmetic_le_lem_1694 + core_arithmetic_le_lem_1694) * p ^ m ≠ 0 := fun h => coeff_ne_zero_of_val_lem (by
      rw [← sub_eq_zero, hlm, h, map_zero, zero_div])
    have h_step_hyp_27176 : 1 ≤ M ^ m := one_le_pow₀ hM
    have h3 : (3 : ℝ) ≤ 3 ^ (m + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero m)
    have h_le_hyp_470 : M ^ m * M + (M + M) * M ^ m ≤ (3 * M) ^ (m + 1) := by
      rw [mul_pow, pow_succ M m]
      nlinarith [mul_le_mul_of_nonneg_right h3 (mul_pos (pow_pos prop_fld_1538 m) prop_fld_1538).le]
    have h_eq_hyp_4784 : M ^ m * M ≤ (3 * M) ^ (m + 1) := by
      rw [← pow_succ]
      exact pow_le_pow_left₀ prop_fld_1538.le (by linarith) _
    have hb := norm_le_of_finrank_lem_4 σ IsPolyCoeffNatDegLePred6 (by nlinarith) h_le_hyp_470 h_eq_hyp_4784
      (core_arithmetic_prop_lem_3174
        (combinatorics_graph_prop_lem_1026 (combinatorics_graph_prop_lem_1024 val_prod_le_lem_4 m) h_step_hyp_20924)
        (combinatorics_graph_prop_lem_1026 (core_arithmetic_prop_lem_3174 h_step_hyp_2222 h_step_hyp_2222)
          (combinatorics_graph_prop_lem_1024 hpb m)))
      hnum (combinatorics_graph_prop_lem_1026 (combinatorics_graph_prop_lem_1024 hpb m) h_step_hyp_20924)
      (mul_ne_zero (pow_ne_zero m hp0) h_ne_zero_hyp_1470)
    have e : ((3 * M) ^ (m + 1)) ^ (k.factorial + 1) =
        ((3 * M) ^ (k.factorial + 1)) ^ (m + 1) := by
      rw [← pow_mul, ← pow_mul, mul_comm (m + 1)]
    rw [← hlm, e] at hb
    exact (finrank_exists_lem_24 (pow_pos (by linarith) _) (m + 1)).trans hb
  ·
    rcases h_step_hyp_63322 with hneg | witt_subspace_eq_zero_lem_174
    · left
      push_cast
      rw [← h_step_hyp_22732]
      have h_coeff_eq_hyp_16 : ((((Q i₀).coeff 0).re : ℝ) : ℂ) = (Q i₀).coeff 0 :=
        Complex.ext (by simp) (by simp [core_arithmetic_eq_of_has_deriv_lem 0])
      have h_step_hyp_49236 : starRingEnd ℂ z = -2 * (Q j).coeff 1 / A := by
        rw [h_step_hyp_5108]
        simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_conj, Complex.conj_ofReal]
      have hg0 : ((((Q i₀).coeff 0).re + 2 * c.re : ℝ) : ℂ) =
          σ (a0 * a1 - ((x0 * core_arithmetic_le_lem_1694 + x0 * core_arithmetic_le_lem_1694) + (sumDef_200 * x1 + sumDef_200 * x1))) / σ (D * a1) := by
        calc ((((Q i₀).coeff 0).re + 2 * c.re : ℝ) : ℂ)
            = (Q i₀).coeff 0 + (c + starRingEnd ℂ c) := by
              rw [Complex.add_conj]
              push_cast
              rw [h_coeff_eq_hyp_16]
          _ = (Q i₀).coeff 0 + ((Q j).coeff 0 * z +
                starRingEnd ℂ ((Q j).coeff 0) * starRingEnd ℂ z) := by
              rw [h_step_hyp_53444, map_mul]
          _ = σ (a0 * a1 - ((x0 * core_arithmetic_le_lem_1694 + x0 * core_arithmetic_le_lem_1694) + (sumDef_200 * x1 + sumDef_200 * x1))) / σ (D * a1) := by
              rw [h_step_hyp_49236, h_step_hyp_5108, h_step_hyp_27352, h_step_hyp_4378, ha0, hx0, hx1, h_step_hyp_34548]
              simp only [map_sub, map_add, map_mul]
              field_simp
              ring
      have core_arithmetic_le_lem_1142 : a0 * a1 - ((x0 * core_arithmetic_le_lem_1694 + x0 * core_arithmetic_le_lem_1694) + (sumDef_200 * x1 + sumDef_200 * x1)) ≠ 0 := fun h => by
        rw [h, σ.map_zero, zero_div] at hg0
        exact hneg.ne (Complex.ofReal_eq_zero.mp hg0)
      have h_le_hyp_470 : M * M + ((M * M + M * M) + (M * M + M * M)) ≤ (5 * M) ^ 2 := by nlinarith
      have h_eq_hyp_4784 : M * M ≤ (5 * M) ^ 2 := by nlinarith
      have hb := norm_le_of_finrank_lem_4 σ IsPolyCoeffNatDegLePred6 (by nlinarith) h_le_hyp_470 h_eq_hyp_4784
        (core_arithmetic_prop_lem_3464 (combinatorics_graph_prop_lem_1026 h_step_hyp_21308 h_step_hyp_20924)
          (core_arithmetic_prop_lem_3174
            (core_arithmetic_prop_lem_3174 (combinatorics_graph_prop_lem_1026 h_step_hyp_442 h_step_hyp_2222)
              (combinatorics_graph_prop_lem_1026 h_step_hyp_442 h_step_hyp_2222))
            (core_arithmetic_prop_lem_3174 (combinatorics_graph_prop_lem_1026 h_step_hyp_61702 h_step_hyp_18458)
              (combinatorics_graph_prop_lem_1026 h_step_hyp_61702 h_step_hyp_18458))))
        core_arithmetic_le_lem_1142 (combinatorics_graph_prop_lem_1026 h_step_hyp_52604 h_step_hyp_20924) (mul_ne_zero hD0 h_ne_zero_hyp_1470)
      rw [← hg0, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg, ← pow_mul] at hb
      calc 1 / ((5 * M) ^ (2 * (k.factorial + 1)) + 1)
          ≤ ((5 * M) ^ (2 * (k.factorial + 1)))⁻¹ := by
            rw [one_div]
            exact inv_anti₀ (pow_pos (by linarith) _) (by linarith)
        _ ≤ -(((Q i₀).coeff 0).re + 2 * c.re) := hb
    · exact Or.inr witt_subspace_eq_zero_lem_174

theorem computable_eq_lem_856 : IsComputableExistsPred132 := by
  have add : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p + g p :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p * g p :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have pow : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p ^ g p :=
    fun hf hg => computable_eq_lem_380.to_comp.comp hf hg
  have hM : Computable fun p : ℕ × ℕ => artinGaloisDef_172 p.1 p.2 + 1 :=
    add computable_eq_lem_546 (.const 1)
  have hF : Computable fun p : ℕ × ℕ => p.1.factorial + 1 :=
    add (artin_galois_eq_lem_4670.to_comp.comp Computable.fst) (.const 1)
  have ha : Computable fun p : ℕ × ℕ =>
      (artinGaloisDef_172 p.1 p.2 + 1) ^ (p.1.factorial + 1) := pow hM hF
  have hb : Computable fun p : ℕ × ℕ =>
      2 * (artinGaloisDef_172 p.1 p.2 + 1) ^ (p.1.factorial + 1) := mul (.const 2) ha
  have hg : Computable fun p : ℕ × ℕ =>
      (5 * (artinGaloisDef_172 p.1 p.2 + 1)) ^ (2 * (p.1.factorial + 1)) :=
    pow (mul (.const 5) hM) (mul (.const 2) hF)
  have hκ : Computable fun p : ℕ × ℕ =>
      (3 * (artinGaloisDef_172 p.1 p.2 + 1)) ^ (p.1.factorial + 1) :=
    pow (mul (.const 3) hM) hF
  exact ⟨fun k H => (artinGaloisDef_172 k H + 1) ^ (k.factorial + 1),
    fun k H => 2 * (artinGaloisDef_172 k H + 1) ^ (k.factorial + 1),
    fun k H => 2 * (artinGaloisDef_172 k H + 1) ^ (k.factorial + 1),
    fun k H => (5 * (artinGaloisDef_172 k H + 1)) ^ (2 * (k.factorial + 1)),
    fun k H => (3 * (artinGaloisDef_172 k H + 1)) ^ (k.factorial + 1), ha, hb, hb, hg, hκ,
    core_arithmetic_eq_lem_25018⟩

end Arithmetic2.Roth.Positivity
