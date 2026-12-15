module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs150SplitZmodNePred2
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureLt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CombinatoricsGraphNs150

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {κ m N : ℕ} {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)}

theorem convex_measure_prop_lem_730 {c : ℕ} (hc : 10 ≤ c) {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (hE : ConvexMeasureNs1330 c sc g) {κ m : ℕ} (hκ : 1 ≤ κ)
    (h_card_le_hyp_188 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 2000 : ℝ)) :
    (m : ℝ) / (g.β * sc.T) ^ c ≤ 1 / 4 ∧ 1 ≤ (g.β * sc.T) ^ c ∧
    (m : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * coreArithmeticDef_620 (2 * ((m : ℝ) / (g.β * sc.T) ^ c)
      + 2 * sc.τ) sc.T))) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
  set T := sc.T with h_step_hyp_60652
  have h_le_hyp_13692 : (100 : ℝ) ≤ T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  obtain ⟨⟨he, -⟩, -, -, h_step_hyp_55652, -⟩ := hE.exp_eventually_lem_18
  have h_mem_hyp_1064 : (1 : ℝ) ≤ T ^ c := one_le_pow₀ val_fld_5822
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := h_mem_hyp_1064.trans h_step_hyp_55652
  have h_mem_hyp_3552 : T ≤ g.β * T := by nlinarith
  set ρ : ℝ := (g.β * T) ^ c with h_step_hyp_49854
  have h_ne_zero_hyp_2010 : T ^ 10 ≤ ρ := by
    calc T ^ 10 ≤ T ^ c := pow_le_pow_right₀ val_fld_5822 hc
      _ ≤ ρ := pow_le_pow_left₀ val_fld_2864.le h_mem_hyp_3552 c
  have h_le_hyp_10326 : 1 ≤ ρ := le_trans (one_le_pow₀ val_fld_5822) h_ne_zero_hyp_2010
  have h_lt_hyp_894 : 0 < ρ := by linarith
  have hrp : T ^ (1 / 2000 : ℝ) ≤ T := by
    calc T ^ (1 / 2000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = T := Real.rpow_one T
  have hm1 : (m : ℝ) + 1 ≤ T ^ (1 / 2000 : ℝ) := by
    have : (m : ℝ) + 1 ≤ (κ : ℝ) * (m + 1) := by
      have : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
      nlinarith
    linarith
  have h_le_hyp_7224 : (m : ℝ) ≤ T := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_le_hyp_1528 : (m : ℝ) / ρ ≤ (T ^ 9)⁻¹ := by
    rw [div_le_iff₀ h_lt_hyp_894]
    calc (m : ℝ) ≤ T := h_le_hyp_7224
      _ = (T ^ 9)⁻¹ * T ^ 10 := by
        rw [show T ^ 10 = T ^ 9 * T by ring, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 9 val_fld_2864.ne'), one_mul]
      _ ≤ (T ^ 9)⁻¹ * ρ := by gcongr
  have h_le_hyp_6948 : (T ^ 9)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ T ^ 9 := le_trans (by linarith) (le_self_pow₀ val_fld_5822 (by norm_num))
    simpa using this
  refine ⟨h_le_hyp_1528.trans h_le_hyp_6948, h_le_hyp_10326, ?_⟩
  set t : ℝ := 2 * ((m : ℝ) / ρ) + 2 * sc.τ with h_step_hyp_45322
  have h_le_hyp_8702 : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have h_ideal_eq_hyp_18 : sc.e ≤ 1 / T := sc.tot_deg_le_lem_36
  have h_le_hyp_3114 : sc.τ ≤ (T ^ 8)⁻¹ := by
    have h1 : sc.τ ≤ (sc.e / T) ^ 4 := sc.prop_fld_2020
    have h2 : sc.e / T ≤ (T ^ 2)⁻¹ := by
      rw [div_le_iff₀ val_fld_2864]
      calc sc.e ≤ 1 / T := h_ideal_eq_hyp_18
        _ = (T ^ 2)⁻¹ * T := by field_simp
    calc sc.τ ≤ (sc.e / T) ^ 4 := h1
      _ ≤ ((T ^ 2)⁻¹) ^ 4 := by gcongr
      _ = (T ^ 8)⁻¹ := by rw [inv_pow, ← pow_mul]
  have h_le_hyp_7784 : (T ^ 9)⁻¹ ≤ (T ^ 8)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by positivity
  have ht : t ≤ 4 * (T ^ 8)⁻¹ := by
    have : (m : ℝ) / ρ ≤ (T ^ 8)⁻¹ := h_le_hyp_1528.trans h_le_hyp_7784
    linarith
  have h_step_hyp_11272 : 4 * (T ^ 8)⁻¹ ≤ 1 / 2 := by
    have : (8 : ℝ) ≤ T ^ 8 := le_trans (by linarith) (le_self_pow₀ val_fld_5822 (by norm_num))
    have h_dvd_hyp_98 : (T ^ 8)⁻¹ ≤ 1 / 8 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; simpa using this
    linarith
  have hsq : √t ≤ 2 * (T ^ 4)⁻¹ := by
    rw [Real.sqrt_le_left (by positivity)]
    calc t ≤ 4 * (T ^ 8)⁻¹ := ht
      _ = (2 * (T ^ 4)⁻¹) ^ 2 := by rw [mul_pow, inv_pow, ← pow_mul]; norm_num
  have h_step_hyp_27254 : Real.binEntropy t ≤ 6 * (T ^ 4)⁻¹ := by
    have := abs_le_lem_310 matrix_linear_exists_lem_1318 (ht.trans h_step_hyp_11272)
    linarith
  have htT : t * T ≤ 4 * (T ^ 4)⁻¹ := by
    calc t * T ≤ 4 * (T ^ 8)⁻¹ * T := by gcongr
      _ = 4 * (T ^ 4)⁻¹ * (T ^ 3)⁻¹ := by
        rw [show T ^ 8 = T ^ 4 * T ^ 3 * T by ring]
        field_simp
      _ ≤ 4 * (T ^ 4)⁻¹ * 1 := by
        gcongr
        exact inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
      _ = 4 * (T ^ 4)⁻¹ := by ring
  have h_step_hyp_30140 : coreArithmeticDef_620 t T ≤ 4 * (T ^ 2)⁻¹ := by
    unfold coreArithmeticDef_620
    rw [Real.sqrt_le_left (by positivity)]
    calc Real.binEntropy t + t * T ≤ 10 * (T ^ 4)⁻¹ := by linarith
      _ ≤ (4 * (T ^ 2)⁻¹) ^ 2 := by
        rw [mul_pow, inv_pow, ← pow_mul]
        have : (0 : ℝ) ≤ (T ^ 4)⁻¹ := inv_nonneg.2 (pow_nonneg val_fld_2864.le 4)
        norm_num
        linarith
  have h_eq_hyp_4850 : sc.e ≤ (T ^ 2)⁻¹ := by
    calc sc.e ≤ (T ^ c)⁻¹ := he
      _ ≤ (T ^ 2)⁻¹ := by
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_abs_hyp_36 : 50 * sc.e + (20 * sc.e + 20 * coreArithmeticDef_620 t T) ≤ 150 * (T ^ 2)⁻¹ := by linarith
  have h_card_hyp_132 : (m : ℝ) * ((κ * (m + 1) : ℕ) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
    push_cast
    have h2 : T ^ (1 / 1000 : ℝ) = T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) := by
      rw [← Real.rpow_add val_fld_2864]; norm_num
    rw [h2]
    have h_step_hyp_34698 : (m : ℝ) ≤ T ^ (1 / 2000 : ℝ) := by linarith
    exact mul_le_mul h_step_hyp_34698 h_card_le_hyp_188 (by positivity) (by positivity)
  have hfin : T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [← h_step_hyp_60652]
    have hA : T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have hB : T ^ ((1 / 3 : ℝ) ^ 5) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have h_le_hyp_1738 : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by
      rw [← Real.rpow_add val_fld_2864]; norm_num
    have hneg : T ^ (-((1 / 3 : ℝ) ^ 5)) = (T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ := Real.rpow_neg val_fld_2864.le _
    rw [hneg]
    have hpos : 0 < T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_pos_of_pos val_fld_2864 _
    have hX : 0 < T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) :=
      mul_pos (Real.rpow_pos_of_pos val_fld_2864 _) (mul_pos (by norm_num) (inv_pos.2 (pow_pos val_fld_2864 2)))
    have h_step_hyp_4036 : (150 : ℝ) ≤ T :=
      le_trans (by norm_num : (150 : ℝ) ≤ 10 ^ 3)
        ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 3 ≤ 5000)).trans hE.polynomial_rings_exists_lem_300.1)
    rw [show (T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ = 1 / T ^ ((1 / 3 : ℝ) ^ 5) from (one_div _).symm, le_div_iff₀ hpos]
    have hc0 : (0 : ℝ) ≤ 150 * (T ^ 2)⁻¹ := mul_nonneg (by norm_num) (inv_nonneg.2 (sq_nonneg T))
    calc T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) * T ^ ((1 / 3 : ℝ) ^ 5)
        ≤ T ^ (1 / 2 : ℝ) * (150 * (T ^ 2)⁻¹) * T ^ (1 / 2 : ℝ) := by gcongr
      _ = 150 * (T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ)) * (T ^ 2)⁻¹ := by ring
      _ = 150 / T := by rw [h_le_hyp_1738]; field_simp
      _ ≤ 1 := by rw [div_le_one val_fld_2864]; exact h_step_hyp_4036
  calc (m : ℝ) * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * coreArithmeticDef_620 t T)))
      = ((m : ℝ) * ((κ * (m + 1) : ℕ) : ℝ)) * (50 * sc.e + (20 * sc.e + 20 * coreArithmeticDef_620 t T)) := by ring
    _ ≤ T ^ (1 / 1000 : ℝ) * (150 * (T ^ 2)⁻¹) := by
      have core_arithmetic_eq_zero_lem_46 : 0 ≤ coreArithmeticDef_620 t T := Real.sqrt_nonneg _
      apply mul_le_mul h_card_hyp_132 h_abs_hyp_36 (by linarith) (Real.rpow_nonneg val_fld_2864.le _)
    _ ≤ ConvexMeasureNs1482.tendstoDef sc 5 := hfin

section ConvexMeasureNs1754

variable {σ : Type} [Fintype σ]

omit [Fintype σ] in
private theorem abs_le_lem_1032 {m : ℕ} (a : ℤ) (ha : |a| ≤ 2) (Z : Fin (m + 1) → ℤ) (R : ℤ)
    (IsConvexMeasureExistsPred82 : ∀ j, |Z j| ≤ R) (l : Fin (m + 1)) : |sumDef_528 a Z l| ≤ (m + 1) * 4 ^ m * R := by
  have h_step_hyp_14068 : 0 ≤ R := (abs_nonneg _).trans (IsConvexMeasureExistsPred82 0)
  have h_abs_hyp_36 : ∀ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| ≤ 4 ^ m * R := by
    intro j
    have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.2
    have hc : (((j : ℕ).choose l : ℕ) : ℤ) ≤ 2 ^ m := by
      have := (Nat.choose_le_two_pow (j : ℕ) l).trans (Nat.pow_le_pow_right (by norm_num) hj)
      exact_mod_cast this
    have hp : |a| ^ ((j : ℕ) - l) ≤ 2 ^ m := by
      calc |a| ^ ((j : ℕ) - l) ≤ 2 ^ ((j : ℕ) - l) := pow_le_pow_left₀ (abs_nonneg a) ha _
        _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    calc (((j : ℕ).choose l : ℕ) : ℤ) * |a| ^ ((j : ℕ) - l) * |Z j| ≤ 2 ^ m * 2 ^ m * R := by
          apply mul_le_mul (mul_le_mul hc hp (by positivity) (by positivity)) (IsConvexMeasureExistsPred82 j) (abs_nonneg _)
            (by positivity)
      _ = 4 ^ m * R := by rw [← mul_pow]; norm_num
  have hsum : sumDef_528 a Z l = ∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j := by
    simp [sumDef_528, matrixDef_820, Matrix.mulVec, dotProduct]
  rw [hsum]
  calc |∑ j : Fin (m + 1), ((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j|
      ≤ ∑ j : Fin (m + 1), |((j : ℕ).choose l : ℤ) * a ^ ((j : ℕ) - l) * Z j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (m + 1), 4 ^ m * R := Finset.sum_le_sum fun j _ => h_abs_hyp_36 j
    _ = (m + 1) * 4 ^ m * R := by simp [Finset.sum_const, Finset.card_univ]; ring

theorem exp_card_le_of_log_abs_lem {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) [NeZero N] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) {IsMatrixLinearNePred4 : ℝ}
    (hR1 : 1 ≤ IsMatrixLinearNePred4) (h_abs_hyp_42 : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4)
    (h_card_le_hyp_188 : (κ : ℝ) * (m + 1) * (1 + Real.log IsMatrixLinearNePred4) ≤ sc.T ^ (1 / 2000 : ℝ))
    (v : Node2) (core_arithmetic_eq_lem_15176 : v = some (-1) ∨ v = some (-2) ∨ v = none) (i' : ℕ) :
    ((Finset.univ.image fun x : MatrixLinearNs2330 𝓔 N => IsConvexMeasureLePred98 v i' (convexMeasureDef_790 𝓔 N x)).card : ℝ) ≤ Real.exp sc.T := by
  classical
  set R : ℕ := ⌈IsMatrixLinearNePred4⌉₊ with h_eq_hyp_7114
  set B : ℕ := (m + 1) * 4 ^ m * R with h_step_hyp_21066
  have IsConvexMeasureExistsPred82 : ∀ x α, |convexMeasureDef_790 𝓔 N x α| ≤ (R : ℤ) := by
    intro x α
    have h1 := h_abs_hyp_42 x α
    have h2 : IsMatrixLinearNePred4 ≤ (R : ℝ) := Nat.le_ceil _
    have : ((|convexMeasureDef_790 𝓔 N x α| : ℤ) : ℝ) ≤ ((R : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h_step_hyp_1538 : ∀ x p, |IsConvexMeasureLePred98 v i' (convexMeasureDef_790 𝓔 N x) p| ≤ (B : ℤ) := by
    intro x p
    have h_step_hyp_14068 : (0 : ℤ) ≤ R := by positivity
    have hB1 : (R : ℤ) ≤ B := by
      have : (1 : ℤ) ≤ (m + 1) * 4 ^ m := by
        have : (1 : ℤ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
        nlinarith
      push_cast [h_step_hyp_21066]
      nlinarith
    rcases core_arithmetic_eq_lem_15176 with rfl | rfl | rfl
    · simp only [IsConvexMeasureLePred98, IsAbsLePred]
      have := abs_le_lem_1032 (m := m) (-1) (by norm_num) (fun l => convexMeasureDef_790 𝓔 N x (p.1, l)) R
        (fun j => IsConvexMeasureExistsPred82 x _) p.2
      push_cast [h_step_hyp_21066]; exact this
    · simp only [IsConvexMeasureLePred98, IsAbsLePred]
      have := abs_le_lem_1032 (m := m) (-2) (by norm_num) (fun l => convexMeasureDef_790 𝓔 N x (p.1, l)) R
        (fun j => IsConvexMeasureExistsPred82 x _) p.2
      push_cast [h_step_hyp_21066]; exact this
    · simp only [IsConvexMeasureLePred98, IsAbsLePred, Function.comp]
      exact (IsConvexMeasureExistsPred82 x _).trans hB1
  set AbelianHeightsNs490 := Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ i'}
  have hsub : (Finset.univ.image fun x : MatrixLinearNs2330 𝓔 N => IsConvexMeasureLePred98 v i' (convexMeasureDef_790 𝓔 N x)) ⊆
      Fintype.piFinset fun _ : AbelianHeightsNs490 => Finset.Icc (-(B : ℤ)) B := by
    intro f hf
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hf
    rw [Fintype.mem_piFinset]
    intro p
    exact Finset.mem_Icc.2 (abs_le.1 (h_step_hyp_1538 x p))
  have h_card_le_hyp_292 : Fintype.card AbelianHeightsNs490 ≤ κ * (m + 1) := by
    simp only [AbelianHeightsNs490, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans (by simp))
  have hcard : (Finset.univ.image fun x : MatrixLinearNs2330 𝓔 N => IsConvexMeasureLePred98 v i' (convexMeasureDef_790 𝓔 N x)).card ≤
      (2 * B + 1) ^ Fintype.card AbelianHeightsNs490 := by
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
    congr 1
    omega
  set T := sc.T with h_step_hyp_60652
  have h_le_hyp_13692 : (100 : ℝ) ≤ T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log IsMatrixLinearNePred4 := Real.log_nonneg hR1
  have hy0 : (0 : ℝ) < 2 * B + 1 := by positivity
  have h_step_hyp_35234 : (R : ℝ) ≤ 2 * IsMatrixLinearNePred4 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ IsMatrixLinearNePred4)
    linarith
  have h_le_hyp_12870 : (1 : ℝ) ≤ R := by
    have : (1 : ℕ) ≤ R := Nat.one_le_iff_ne_zero.2 (by
      intro h0; have := Nat.le_ceil IsMatrixLinearNePred4; rw [← h_eq_hyp_7114, h0] at this; push_cast at this; linarith)
    exact_mod_cast this
  have h_log_height_hyp_32 : Real.log (2 * B + 1) ≤ 5 * (m + 1) * (1 + Real.log IsMatrixLinearNePred4) := by
    have hy : (2 * (B : ℝ) + 1) ≤ 6 * ((m + 1) * (4 ^ m * IsMatrixLinearNePred4)) := by
      have hB : (B : ℝ) = (m + 1) * 4 ^ m * R := by push_cast [h_step_hyp_21066]; ring
      have h4 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
      have hm1 : (1 : ℝ) ≤ m + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
      rw [hB]
      have mvpoly_poly_tot_deg_le_lem_206 : (1 : ℝ) ≤ (m + 1) * 4 ^ m := by nlinarith
      nlinarith
    have hpos : (0 : ℝ) < (m + 1) * (4 ^ m * IsMatrixLinearNePred4) := by positivity
    have core_arithmetic_eq_lem_23628 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    have hm : Real.log (m + 1) ≤ m := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m + 1); linarith
    have h4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc Real.log (2 * B + 1) ≤ Real.log (6 * ((m + 1) * (4 ^ m * IsMatrixLinearNePred4))) :=
          Real.log_le_log hy0 hy
      _ = Real.log 6 + (Real.log (m + 1) + (m * Real.log 4 + Real.log IsMatrixLinearNePred4)) := by
          rw [Real.log_mul (by norm_num) hpos.ne', Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ 5 + (m + (3 * m + Real.log IsMatrixLinearNePred4)) := by nlinarith
      _ ≤ 5 * (m + 1) * (1 + Real.log IsMatrixLinearNePred4) := by nlinarith
  have hn : (Fintype.card AbelianHeightsNs490 : ℝ) ≤ κ * (m + 1) := by exact_mod_cast h_card_le_hyp_292
  have matrix_linear_eq_lem_5150 : ((2 * B + 1 : ℕ) : ℝ) ^ Fintype.card AbelianHeightsNs490 = Real.exp (Fintype.card AbelianHeightsNs490 * Real.log (2 * B + 1)) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]; push_cast; ring
  calc ((Finset.univ.image fun x : MatrixLinearNs2330 𝓔 N => IsConvexMeasureLePred98 v i' (convexMeasureDef_790 𝓔 N x)).card : ℝ)
      ≤ ((2 * B + 1 : ℕ) : ℝ) ^ Fintype.card AbelianHeightsNs490 := by exact_mod_cast hcard
    _ = Real.exp (Fintype.card AbelianHeightsNs490 * Real.log (2 * B + 1)) := matrix_linear_eq_lem_5150
    _ ≤ Real.exp T := by
      apply Real.exp_le_exp.2
      have h_log_le_hyp_718 : 0 ≤ Real.log (2 * B + 1) := Real.log_nonneg (by linarith [show (0 : ℝ) ≤ B from Nat.cast_nonneg B])
      rcases Nat.eq_zero_or_pos κ with h_le_hyp_5262 | h_le_hyp_5262
      · have : Fintype.card AbelianHeightsNs490 = 0 := Nat.eq_zero_of_le_zero (by simpa [h_le_hyp_5262] using h_card_le_hyp_292)
        rw [this]; simp; linarith
      · have h_le_hyp_2576 : (1 : ℝ) ≤ κ := by exact_mod_cast h_le_hyp_5262
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        have h_step_hyp_61424 : (0 : ℝ) ≤ κ * (m + 1) * (1 + Real.log IsMatrixLinearNePred4) := by positivity
        have hm1 : (m : ℝ) + 1 ≤ T ^ (1   / 2000 : ℝ) := by
          have h1 : (m : ℝ) + 1 ≤ κ *     (m + 1) * (1 + Real.log IsMatrixLinearNePred4) := by
            have h2 : (m : ℝ) + 1 ≤ κ     * (m + 1) := by nlinarith
            have h3 : (κ : ℝ) * (m + 1)   ≤ κ * (m + 1) * (1 + Real.log IsMatrixLinearNePred4) := by
              have : (0 : ℝ) ≤ κ * (m     + 1) := by positivity
              nlinarith
            linarith
          linarith
        have h_le_hyp_1738 : T ^ (1 / 2 : ℝ) *  T ^ (1 / 2 : ℝ) = T := by
          rw [← Real.rpow_add val_fld_2864]; norm_num
        have h_lt_hyp_1738 : T ^ (1 / 4 : ℝ)    * T ^ (1 / 4 : ℝ) = T ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add val_fld_2864]; norm_num
        have hA : T ^ (1 / 2000 : ℝ) ≤    T ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h5 : (5 : ℝ) ≤ T ^ (1 / 2    : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) val_fld_2864.le]; linarith
        have hp0 : 0 ≤ T ^ (1 / 2000 :    ℝ) := Real.rpow_nonneg val_fld_2864.le _
        have polynomial_rings_eq_lem_1442 : 0 ≤ T ^ (1 / 4 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
        have infPlaceFinPlaceDiscrDef : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
        have mvpoly_poly_tot_deg_le_lem_206 : ((m : ℝ) + 1) * (κ * (m + 1) * (1 + Real.log IsMatrixLinearNePred4)) ≤
            T ^ (1 / 2000 : ℝ) * T ^ (1   / 2000 : ℝ) := mul_le_mul hm1 h_card_le_hyp_188 h_step_hyp_61424 hp0
        have h_le_hyp_13092 : T ^ (1 / 2000 :    ℝ) * T ^ (1 / 2000 : ℝ) ≤ T ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) :=
          mul_le_mul hA hA hp0 polynomial_rings_eq_lem_1442
        calc (Fintype.card AbelianHeightsNs490 : ℝ) * Real.log (2 * B + 1)
            ≤ (κ * (m + 1)) * (5 * (m     + 1) * (1 + Real.log IsMatrixLinearNePred4)) :=
              mul_le_mul hn h_log_height_hyp_32 h_log_le_hyp_718 (by positivity)
          _ = 5 * (((m : ℝ) + 1) * (κ     * (m + 1) * (1 + Real.log IsMatrixLinearNePred4))) := by ring
          _ ≤ 5 * T ^ (1 / 2 : ℝ) := by   rw [← h_lt_hyp_1738]; linarith
          _ ≤ T ^ (1 / 2 : ℝ) * T ^ (1    / 2 : ℝ) := mul_le_mul_of_nonneg_right h5 infPlaceFinPlaceDiscrDef
          _ = T := h_le_hyp_1738

end ConvexMeasureNs1754

end ArtinDedekindLSeries.CombinatoricsGraphNs150
