import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CombinatoricsGraphNs
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42

theorem exp_card_le_of_abs_lem {n : ℕ} {σ : Type} [Fintype σ] (J t artinGaloisDef_1300 : ℝ) (z : σ → ℝ)
    (matrix_eq_zero_lem_168 : 20 ≤ J) (diff_on_diff_exists_lem_8 : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (h_le_hyp_7330 : artinGaloisDef_1300 = 11 * t)
    (hz : ∀ α, t ^ 2 ≤ z α) (hcard : (Fintype.card σ : ℝ) ≤ J) :
    ∑ α, 2 * Real.exp (n * artinGaloisDef_1300 - z α) ≤ J⁻¹ := by
  have h_lt_hyp_1466 : 0 < J := by linarith
  have h_log_le_hyp_1168 : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by linarith
  have h3 : 3 * Real.log J = Real.log (J ^ 3) := by rw [Real.log_pow]; norm_num
  have hw : Real.exp (-(3 * Real.log J)) = (J ^ 3)⁻¹ := by
    rw [Real.exp_neg, h3, Real.exp_log (by positivity)]
  have h_abs_hyp_36 : ∀ α, 2 * Real.exp (n * artinGaloisDef_1300 - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    intro α
    rw [← hw]
    have h1 : (n : ℝ) * artinGaloisDef_1300 - z α ≤ -(3 * Real.log J) := by
      rw [h_le_hyp_7330]
      have := hz α
      nlinarith [mul_nonneg matrix_linear_exists_lem_1318 (sub_nonneg.2 ht)]
    have := Real.exp_le_exp.mpr h1
    linarith
  have hc0 : (0 : ℝ) ≤ 2 * (J ^ 3)⁻¹ := by positivity
  calc ∑ α, 2 * Real.exp (n * artinGaloisDef_1300 - z α) ≤ ∑ _α : σ, 2 * (J ^ 3)⁻¹ :=
        Finset.sum_le_sum fun α _ => h_abs_hyp_36 α
    _ = (Fintype.card σ : ℝ) * (2 * (J ^ 3)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ J * (2 * (J ^ 3)⁻¹) := mul_le_mul_of_nonneg_right hcard hc0
    _ = 2 / J * J⁻¹ := by field_simp <;> ring
    _ ≤ 1 * J⁻¹ := by
        have : 2 / J ≤ 1 := by rw [div_le_one h_lt_hyp_1466]; linarith
        exact mul_le_mul_of_nonneg_right this (inv_nonneg.2 h_lt_hyp_1466.le)
    _ = J⁻¹ := one_mul _

theorem combinatorics_graph_eq_lem_1670 (hR : IsCoreArithmeticEqPred1736) : IsCardLePred128 := by
  obtain ⟨h_step_hyp_51402, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π hN hB hC hz hcard
  have h := h_step_hyp_51402 S Z z π hC
  have hs := exp_card_le_of_abs_lem (n := n) J t S.artinGaloisDef_1300 z hB.combinatorics_graph_le_lem_480 hB.log_le_lem_222 hB.prop_fld_270.2.1 hN.artinGaloisDef_1300 hz hcard
  unfold ConvexMeasureNs1988 ConvexMeasureNs412.ConvexMeasureNs2124 at h ⊢
  obtain ⟨B, hBc, hq⟩ := h
  refine ⟨B, hBc, fun P hP h_le_hyp_15198 => ?_⟩
  obtain ⟨E, val_fld_2826, val_fld_1674⟩ := hq P hP h_le_hyp_15198
  exact ⟨E, val_fld_2826, val_fld_1674.trans (by linarith)⟩

theorem combinatorics_graph_le_lem_1546 : IsCoreArithmeticEqPred856 := fun _ _ hR => combinatorics_graph_eq_lem_1670 hR

theorem tol (J : ℝ) (matrix_eq_zero_lem_168 : 64 ≤ J) :
    J⁻¹ ^ 4 + J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) ∧ 2 * J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by
  have h_lt_hyp_1466 : 0 < J := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = J ^ (-1 / 6 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.rpow_nonneg h_lt_hyp_1466.le _
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, s ^ k = J ^ (-1 / 6 * (k : ℝ)) := by
    intro k; rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1466.le]
  have core_arithmetic_eq_lem_23628 : s ^ 6 = J⁻¹ := by
    rw [deriv_coeff_nat_deg_le_lem_6, show (-1 / 6 * ((6 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  have h2 : s ^ 2 = J ^ (-1 / 3 : ℝ) := by
    rw [deriv_coeff_nat_deg_le_lem_6, show (-1 / 6 * ((2 : ℕ) : ℝ)) = -1 / 3 by norm_num]
  have h3 : s ^ 3 = J ^ (-1 / 2 : ℝ) := by
    rw [deriv_coeff_nat_deg_le_lem_6, show (-1 / 6 * ((3 : ℕ) : ℝ)) = -1 / 2 by norm_num]
  have hJi : J⁻¹ ≤ 1 / 64 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) matrix_eq_zero_lem_168
  have h_le_hyp_1738 : s ≤ 1 / 2 := by
    by_contra h
    push_neg at h
    have : (1 / 2 : ℝ) ^ 6 < s ^ 6 := by gcongr
    rw [core_arithmetic_eq_lem_23628] at this
    norm_num at this
    linarith
  have h_le_hyp_12202 : J⁻¹ ^ 4 = s ^ 2 * s ^ 22 := by rw [← core_arithmetic_eq_lem_23628, ← pow_mul, ← pow_add]
  have h_step_hyp_13280 : s ^ 22 ≤ 1 / 2 := (pow_le_of_le_one hs0 (by linarith) (by norm_num)).trans h_le_hyp_1738
  rw [← h2, ← h3, h_le_hyp_12202]
  have det_eq_lem_132 : 0 ≤ s ^ 2 := by positivity
  constructor
  · have e : s ^ 3 = s ^ 2 * s := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_13280 det_eq_lem_132, mul_le_mul_of_nonneg_left h_le_hyp_1738 det_eq_lem_132]
  · nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_1738 hs0]

theorem card_sum_eq_lem_46 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ]
    [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    cardSumDef_10 S z a = (1 + S.hL) * ∑ α, mass_2 n S.κ (fun j => a (α, j)) * z α + S.galoisPrimeDef_2 * ∑ x, (a x : ℝ) +
      Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2) := by
  unfold cardSumDef_10
  congr 1
  simp only [Heights.mass_2, Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem sum_eq_of_cont_measurable_lem {n : ℕ} {σ : Type} [Fintype σ] (κ : ℝ) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    ∑ α, mass_2 n κ (fun j => a (α, j)) * z α = ∑ x : σ × Fin n,
        (a x : ℝ) * (((x.2 : ℕ) + 1) * κ * z x.1) := by
  simp only [Heights.mass_2, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

set_option maxHeartbeats 1600000 in
theorem combinatorics_graph_eq_lem_402 (hW : IsCoreArithmeticEqPred1778) (hR : IsCoreArithmeticEqPred1736) : IsCardSumExistsPred := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h_le_hyp_12420⟩ := hW
  obtain ⟨-, -, -, -, -, -, -, -, h_step_hyp_9670, -, h_step_hyp_10942, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π a hN hB hz hπ hcard ha
  obtain ⟨-, matrix_linear_mem_lem_1702, h_step_hyp_30140⟩ := h_le_hyp_12420 S b C J t hN hB
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_eq_hyp_5450 := hB.prop_fld_270.2.1
  have h_le_hyp_9176 : 20 ≤ t := by linarith
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by linarith
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by linarith
  have hnt : (n : ℝ) ≤ t := by linarith
  have hb20 : 20 ≤ b := hB.prop_fld_530
  have h_ideal_le_hyp_14 : t ^ (10 * (b + 30)) ≤ J := hB.prop_fld_18
  have htJ : t ^ 2 ≤ J := (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)).trans h_ideal_le_hyp_14
  have h_le_hyp_364 : 400 ≤ J := by nlinarith
  have h_lt_hyp_1466 : 0 < J := by linarith
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hax : ∀ x, (a x : ℝ) ≤ t ^ 3 := fun x =>
    (Finset.single_le_sum (f := fun y => (a y : ℝ)) (fun y _ => (a y).2)
        (Finset.mem_univ x)).trans ha
  have hK : (Fintype.card (σ × Fin n) : ℝ) ≤ t ^ 7 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  have hK0 : (0 : ℝ) ≤ Fintype.card (σ × Fin n) := Nat.cast_nonneg _
  have h_le_hyp_4824 : (0 : ℝ) ≤ t ^ b := by positivity
  have val_fld_5668 : t ^ b ≤ (S.lam : ℝ) := by rw [hN.lam]; exact Nat.le_ceil _
  have hL2 : (S.lam : ℝ) ≤ t ^ b + 1 := by rw [hN.lam]; exact (Nat.ceil_lt_add_one h_le_hyp_4824).le
  have h_le_hyp_4022 : (0 : ℝ) ≤ S.lam := S.lam.2
  have h_le_hyp_1158 : 1 ≤ t ^ b := one_le_pow₀ core_arithmetic_eq_lem_1284
  obtain ⟨h_step_hyp_58214, h_step_hyp_13698⟩ := tol J (by linarith)
  have hp0 : 0 ≤ J ^ (-1 / 3 : ℝ) := Real.rpow_nonneg h_lt_hyp_1466.le _
  have infPlaceFinPlaceDiscrDef : 0 ≤ J ^ (-1 / 2 : ℝ) := Real.rpow_nonneg h_lt_hyp_1466.le _
  have hπ' : max π 0 ≤ J ^ (-1 / 2 : ℝ) := max_le hπ infPlaceFinPlaceDiscrDef
  have hz' : ∀ α, z α ∈ S.sizes ∧ Sized2 (Z α) (z α) (max π 0) := fun α =>
    ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩
  have polynomial_rings_eq_lem_1442 : 0 ≤ S.val_fld_44 + max π 0 + J ^ (-1 / 3 : ℝ) := by
    have := hN.val_fld_44.1; have := le_max_right π 0; linarith
  have polynomial_rings_eq_lem_774 : S.val_fld_44 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) := by
    have := hN.val_fld_44.2; linarith
  have h_le_hyp_5456 : S.val_fld_44 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by linarith
  have hρ := hN.val_fld_2806
  have hr : ∀ x, ⌈(a x : ℝ) * S.val_fld_2806⌉₊ + 1 ≤ ⌈t ^ 3 * (S.val_fld_2806 : ℝ)⌉₊ + 1 := fun x =>
    Nat.add_le_add_right (Nat.ceil_mono (mul_le_mul_of_nonneg_right (hax x) (Nat.cast_nonneg _))) 1
  have hrR : ((⌈t ^ 3 * (S.val_fld_2806 : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ t ^ (b + 8) + 2 := by
    have h1 := Nat.ceil_lt_add_one (mul_nonneg (pow_nonneg matrix_linear_exists_lem_1318 3) (Nat.cast_nonneg S.val_fld_2806))
    have h2 : t ^ 3 * (S.val_fld_2806 : ℝ) ≤ t ^ (b + 8) := by
      calc t ^ 3 * (S.val_fld_2806 : ℝ) ≤ t ^ 3 * t ^ (b + 5) := mul_le_mul_of_nonneg_left hρ (by positivity)
        _ = t ^ (b + 8) := by ring
    push_cast
    linarith
  have hKr : (((Fintype.card (σ × Fin n)) * (⌈t ^ 3 * (S.val_fld_2806 : ℝ)⌉₊ + 1) : ℕ) : ℝ) ≤
      t ^ (b + 16) := by
    rw [Nat.cast_mul]
    have h1 : (Fintype.card (σ × Fin n) : ℝ) * ((⌈t ^ 3 * (S.val_fld_2806 : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤
        t ^ 7 * (t ^ (b + 8) + 2) :=
      mul_le_mul hK hrR (Nat.cast_nonneg _) (by positivity)
    have e1 : t ^ 7 * (t ^ (b + 8) + 2) = t ^ (b + 15) + 2 * t ^ 7 := by ring
    have e2 : t ^ (b + 16) = t * t ^ (b + 15) := by ring
    have h7 : t ^ 7 ≤ t ^ (b + 15) := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)
    have hpos : 0 ≤ t ^ (b + 15) := by positivity
    nlinarith
  have h4 : (t ^ (b + 16)) ^ 4 ≤ J := by
    calc (t ^ (b + 16)) ^ 4 = t ^ (4 * b + 64) := by ring
      _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)
      _ ≤ J := h_ideal_le_hyp_14
  have val_prod_le_lem_4 : t ^ (b + 16) ≤ J ^ (1 / 4 : ℝ) := by
    calc t ^ (b + 16) = ((t ^ (b + 16)) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ J ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by positivity)
      _ = J ^ (1 / 4 : ℝ) := by norm_num
  have h_le_hyp_14146 : Fintype.card (σ × Fin n) * (⌈t ^ 3 * (S.val_fld_2806 : ℝ)⌉₊ + 1) ≤ S.CombinatoricsGraphNs470 := by
    rw [hN.CombinatoricsGraphNs470]; exact Nat.le_floor (hKr.trans val_prod_le_lem_4)
  have h_le_hyp_582 : (S.CombinatoricsGraphNs470 : ℝ) ^ 2 ≤ J := by
    have h1 : (S.CombinatoricsGraphNs470 : ℝ) ≤ J ^ (1 / 4 : ℝ) := by
      rw [hN.CombinatoricsGraphNs470]; exact Nat.floor_le (Real.rpow_nonneg h_lt_hyp_1466.le _)
    have h2 : (J ^ (1 / 4 : ℝ)) ^ 4 = J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1466.le]; norm_num
    have h3 : (1 : ℝ) ≤ S.CombinatoricsGraphNs470 := by exact_mod_cast S.one_le
    calc (S.CombinatoricsGraphNs470 : ℝ) ^ 2 ≤ (S.CombinatoricsGraphNs470 : ℝ) ^ 4 := pow_le_pow_right₀ h3 (by norm_num)
      _ ≤ (J ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
      _ = J := h2
  obtain ⟨y, cardDef_78, h_step_hyp_22994, hD, h_step_hyp_11990⟩ := h_step_hyp_9670 S Z z (max π 0) (J ^ (-1 / 3 : ℝ)) a _ hz' hr h_le_hyp_14146 h_le_hyp_5456
  have h_step_hyp_1130 : S.hL = 3 / √t := hN.hL
  have hsq : 3 ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have h_le_hyp_7788 : 0 < √t := by linarith
  have h3s : 3 / √t ≤ 1 := (div_le_one h_le_hyp_7788).2 hsq
  have h_le_hyp_11160 : 0 ≤ 3 / √t := by positivity
  have h_le_hyp_5262 := S.prop_fld_2326
  have hκ : S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2 := hN.ackermannBound.2.1.trans hN.ackermannBound.2.2.2
  set L : ℝ := (S.lam : ℝ) with h_log_abs_hyp_20
  set M : ℝ := ∑ α, mass_2 n S.κ (fun j => a (α, j)) * z α with h_step_hyp_22732
  have hsplit := card_sum_eq_lem_46 S z a
  rw [← h_step_hyp_22732, h_step_hyp_1130] at hsplit
  have hX : t ^ 26 ≤ L ^ 2 / t ^ 14 := by
    rw [le_div_iff₀ (by positivity)]
    calc t ^ 26 * t ^ 14 = (t ^ 20) ^ 2 := by ring
      _ ≤ (t ^ b) ^ 2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 hb20) 2
      _ ≤ L ^ 2 := pow_le_pow_left₀ h_le_hyp_4824 val_fld_5668 2
  have h_lt_hyp_154 : S.galoisPrimeDef_2 * ∑ x, (a x : ℝ) ≤ L ^ 2 / t ^ 14 * J := by
    calc S.galoisPrimeDef_2 * ∑ x, (a x : ℝ) ≤ L ^ 2 * J / t ^ 17 * t ^ 3 :=
          mul_le_mul hN.galoisPrimeDef_2.2 ha ha0 (by positivity)
      _ = L ^ 2 / t ^ 14 * J := by field_simp <;> ring
  have hc : (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2) ≤ 2 * t ^ 9 * J := by
    have h1 : 2 * S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2 ≤ 2 * t ^ 2 * J := by
      have h_step_hyp_14068 : (0 : ℝ) ≤ (S.CombinatoricsGraphNs470 : ℝ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hN.c₀ h_step_hyp_14068
      have := mul_le_mul_of_nonneg_left h_le_hyp_582 (sq_nonneg t)
      linarith
    calc (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2)
        ≤ (Fintype.card (σ × Fin n) : ℝ) * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_left h1 hK0
      _ ≤ t ^ 7 * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * t ^ 9 * J := by ring
  have h_step_hyp_47216 : S.galoisPrimeDef_2 * ∑ x, (a x : ℝ) + (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.CombinatoricsGraphNs470 : ℝ) ^ 2)
      ≤ L ^ 2 * J / t ^ 13 := by
    have e : L ^ 2 * J / t ^ 13 = L ^ 2 / t ^ 14 * t * J := by field_simp <;> ring
    rw [e]
    have h_eq_hyp_32 : t ^ 9 ≤ t ^ 26 := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)
    have h_step_hyp_61424 : 0 ≤ L ^ 2 / t ^ 14 := by positivity
    have : 2 * t ^ 9 ≤ L ^ 2 / t ^ 14 * (t - 1) := by
      have hA : t ^ 26 * 19 ≤ t ^ 26 * (t - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hB' := mul_le_mul_of_nonneg_right hX (by linarith : (0 : ℝ) ≤ t - 1)
      have : (0 : ℝ) ≤ t ^ 9 := by positivity
      linarith
    have h_step_hyp_51740 := mul_le_mul_of_nonneg_right this h_lt_hyp_1466.le
    have e2 : L ^ 2 / t ^ 14 * (t - 1) * J = L ^ 2 / t ^ 14 * t * J - L ^ 2 / t ^ 14 * J := by ring
    have matrix_linear_eq_lem_9940 : 2 * t ^ 9 * J = 2 * t ^ 9 * J := rfl
    linarith
  have h_le_hyp_8280 : cardSumDef_10 S z a ≤ (1 + 3 / √t) * M + L ^ 2 * J / t ^ 13 := by
    rw [hsplit]; linarith
  have hMb : M ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [h_step_hyp_22732, sum_eq_of_cont_measurable_lem]
    have h_abs_hyp_36 : ∀ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1) ≤
        (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
      intro x
      have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
        have : (x.2 : ℕ) + 1 ≤ n := x.2.isLt
        have : (((x.2 : ℕ) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this; linarith
      have hzx := hN.sizes _ (hz x.1).1
      have h_step_hyp_21172 : 0 ≤ z x.1 := (sq_nonneg t).trans hzx.1
      apply mul_le_mul_of_nonneg_left _ (a x).2
      apply mul_le_mul _ hzx.2 h_step_hyp_21172 (by positivity)
      exact mul_le_mul hj hκ h_le_hyp_5262 matrix_linear_exists_lem_1318
    calc ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1)
        ≤ ∑ x : σ × Fin n, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) :=
            Finset.sum_le_sum fun x _ => h_abs_hyp_36 x
      _ = (∑ x, (a x : ℝ)) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by rw [Finset.sum_mul]
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := mul_le_mul_of_nonneg_right ha (by positivity)
  have h_le_hyp_13882 : L ^ 2 ≤ 4 * (t ^ b) ^ 2 := by
    have := pow_le_pow_left₀ h_le_hyp_4022 (by linarith : L ≤ 2 * t ^ b) 2
    linarith [show (2 * t ^ b) ^ 2 = 4 * (t ^ b) ^ 2 by ring]
  have hJ2 : t ^ (2 * b + 7) ≤ J := (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)).trans h_ideal_le_hyp_14
  have h_le_hyp_2350 : cardSumDef_10 S z a ≤ J ^ 3 / 2 := by
    have h1 : (1 + 3 / √t) * M ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) := by
      calc (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_left hMb (by linarith)
        _ ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : L ^ 2 * J / t ^ 13 ≤ L ^ 2 * J := div_le_self (by positivity) (one_le_pow₀ core_arithmetic_eq_lem_1284)
    have h3 : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J ≤ t ^ (2 * b + 7) * J := by
      have e : t ^ (2 * b + 7) = (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by ring
      have polynomial_rings_le_lem_24 : 8000 ≤ t ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) h_le_hyp_9176 3
        norm_num at this; linarith
      have matrix_linear_prop_lem_1010 : 1 ≤ t ^ 4 := one_le_pow₀ core_arithmetic_eq_lem_1284
      have hA : 0 ≤ (t ^ b) ^ 2 * t ^ 4 := by positivity
      rw [e]
      have : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J =
          (8 / 5 * t ^ 4 + 1) * L ^ 2 * J := by ring
      rw [this]
      have h_log_height_hyp_48 : (8 / 5 * t ^ 4 + 1) * L ^ 2 ≤ (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) :=
        mul_le_mul_of_nonneg_left h_le_hyp_13882 (by positivity)
      have : (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) ≤ (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by
        have witt_subspace_eq_lem_336 := mul_le_mul_of_nonneg_left matrix_linear_prop_lem_1010 (sq_nonneg (t ^ b))
        have core_arithmetic_exists_lem_182 := mul_le_mul_of_nonneg_right polynomial_rings_le_lem_24 hA
        linarith
      have := mul_le_mul_of_nonneg_right (h_log_height_hyp_48.trans this) h_lt_hyp_1466.le
      linarith
    have h4 : t ^ (2 * b + 7) * J ≤ J * J := mul_le_mul_of_nonneg_right hJ2 h_lt_hyp_1466.le
    have h5 : J * J ≤ J ^ 3 / 2 := by
      have := mul_le_mul_of_nonneg_left h_le_hyp_364 (mul_self_nonneg J)
      nlinarith [mul_self_nonneg J]
    linarith
  refine ⟨y, cardDef_78, h_step_hyp_22994.mono (Nat.le_floor hKr), ⟨cardDef_78, h_step_hyp_22994.mono h_le_hyp_14146, ?_⟩, hD.trans h_le_hyp_8280, ?_⟩
  · rw [hN.AbelianHeightsNs490]; have : (0 : ℝ) ≤ J ^ 3 := by positivity
    linarith
  · refine h_step_hyp_10942 S Z (fun P E => S.ζ P E a) y _ _ _ _ _ _ h_step_hyp_11990 ?_ le_rfl ?_
    ·
      have hf := h_step_hyp_30140 _ polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_774
      have h_mem_hyp_3708 := hN.eL
      have h_le_hyp_40 : S.mvpoly_poly_eq_lem_4 ≤ 3 := by
        have : J ^ (-7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
            (by norm_num)
        linarith
      have h_card_le_hyp_196 : (Fintype.card (σ × Fin n) : ℝ) * (2 + S.mvpoly_poly_eq_lem_4) ≤ 5 * t ^ 7 := by
        calc (Fintype.card (σ × Fin n) : ℝ) * (2 + S.mvpoly_poly_eq_lem_4) ≤ (Fintype.card (σ × Fin n) : ℝ) * 5 :=
              mul_le_mul_of_nonneg_left (by linarith) hK0
          _ ≤ t ^ 7 * 5 := mul_le_mul_of_nonneg_right hK (by norm_num)
          _ = 5 * t ^ 7 := by ring
      have h1 : 1 / t ^ 5 + 1 / t ^ 6 ≤ 1 / t ^ 4 := by
        have e : 1 / t ^ 5 + 1 / t ^ 6 = 1 / t ^ 4 * (1 / t + 1 / t ^ 2) := by field_simp <;> ring
        rw [e]
        have : 1 / t ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) h_le_hyp_9176
        have : 1 / t ^ 2 ≤ 1 / 400 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        have : 0 ≤ 1 / t ^ 4 := by positivity
        have := mul_le_mul_of_nonneg_left (by linarith : 1 / t + 1 / t ^ 2 ≤ 1) this
        linarith
      have h2 : 5 * t ^ 7 ≤ L / t ^ 4 := by
        rw [le_div_iff₀ (by positivity)]
        have : t ^ 12 ≤ t ^ b := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by omega)
        have e : 5 * t ^ 7 * t ^ 4 = 5 * t ^ 11 := by ring
        have e2 : t ^ 12 = t * t ^ 11 := by ring
        have : 0 ≤ t ^ 11 := by positivity
        have := mul_le_mul_of_nonneg_right h_le_hyp_9176 this
        linarith
      set MatrixLinearNs2200 : ℝ := ∑ x, (a x : ℝ) with h_sum_hyp_320
      calc MatrixLinearNs2200 * (S.eL + S.coreArithmeticDef_620 (S.val_fld_44 + max π 0 + J ^ (-1 / 3 : ℝ))) +
            (Fintype.card (σ × Fin n) : ℝ) * (2 + S.mvpoly_poly_eq_lem_4)
          ≤ MatrixLinearNs2200 * (L * (4 / t ^ 3 + 1 / t ^ 5) + L / t ^ 6) + 5 * t ^ 7 :=
            add_le_add (mul_le_mul_of_nonneg_left (add_le_add h_mem_hyp_3708 hf) ha0) h_card_le_hyp_196
        _ = 4 * MatrixLinearNs2200 * L / t ^ 3 + MatrixLinearNs2200 * L * (1 / t ^ 5 + 1 / t ^ 6) + 5 * t ^ 7 := by ring
        _ ≤ 4 * MatrixLinearNs2200 * L / t ^ 3 + MatrixLinearNs2200 * L * (1 / t ^ 4) + L / t ^ 4 :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (mul_nonneg ha0 h_le_hyp_4022))) h2
        _ = L * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + MatrixLinearNs2200) / t ^ 4) := by
            rw [← Finset.sum_div, ← h_sum_hyp_320]; ring
    ·
      rw [hN.η, div_eq_mul_inv, inv_pow, inv_inv]
      have : 0 ≤ J ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right h_le_hyp_2350 this
      linarith

theorem combinatorics_graph_eq_lem_6030 : IsCoreArithmeticEqPred2582 := fun _ hW hR => combinatorics_graph_eq_lem_402 hW hR

end Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CombinatoricsGraphNs
