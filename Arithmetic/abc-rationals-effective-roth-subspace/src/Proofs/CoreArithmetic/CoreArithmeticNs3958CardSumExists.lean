import Proofs.CombinatoricsGraph.CoreArithmeticNs3958CombinatoricsGraphEq
import Proofs.CoreArithmetic.CoreArithmeticNs3958CoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3958AbsLePrime
import Proofs.CombinatoricsGraph.CoreArithmeticNs3958ExpLeLog

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.CoreArithmeticNs3958

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

def IsCardSumExistsPred4 : Prop :=
  ∀ {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → convexMeasureDef_228) (z : σ → ℝ) (π : ℝ) (a : σ × Fin n → ℝ≥0),
    CardStruct30 S b J t → LogStruct44 n b C S.schemesCurvesDef_788 J t → (∀ α, z α ∈ S.sizes ∧ NormAbsStruct (Z
        α) (z α) π) →
        π ≤ J ^ (-1 / 2 : ℝ) →
    ((Fintype.card σ : ℝ) * n ≤ t ^ 7) → ∑ x, (a x : ℝ) ≤ t ^ 3 →
    ∃ y, A.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y ⌊t ^ (b + 16)⌋₊ ∧ S.ArtinGaloisNs2078 y ∧
      d.D y ≤ (1 + 3 / √(t)) * ∑ α,
          mass_2 n S.κ (fun j => a (α, j)) * z α + (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      CoreArithmeticNs2784 S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5)

private lemma core_arithmetic_le_lem_3884 {J : ℝ} (matrix_eq_zero_lem_168 : 64 ≤ J) :
    J⁻¹ ^ 4 + J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) ∧ 2 * J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by
  have h_lt_hyp_1466 : 0 < J := by linarith
  set s := J ^ (-1 / 6 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg h_lt_hyp_1466.le _
  have deriv_coeff_nat_deg_le_lem_6 (k : ℕ) : s ^ k = J ^ (-1 / 6 * (k : ℝ)) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1466.le]
  have core_arithmetic_eq_lem_23628 : s ^ 6 = J⁻¹ := by rw [deriv_coeff_nat_deg_le_lem_6]; norm_num [Real.rpow_neg_one]
  have h2 : s ^ 2 = J ^ (-1 / 3 : ℝ) := by rw [deriv_coeff_nat_deg_le_lem_6]; norm_num
  have h3 : s ^ 3 = J ^ (-1 / 2 : ℝ) := by rw [deriv_coeff_nat_deg_le_lem_6]; norm_num
  have h_le_hyp_1738 : s ≤ 1 / 2 := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by norm_num) ?_
    rw [core_arithmetic_eq_lem_23628]
    calc J⁻¹ ≤ 64⁻¹ := inv_anti₀ (by norm_num) matrix_eq_zero_lem_168
      _ = (1 / 2) ^ 6 := by norm_num
  rw [← h2, ← h3, ← core_arithmetic_eq_lem_23628]
  have h_step_hyp_13280 : s ^ 22 ≤ 1 / 2 := (pow_le_of_le_one hs0 (by linarith) (by norm_num)).trans h_le_hyp_1738
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_13280 (pow_nonneg hs0 2),
      mul_le_mul_of_nonneg_left h_le_hyp_1738 (pow_nonneg hs0 2)]
  · nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_1738 hs0]

private lemma core_arithmetic_prop_of_sum_lem_142 {n : ℕ} {σ : Type} [Fintype σ] (κ : ℝ) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    ∑ α, mass_2 n κ (fun j => a (α, j)) * z α =
      ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * κ * z x.1) := by
  simp only [Heights.mass_2, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma card_sum_eq_lem_34 {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : CoreArithmeticNs1672 d n) {σ :
    Type}
    [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    cardSumDef_8 S z a =
      (1 + S.coreArithmeticDef_1112) * ∑ α, mass_2 n S.κ
          (fun j => a (α, j)) * z α + S.coreArithmeticDef_672 * ∑ x, (a x : ℝ) +
        Fintype.card (σ × Fin n) * (2 * S.schemesCurvesDef_788 * (S.core_arithmetic_le_lem_1038 : ℝ) ^ 2) := by
  simp only [cardSumDef_8, Heights.mass_2, Finset.mul_sum, Finset.sum_mul,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma core_arithmetic_le_lem_2662 {t : ℝ} {K ρ b : ℕ} (ht : 20 ≤ t) (hK : (K : ℝ) ≤ t ^ 7)
    (hρ : (ρ : ℝ) ≤ t ^ (b + 5)) : ((K * (⌈t ^ 3 * ρ⌉₊ + 1) : ℕ) : ℝ) ≤ t ^ (b + 16) := by
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by linarith
  have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ t ^ 3 * (ρ : ℝ))
  have h2 : t ^ 3 * (ρ : ℝ) ≤ t ^ (b + 8) :=
    (mul_le_mul_of_nonneg_left hρ (by positivity)).trans_eq (by ring)
  have h7 : t ^ 7 ≤ t ^ (b + 15) := pow_le_pow_right₀ (by linarith) (by omega)
  push_cast
  calc (K : ℝ) * (⌈t ^ 3 * ρ⌉₊ + 1) ≤ t ^ 7 * (t ^ (b + 8) + 2) :=
        mul_le_mul hK (by linarith) (by positivity) (by positivity)
    _ = t ^ (b + 15) + 2 * t ^ 7 := by ring
    _ ≤ t ^ (b + 16) := by
        nlinarith [show t ^ (b + 16) = t * t ^ (b + 15) by ring, pow_nonneg matrix_linear_exists_lem_1318 (b + 15)]

private lemma core_arithmetic_le_lem_4638 {t J : ℝ} {b : ℕ} (ht : 1 ≤ t) (matrix_eq_zero_lem_168 : t ^ (10 * (b + 30)) ≤ J) :
    t ^ (b + 16) ≤ J ^ (1 / 4 : ℝ) := by
  have h4 : (t ^ (b + 16)) ^ 4 ≤ J := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ ht (by omega)).trans matrix_eq_zero_lem_168
  calc t ^ (b + 16) = ((t ^ (b + 16)) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ J ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by positivity)
    _ = J ^ (1 / 4 : ℝ) := by norm_num

private lemma core_arithmetic_le_lem_300 {R : ℕ} {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) (hR : 1 ≤ R)
    (h : (R : ℝ) ≤ J ^ (1 / 4 : ℝ)) : (R : ℝ) ^ 2 ≤ J := by
  have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  calc (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    _ ≤ (J ^ (1 / 4 : ℝ)) ^ 4 := by gcongr
    _ = J := by rw [← Real.rpow_natCast, ← Real.rpow_mul matrix_eq_zero_lem_168]; norm_num

private lemma core_arithmetic_le_lem_3710 {t L J galoisPrimeDef_2 s K c R : ℝ} (ht : 20 ≤ t) (hL : t ^ 20 ≤ L) (matrix_eq_zero_lem_168 : 0 ≤ J)
    (h_lt_hyp_154 : galoisPrimeDef_2 ≤ L ^ 2 * J / t ^ 17) (hs0 : 0 ≤ s) (hs : s ≤ t ^ 3) (hK0 : 0 ≤ K)
    (hK : K ≤ t ^ 7) (hc : c ≤ t ^ 2) (hR : R ^ 2 ≤ J) :
    galoisPrimeDef_2 * s + K * (2 * c * R ^ 2) ≤ L ^ 2 * J / t ^ 13 := by
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  set X := L ^ 2 / t ^ 14 with hX
  have h_le_hyp_2262 : t ^ 26 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    calc t ^ 26 * t ^ 14 = (t ^ 20) ^ 2 := by ring
      _ ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL 2
  have h1 : galoisPrimeDef_2 * s ≤ X * J :=
    calc galoisPrimeDef_2 * s ≤ L ^ 2 * J / t ^ 17 * t ^ 3 := mul_le_mul h_lt_hyp_154 hs hs0 (by positivity)
      _ = X * J := by rw [hX]; field_simp
  have hcR : c * R ^ 2 ≤ t ^ 2 * J :=
    (mul_le_mul_of_nonneg_right hc (sq_nonneg R)).trans
      (mul_le_mul_of_nonneg_left hR (sq_nonneg t))
  have h2 : K * (2 * c * R ^ 2) ≤ 2 * t ^ 9 * J :=
    calc K * (2 * c * R ^ 2) ≤ K * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_left (by linarith) hK0
      _ ≤ t ^ 7 * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * t ^ 9 * J := by ring
  have h_eq_hyp_32 : 2 * t ^ 9 ≤ X * (t - 1) := by
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t) (by norm_num : 9 ≤ 26),
      pow_nonneg matrix_linear_exists_lem_1318.le 9]
  have e : L ^ 2 * J / t ^ 13 = X * J + X * (t - 1) * J := by rw [hX]; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_right h_eq_hyp_32 matrix_eq_zero_lem_168]

private lemma padic_val_log_le_of_prime_lem {t L J M h : ℝ} {b : ℕ} (ht : 20 ≤ t) (infPlaceFinPlaceDiscrDef : 0 ≤ h) (hh : h ≤ 1)
    (hM : M ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) (h_le_hyp_4022 : 0 ≤ L) (hL : L ≤ 2 * t ^ b)
    (matrix_eq_zero_lem_168 : (t ^ b) ^ 2 * t ^ 7 ≤ J) (h_le_hyp_364 : 400 ≤ J) :
    (1 + h) * M + L ^ 2 * J / t ^ 13 ≤ J ^ 3 / 2 := by
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by linarith
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  have h1 : (1 + h) * M ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
    (mul_le_mul_of_nonneg_left hM (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h2 : L ^ 2 * J / t ^ 13 ≤ L ^ 2 * J := div_le_self (by positivity) (one_le_pow₀ core_arithmetic_eq_lem_1284)
  have hL2 : L ^ 2 ≤ 4 * (t ^ b) ^ 2 := by nlinarith
  have polynomial_rings_le_lem_24 : 8000 ≤ t ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 3]
  have matrix_linear_prop_lem_1010 : 1 ≤ t ^ 4 := one_le_pow₀ core_arithmetic_eq_lem_1284
  have hB : 0 ≤ (t ^ b) ^ 2 := sq_nonneg _
  have h3 : (8 / 5 * t ^ 4 + 1) * L ^ 2 ≤ (t ^ b) ^ 2 * t ^ 7 := by
    rw [show t ^ 7 = t ^ 4 * t ^ 3 by ring]
    nlinarith [mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ 8 / 5 * t ^ 4 + 1),
      mul_le_mul_of_nonneg_left matrix_linear_prop_lem_1010 hB,
      mul_le_mul_of_nonneg_left polynomial_rings_le_lem_24 (mul_nonneg hB (by positivity : (0 : ℝ) ≤ t ^ 4))]
  have h4 := mul_le_mul_of_nonneg_right (h3.trans matrix_eq_zero_lem_168) h_lt_hyp_1466
  have e : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J =
      (8 / 5 * t ^ 4 + 1) * L ^ 2 * J := by ring
  nlinarith [mul_self_nonneg J]

private lemma combinatorics_graph_le_lem_848 {t L s K e f tr : ℝ} (ht : 20 ≤ t) (hL : t ^ 12 ≤ L) (hs : 0 ≤ s)
    (hK0 : 0 ≤ K) (hK : K ≤ t ^ 7) (he : e ≤ L * (4 / t ^ 3 + 1 / t ^ 5)) (hf : f ≤ L / t ^ 6)
    (matrix_linear_mem_lem_1702 : tr ≤ 3) : s * (e + f) + K * (2 + tr) ≤ L * (4 * (s / t ^ 3) + (1 + s) / t ^ 4) := by
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have h_le_hyp_4022 : 0 ≤ L := (by positivity : (0 : ℝ) ≤ t ^ 12).trans hL
  have hu0 : 0 ≤ 1 / t := by positivity
  have hu : 1 / t ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) ht
  have h1 : 1 / t ^ 5 + 1 / t ^ 6 ≤ 1 / t ^ 4 := by
    simp only [← one_div_pow]
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : 1 / t + (1 / t) ^ 2 ≤ 1)
      (pow_nonneg hu0 4)]
  have h2 : 5 * t ^ 7 ≤ L / t ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show t ^ 12 = t * t ^ 11 by ring, pow_nonneg matrix_linear_exists_lem_1318.le 11]
  have h_card_le_hyp_196 : K * (2 + tr) ≤ 5 * t ^ 7 := by nlinarith
  calc s * (e + f) + K * (2 + tr) ≤ s * (L * (4 / t ^ 3 + 1 / t ^ 5) + L / t ^ 6) + 5 * t ^ 7 :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add he hf) hs) h_card_le_hyp_196
    _ = 4 * (s / t ^ 3) * L + s * L * (1 / t ^ 5 + 1 / t ^ 6) + 5 * t ^ 7 := by ring
    _ ≤ 4 * (s / t ^ 3) * L + s * L * (1 / t ^ 4) + L / t ^ 4 :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (mul_nonneg hs h_le_hyp_4022))) h2
    _ = L * (4 * (s / t ^ 3) + (1 + s) / t ^ 4) := by ring

theorem core_arithmetic_eq_lem_11072 : IsCardSumExistsPred4 := by
  intro A d n S σ _ _ b C J t Z z π a hN hB hz hπ hcard ha
  obtain ⟨-, matrix_linear_mem_lem_1702, h_step_hyp_30140⟩ := core_arithmetic_le_lem_6542 S b C J t hN hB
  have core_arithmetic_eq_lem_4152 : (n : ℝ) + 1 ≤ t := by linarith [hB.prop_fld_2310.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h_le_hyp_9176 : 20 ≤ t := by linarith [hB.prop_fld_2310.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by linarith
  have h_step_hyp_4044 {k l : ℕ} (h : k ≤ l) : t ^ k ≤ t ^ l := pow_le_pow_right₀ core_arithmetic_eq_lem_1284 h
  have h_ideal_le_hyp_14 : t ^ (10 * (b + 30)) ≤ J := hB.prop_fld_2026
  have hb20 : 20 ≤ b := hB.prop_fld_910
  have h_le_hyp_364 : 400 ≤ J := by nlinarith [(h_step_hyp_4044 (by omega : 2 ≤ 10 * (b + 30))).trans h_ideal_le_hyp_14]
  have h_lt_hyp_1466 : 0 < J := by linarith
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hK : (Fintype.card (σ × Fin n) : ℝ) ≤ t ^ 7 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  set L : ℝ := (S.lam : ℝ) with h_log_abs_hyp_20
  have val_fld_5668 : t ^ b ≤ L := by rw [h_log_abs_hyp_20, hN.lam]; exact Nat.le_ceil _
  have hL2 : L ≤ t ^ b + 1 := by
    rw [h_log_abs_hyp_20, hN.lam]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hr (x) : ⌈(a x : ℝ) * S.zmodDef_356⌉₊ + 1 ≤ ⌈t ^ 3 * (S.zmodDef_356 : ℝ)⌉₊ + 1 := by
    have hax : (a x : ℝ) ≤ t ^ 3 :=
      (Finset.single_le_sum (fun y _ => (a y).2) (Finset.mem_univ x)).trans ha
    gcongr
  have hKr := core_arithmetic_le_lem_2662 h_le_hyp_9176 hK hN.zmodDef_356
  have h_le_hyp_14146 : Fintype.card (σ × Fin n) * (⌈t ^ 3 * (S.zmodDef_356 : ℝ)⌉₊ + 1) ≤ S.core_arithmetic_le_lem_1038 := by
    rw [hN.core_arithmetic_le_lem_1038]; exact Nat.le_floor (hKr.trans (core_arithmetic_le_lem_4638 core_arithmetic_eq_lem_1284 h_ideal_le_hyp_14))
  have h_le_hyp_582 : (S.core_arithmetic_le_lem_1038 : ℝ) ^ 2 ≤ J := core_arithmetic_le_lem_300 h_lt_hyp_1466.le S.prop_fld_876
    (by rw [hN.core_arithmetic_le_lem_1038]; exact Nat.floor_le (Real.rpow_nonneg h_lt_hyp_1466.le _))
  obtain ⟨h_step_hyp_58214, h_step_hyp_13698⟩ := core_arithmetic_le_lem_3884 (J := J) (by linarith)
  have hπ' : max π 0 ≤ J ^ (-1 / 2 : ℝ) := max_le hπ (Real.rpow_nonneg h_lt_hyp_1466.le _)
  have polynomial_rings_eq_lem_1442 : 0 ≤ S.val_fld_6478 + max π 0 + J ^ (-1 / 3 : ℝ) := by
    linarith [hN.val_fld_6478.1, le_max_right π 0, Real.rpow_nonneg h_lt_hyp_1466.le (-1 / 3 : ℝ)]
  have polynomial_rings_eq_lem_774 : S.val_fld_6478 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) :=
      by linarith [hN.val_fld_6478.2]
  obtain ⟨y, cardDef_78, h_step_hyp_22994, hD, h_step_hyp_11990⟩ := combinatorics_graph_eq_lem_2908 S Z z (max π 0)
    (J ^ (-1 / 3 : ℝ)) a _
    (fun α => ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩) hr h_le_hyp_14146 (by linarith)
  have hsq : 3 ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hbound : cardSumDef_8 S z a ≤
      (1 + 3 / √t) * ∑ α, mass_2 n S.κ (fun j => a (α, j)) * z α + L ^ 2 * J / t ^ 13 := by
    rw [card_sum_eq_lem_34, hN.coreArithmeticDef_1112, add_assoc]
    gcongr
    exact core_arithmetic_le_lem_3710 h_le_hyp_9176 ((h_step_hyp_4044 hb20).trans val_fld_5668) h_lt_hyp_1466.le hN.coreArithmeticDef_672.2 ha0 ha
      (Nat.cast_nonneg _) hK hN.schemesCurvesDef_788 h_le_hyp_582
  have hM : ∑ α, mass_2 n S.κ (fun j => a (α, j)) * z α ≤
      t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [core_arithmetic_prop_of_sum_lem_142]
    calc _ ≤ ∑ x : σ × Fin n, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (a x).2
          have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
            have : ((x.2 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast x.2.isLt
            linarith
          have hzx := hN.sizes _ (hz x.1).1
          exact mul_le_mul (mul_le_mul hj (hN.artinGaloisDef_72.2.1.trans hN.artinGaloisDef_72.2.2.2) S.prop_fld_2326
            (by linarith)) hzx.2 ((sq_nonneg t).trans hzx.1) (by positivity)
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hbound' : cardSumDef_8 S z a ≤ J ^ 3 / 2 := by
    have h_ne_zero_hyp_1758 : L ≤ 2 * t ^ b := by linarith [one_le_pow₀ (n := b) core_arithmetic_eq_lem_1284]
    have h_eq_hyp_5164 : (t ^ b) ^ 2 * t ^ 7 ≤ J := by
      rw [← pow_mul, ← pow_add]; exact (h_step_hyp_4044 (by omega)).trans h_ideal_le_hyp_14
    exact hbound.trans (padic_val_log_le_of_prime_lem h_le_hyp_9176 (by positivity) ((div_le_one (by linarith)).2 hsq) hM
      (by positivity) h_ne_zero_hyp_1758 h_eq_hyp_5164 h_le_hyp_364)
  refine ⟨y, cardDef_78, h_step_hyp_22994.mono (Nat.le_floor hKr), ⟨cardDef_78, h_step_hyp_22994.mono h_le_hyp_14146, ?_⟩,
    hD.trans hbound, core_arithmetic_eq_lem_7142 S Z _ y _ _ _ _ _ _ h_step_hyp_11990 ?_ le_rfl ?_⟩
  · rw [hN.abelianHeightsDef_622]; linarith [pow_pos h_lt_hyp_1466 3]
  · have h_step_hyp_61360 : J ^ (-7 / 8 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    rw [← Finset.sum_div]
    exact combinatorics_graph_le_lem_848 h_le_hyp_9176 ((h_step_hyp_4044 (by omega)).trans val_fld_5668) ha0 (Nat.cast_nonneg _) hK hN.coreArithmeticDef_864
      (h_step_hyp_30140 _ polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_774)
      (matrix_linear_mem_lem_1702.trans (by linarith [h_step_hyp_61360]))
  · rw [hN.η, div_eq_mul_inv, inv_pow, inv_inv]
    nlinarith [pow_pos h_lt_hyp_1466 2]

end ExplicitBounds.CoreArithmeticNs3958
