module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouville154
public import Proofs.TensorLiouville.PlaquetteModelsMatrixLinearNs1124
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSum48
public import Proofs.CoreArithmetic.ExpanderPlaquetteDualityCardEq258
import Proofs.TensorLiouville.TensorLiouvilleNsAbs100
import Proofs.TensorLiouville.TensorLiouvilleNsSumEq1956

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

open ExpanderPlaquetteDuality.TensorLiouvilleNs in
theorem exp_le_lem_274 {O : TensorLiouvilleNs156} (h : ¬ HasStrictFourCycleDiagonalCost O) {η : ℝ} (hη : 0 < η) : ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ,
    n₀ C ≤ n → ∀ θ : ℝ, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ TensorLiouvilleNs160 n J θ (Real.exp (-C * n)) := by
  have val_fld_128 : 0 < η / 3 := by positivity
  obtain ⟨L, val_fld_5668, hL⟩ : ∃ L : ℕ, 1 ≤ L ∧ Real.log 2 ≤ η / 3 * L :=
    ⟨⌈Real.log 2 / (η / 3)⌉₊ + 1, by omega, (div_le_iff₀' val_fld_128).1 ((Nat.le_ceil _).trans (by simp))⟩
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast val_fld_5668
  refine ((TensorLiouvilleNs156.CoreArithmeticNs3494.tensorLiouvilleDef_6 (tensor_liouville_prop_lem_92 (Q := Fin (2 ^ L)) h _ val_fld_128) (K := 2 * L) (by linarith)).core_arithmetic_eq_lem_264
    (O.core_arithmetic_le_lem_5686 (4 ^ L / (η / 3)))).mono ?_
  rintro C hC n ⟨⟨h_le_hyp_2696, H⟩, hn⟩ θ
  obtain ⟨l, r, hr, rfl⟩ : ∃ l r, r < L ∧ n = L * l + r := ⟨n / L, n % L, Nat.mod_lt _ val_fld_5668, (Nat.div_add_mod n L).symm⟩
  set n := L * l + r with hnl
  have hn' : (n : ℝ) = L * l + r := by simp [hnl]
  have hr' : (r : ℝ) ≤ L := by exact_mod_cast hr.le
  have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
  have h_ne_zero_hyp_538 : (L : ℝ) ≤ L * C := le_mul_of_one_le_right L.cast_nonneg hC
  have hl : (l : ℝ) ≤ L * l := le_mul_of_one_le_left l.cast_nonneg hL'
  have hn2 : (n : ℝ) ≤ 2 * L * l := by linarith
  obtain ⟨J, matrix_eq_zero_lem_168, hA⟩ := H l hn2 θ
  have e : Fin (2 ^ n) ≃ (Fin l → Fin (2 ^ L)) × Fin (2 ^ r) :=
    Fintype.equivOfCardEq (by simp [hnl, pow_add, pow_mul])
  obtain ⟨J', hJ', hI⟩ := ((tensor_liouville_prop_of_card_lem_6 (Fintype.card_fin _) hA).IsWittSubspaceLtPred2 e).tensor_liouville_le_lem_252 (Nat.le_add_right _ r)
  refine ⟨J', hJ'.trans ?_, hI.mono (Real.exp_le_exp.2 (by nlinarith))⟩
  have h1 : (J : ℝ) ≤ Real.exp (η / 3 * n) := matrix_eq_zero_lem_168.trans (by gcongr Real.exp (_ * ?_); linarith)
  have h2 : (2 : ℝ) ^ l ≤ Real.exp (η / 3 * n) := by
    rw [← Real.exp_log two_pos, ← Real.exp_nat_mul, Real.exp_le_exp]
    calc l * Real.log 2 ≤ l * (η / 3 * L) := by gcongr
      _ = η / 3 * (L * l) := by ring
      _ ≤ η / 3 * n := by gcongr; linarith
  have h3 : (Fintype.card (Fin (2 ^ r)) : ℝ) ^ 2 ≤ Real.exp (η / 3 * n) := by
    rw [div_le_iff₀' val_fld_128] at hn
    refine le_trans ?_ (hn.trans (CoreArithmeticNs414.exp_le_lem_420 _))
    calc _ = (4 : ℝ) ^ r := by rw [Fintype.card_fin, Nat.cast_pow, ← pow_mul, pow_mul']; norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hr.le
  calc _ ≤ Real.exp (η / 3 * n) * Real.exp (η / 3 * n) * Real.exp (η / 3 * n) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem FourPlaquetteInapproximable.core_arithmetic_eq_lem_12732 (h : FourPlaquetteInapproximable) : HasStrictFourCycleDiagonalCost TensorLiouvilleNs156.tensorLiouvilleDef_2 := by
  obtain ⟨δ, C, hδ, H⟩ := h
  by_contra hc
  have sqrtNormIntegralDef : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨n₀, -, h1⟩ := exp_le_lem_274 hc (mul_pos hδ sqrtNormIntegralDef)
  obtain ⟨N, hN, hN'⟩ := (H.and_eventually (eventually_ge_atTop ⌈n₀ (2 * C + 1)⌉₊)).exists
  obtain ⟨J, matrix_eq_zero_lem_168, hI⟩ := h1 (2 * C + 1) (by linarith [Nat.cast_nonneg (α := ℝ) C]) N (Nat.ceil_le.1 hN')
    (1 / 2 ^ (C * N))
  refine hN J (matrix_eq_zero_lem_168.trans_eq ?_) (hI.mono ?_)
  · rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
  · rw [one_div, ← Real.exp_log (x := 2 ^ (2 * C * N)) (by positivity), ← Real.exp_neg, Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) C) (Nat.cast_nonneg (α := ℝ) N), Nat.cast_nonneg (α := ℝ) N]

namespace ExpanderPlaquetteDuality
open PlaquetteModels

abbrev IsCoreArithmeticExistsPred340 : TensorLiouvilleNs156 := TensorLiouvilleNs156.tensorLiouvilleDef_146 3 (by norm_num)

open TensorLiouvilleNs in
private theorem core_arithmetic_exists_lem_1196 {n J J' lo hi acc z : ℕ} (hhi : 0 < hi) (matrix_eq_zero_lem_168 : J ≤ J') (hJ' : J' ≤ 2 ^ n)
    (hlo : acc + 3 * n + 1 ≤ lo) (hz : 3 * n + 2 ≤ z) (h : TensorLiouvilleNs160 n J (1 / 2 ^ hi) (1 / 2 ^ (hi + acc + 1))) :
    DyadicSignedPlaquetteExpansion (tensorLiouvilleDef_154 n) (fun t => ∃ p ≤ n, HasBoundedEdgeChannelSignFactorization (CoreArithmeticNs2748 := fun _ => Fin (2 ^ n)) fourCycleEndpoints ![p, p, n - p, n - p] t)
      J' lo hi acc z := by
  obtain ⟨t, Z, h⟩ := h
  refine core_arithmetic_prop_of_abs_sum_lem_4 ⟨0, n.zero_le, fun _ _ _ => 0, fun _ _ _ _ _ => rfl, fun x => by simp⟩ hhi
    (fun j => sumDef_16 (t j).table) (fun j => ⟨_, (t j).hp, tensor_liouville_prop_lem_140 _⟩) (fun j => (t j).h) Z
    (fun x => ⟨?_, ?_⟩) hlo hz matrix_eq_zero_lem_168 fun x => by simpa only [tensor_liouville_eq_lem_180] using h x
  · refine le_trans ?_ (one_le_pow₀ one_le_two)
    unfold tensorLiouvilleDef_154
    split_ifs <;> simp
  · have hj : ∀ j, |sumDef_16 (t j).table x| ≤ (2 ^ n) ^ 2 := fun j => by
      simpa only [Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' (t j).hp, Nat.cast_pow, Nat.cast_ofNat]
        using card_abs_le_lem_112 (t j).table x
    have h_exists_hyp_54 : (J : ℤ) ≤ 2 ^ n := by exact_mod_cast matrix_eq_zero_lem_168.trans hJ'
    calc _ ≤ (J : ℤ) * (2 ^ n) ^ 2 := by simpa using sum_le_card_nsmul univ _ _ fun j _ => hj j
      _ ≤ 2 ^ n * (2 ^ n) ^ 2 := by gcongr
      _ = _ := by ring

theorem log_lt_lem_54 (h : ¬ HasStrictFourCycleDiagonalCost IsCoreArithmeticExistsPred340) : SubexponentialPlaquetteApprox := by
  intro ρ hρ
  have sqrtNormIntegralDef : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_le_hyp_10960 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  obtain ⟨f, ⟨a, ha⟩, H⟩ := exp_le_lem_274 h (η := Real.log 2 / (2 * ρ)) (by positivity)
  refine ⟨8 * ⌈a⌉₊ + ρ, 5, fun C C' n hC hC' hn => ?_⟩
  have h_norm_hyp_176 : ρ ≤ n := le_trans (Nat.le_add_left _ _) ((Nat.le_mul_of_pos_right _ (by positivity)).trans hn)
  have val_fld_5610 : (1 : ℝ) ≤ (C + C' + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 _
  have h_step_hyp_44540 : f (C + C' + 1 : ℕ) ≤ n := by
    have h1 : ⌈a⌉₊ * (C + C' + 1) ^ 3 ≤ n :=
      calc _ ≤ ⌈a⌉₊ * (2 * (C + C')) ^ 3 := by gcongr; omega
        _ = 8 * ⌈a⌉₊ * (C + C') ^ 3 := by ring
        _ ≤ (8 * ⌈a⌉₊ + ρ) * (C + C') ^ 3 := by gcongr; omega
        _ ≤ n := hn
    calc _ ≤ a * ((C + C' + 1 : ℕ) : ℝ) ^ 3 := ha _ val_fld_5610
      _ ≤ ⌈a⌉₊ * ((C + C' + 1 : ℕ) : ℝ) ^ 3 := by gcongr; exact Nat.le_ceil a
      _ ≤ n := by exact_mod_cast h1
  obtain ⟨J, matrix_eq_zero_lem_168, hI⟩ := H _ val_fld_5610 n h_step_hyp_44540 (1 / 2 ^ (C' * n))
  have hJ' : J ≤ 2 ^ (n / ρ) := by
    have h1 : n ≤ 2 * ρ * (n / ρ) := by
      have := Nat.lt_mul_div_succ n hρ
      have := Nat.mul_le_mul_left ρ (Nat.div_pos h_norm_hyp_176 hρ)
      nlinarith
    have h2 : (n : ℝ) ≤ 2 * ρ * (n / ρ : ℕ) := by exact_mod_cast h1
    have h3 : Real.exp (Real.log 2 / (2 * ρ) * n) ≤ 2 ^ (n / ρ) := by
      rw [← Real.exp_log (x := 2 ^ (n / ρ)) (by positivity), Real.log_pow, Real.exp_le_exp, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      nlinarith
    exact_mod_cast matrix_eq_zero_lem_168.trans h3
  refine core_arithmetic_exists_lem_1196 (Nat.mul_pos hC' (by omega)) hJ' (Nat.pow_le_pow_right two_pos (n.div_le_self ρ))
    (by rw [add_mul]; omega) (by omega) (hI.mono ?_)
  have h1 : ((C' * n + C * n + 1 : ℕ) : ℝ) ≤ (C + C' + 1 : ℕ) * n := by
    exact_mod_cast (show C' * n + C * n + 1 ≤ (C + C' + 1) * n by rw [add_mul, add_mul]; omega)
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  rw [one_div, ← Real.exp_log (x := 2 ^ (C' * n + C * n + 1)) (by positivity), ← Real.exp_neg, Real.log_pow,
    Real.exp_le_exp, neg_mul, neg_le_neg_iff]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h2).trans h1

end ExpanderPlaquetteDuality

end PlacedTensorLiouville
