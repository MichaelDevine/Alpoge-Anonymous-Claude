module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouville154Part2
public import Proofs.TensorLiouville.PlaquetteModelsMatrixLinearNs1124
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleSum48Part2
public import Proofs.CoreArithmetic.ExpanderPlaquetteDualityCardEq258Part2
import Proofs.TensorLiouville.TensorLiouvilleNsAbs100Part2
import Proofs.TensorLiouville.TensorLiouvilleNsSumEq1956Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

private theorem exp_le_lem_598 {k : ℕ} {x : ℝ} (h : (k : ℝ) ≤ x) :
    Real.exp (-x) ≤ 1 / 2 ^ k := by
  have h2 := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
  rw [one_div, ← Real.exp_log (two_pos : (0 : ℝ) < 2), ← Real.exp_nat_mul, ← Real.exp_neg,
    Real.exp_le_exp]
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

open ExpanderPlaquetteDuality.TensorLiouvilleNs in
theorem exp_le_lem_274 {O : TensorLiouvilleNs156} (h : ¬ HasStrictFourCycleDiagonalCost O) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ ∈ O.mem, ∀ C : ℝ, 1 ≤ C → ∀ n : ℕ, n₀ C ≤ n → ∀ θ : ℝ, ∃ J : ℕ,
      (J : ℝ) ≤ Real.exp (η * n) ∧ TensorLiouvilleNs160 n J θ (Real.exp (-C * n)) := by
  obtain ⟨L, val_fld_5668, hL⟩ : ∃ L : ℕ, 1 ≤ L ∧ Real.log 2 ≤ η / 3 * L := by
    obtain ⟨L, hL⟩ := exists_nat_ge (3 * Real.log 2 / η)
    rw [div_le_iff₀ hη] at hL
    exact ⟨L + 1, by omega, by push_cast; linarith⟩
  haveI : Nonempty (Fin (2 ^ L)) := ⟨⟨0, by positivity⟩⟩
  have h_lt_hyp_828 : 0 < η / 3 := by positivity
  have H := (TensorLiouvilleNs156.CoreArithmeticNs3494.tensorLiouvilleDef_6 (tensor_liouville_prop_lem_92 (Q := Fin (2 ^ L)) h (η / 3) h_lt_hyp_828) (K := 2 * L)
    (by norm_cast; omega)).core_arithmetic_eq_lem_264 (TensorLiouvilleNs156.core_arithmetic_le_lem_5686 O (4 ^ L / (η / 3)))
  show O.CoreArithmeticNs3494 fun C n => ∀ θ : ℝ, ∃ J : ℕ,
    (J : ℝ) ≤ Real.exp (η * n) ∧ TensorLiouvilleNs160 n J θ (Real.exp (-C * n))
  refine H.mono fun C hC n hp θ => ?_
  obtain ⟨⟨h_le_hyp_2696, hl⟩, hn⟩ := hp
  have prop_fld_1452 : L ≤ n := by
    have : (L : ℝ) ≤ n := by nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    exact_mod_cast this
  have hr := Nat.mod_lt n (by omega : 0 < L)
  have hdm := Nat.div_add_mod n L
  have val_fld_1682 : 1 ≤ n / L := (Nat.one_le_div_iff (by omega)).2 prop_fld_1452
  generalize n / L = l at hdm val_fld_1682
  generalize n % L = r at hdm hr
  have h_le_hyp_606 : L * l ≤ n := by rw [← hdm]; exact Nat.le_add_right _ _
  have hnl : n ≤ 2 * L * l := by nlinarith
  obtain ⟨J, matrix_eq_zero_lem_168, hA⟩ := hl l (by exact_mod_cast hnl) θ
  have e : Fin (2 ^ n) ≃ (Fin l → Fin (2 ^ L)) × Fin (2 ^ r) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [← pow_mul, ← pow_add, hdm])
  obtain ⟨J', hJ', hI⟩ := ((tensor_liouville_prop_of_card_lem_6 (Fintype.card_fin _) hA).IsWittSubspaceLtPred2 e).tensor_liouville_le_lem_252 h_le_hyp_606
  have h_le_hyp_13292 : (L : ℝ) * l ≤ n := by exact_mod_cast h_le_hyp_606
  have hln : (l : ℝ) ≤ n := by nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l),
    (by exact_mod_cast val_fld_5668 : (1 : ℝ) ≤ L)]
  rw [div_le_iff₀ h_lt_hyp_828, mul_comm] at hn
  refine ⟨J', hJ'.trans ?_, hI.mono (Real.exp_le_exp.2 ?_)⟩
  · have hE : Real.exp (η * n) =
        Real.exp (η / 3 * n) * Real.exp (η / 3 * n) * Real.exp (η / 3 * n) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [hE, Fintype.card_fin]
    push_cast
    gcongr
    · exact matrix_eq_zero_lem_168.trans (Real.exp_le_exp.2 (by gcongr))
    · rw [← Real.exp_log (two_pos : (0 : ℝ) < 2), ← Real.exp_nat_mul, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    · calc ((2 : ℝ) ^ r) ^ 2 = 4 ^ r := by rw [← pow_mul, pow_mul']; norm_num
        _ ≤ 4 ^ L := pow_le_pow_right₀ (by norm_num) hr.le
        _ ≤ _ := by linarith [Real.add_one_le_exp (η / 3 * n)]
  · have := mul_le_mul_of_nonneg_left (by exact_mod_cast hnl : (n : ℝ) ≤ 2 * L * l)
      (by linarith : (0 : ℝ) ≤ C)
    linarith

theorem FourPlaquetteInapproximable.core_arithmetic_eq_lem_12732 (h : FourPlaquetteInapproximable) : HasStrictFourCycleDiagonalCost TensorLiouvilleNs156.tensorLiouvilleDef_2 := by
  by_contra hT
  obtain ⟨δ, C, hδ, hf⟩ := h
  obtain ⟨n₀, -, H⟩ := exp_le_lem_274 hT (η := δ * Real.log 2) (mul_pos hδ (Real.log_pos one_lt_two))
  obtain ⟨N, hN, hN'⟩ :=
    (hf.and_eventually (eventually_ge_atTop ⌈n₀ (2 * C + 1)⌉₊)).exists
  obtain ⟨J, matrix_eq_zero_lem_168, hI⟩ := H (2 * C + 1) (by linarith [(Nat.cast_nonneg C : (0 : ℝ) ≤ C)]) N
    ((Nat.le_ceil _).trans (by exact_mod_cast hN')) (1 / 2 ^ (C * N))
  refine hN J (matrix_eq_zero_lem_168.trans_eq ?_) (hI.mono ?_)
  · rw [Real.rpow_def_of_pos two_pos]; ring_nf
  · rw [neg_mul]
    exact exp_le_lem_598 (by push_cast; nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])

namespace ExpanderPlaquetteDuality
open PlaquetteModels

abbrev IsCoreArithmeticExistsPred340 : TensorLiouvilleNs156 := TensorLiouvilleNs156.tensorLiouvilleDef_146 3 (by norm_num)

open TensorLiouvilleNs in
private theorem core_arithmetic_exists_lem_1196 {n J J' lo hi acc z : ℕ} (hhi : 0 < hi) (matrix_eq_zero_lem_168 : J ≤ J')
    (hJ' : J' ≤ 2 ^ n) (hlo : acc + 3 * n + 1 ≤ lo) (hz : 3 * n + 2 ≤ z)
    (h : TensorLiouvilleNs160 n J (1 / 2 ^ hi) (1 / 2 ^ (hi + acc + 1))) :
    DyadicSignedPlaquetteExpansion (tensorLiouvilleDef_154 n)
      (fun t => ∃ p ≤ n, HasBoundedEdgeChannelSignFactorization (CoreArithmeticNs2748 := fun _ => Fin (2 ^ n)) fourCycleEndpoints ![p, p, n - p, n - p] t)
      J' lo hi acc z := by
  obtain ⟨t, Z, IsConvexMeasureExistsPred82⟩ := h
  refine core_arithmetic_prop_of_abs_sum_lem_4 (b := 3 * n)
    ⟨0, n.zero_le, by
      convert tensor_liouville_prop_lem_140 (X := Fin (2 ^ n)) (p := 0) (q := n - 0) fun _ _ _ _ => 0
      funext x; simp [sumDef_16]⟩
    hhi (fun j => sumDef_16 (t j).table) (fun j => ⟨_, (t j).hp, tensor_liouville_prop_lem_140 _⟩)
    (fun j => (t j).h) Z (fun x => ⟨?_, ?_⟩) hlo hz matrix_eq_zero_lem_168
    (fun x => by simpa only [tensor_liouville_eq_lem_180] using IsConvexMeasureExistsPred82 x)
  · unfold tensorLiouvilleDef_154; split_ifs <;> simp [one_le_pow₀]
  · calc ∑ j, |sumDef_16 (t j).table x| ≤ ∑ _j : Fin J, (2 : ℤ) ^ (2 * n) := by
          refine sum_le_sum fun j _ => (card_abs_le_lem_112 _ _).trans_eq ?_
          simp only [Fintype.card_fin, ← pow_add, Nat.add_sub_cancel' (t j).hp]
          push_cast; rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ n * 2 ^ (2 * n) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          gcongr; exact_mod_cast matrix_eq_zero_lem_168.trans hJ'
      _ = 2 ^ (3 * n) := by rw [← pow_add]; ring_nf

theorem log_lt_lem_54 (h : ¬ HasStrictFourCycleDiagonalCost IsCoreArithmeticExistsPred340) : SubexponentialPlaquetteApprox := by
  intro ρ hρ
  obtain ⟨f, ⟨a, ha⟩, H⟩ := exp_le_lem_274 h (η := Real.log 2 / (2 * ρ))
    (div_pos (Real.log_pos one_lt_two) (by positivity))
  refine ⟨8 * ⌈a⌉₊ + ρ, 5, fun C C' n hC hC' hn => ?_⟩
  have h_norm_hyp_176 : ρ ≤ n := le_trans (by nlinarith [Nat.one_le_pow 3 (C + C') (by omega)]) hn
  have hq := Nat.div_pos h_norm_hyp_176 hρ
  have hnq : n ≤ 2 * ρ * (n / ρ) := by nlinarith [Nat.lt_mul_div_succ n hρ]
  have val_fld_5610 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have h_le_hyp_14062 : (1 : ℝ) ≤ C' := by exact_mod_cast hC'
  have hn' : ((8 * ⌈a⌉₊ + ρ) * (C + C') ^ 3 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast at hn'
  have hf : f (C + C' + 1) ≤ n := by
    calc f _ ≤ a * (C + C' + 1) ^ 3 := ha _ (by linarith)
      _ ≤ ⌈a⌉₊ * (2 * (C + C')) ^ 3 := by gcongr; exacts [Nat.le_ceil a, by linarith]
      _ ≤ (8 * ⌈a⌉₊ + ρ) * (C + C') ^ 3 := by
          nlinarith [(Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ), pow_pos (by linarith : (0 : ℝ) < C + C') 3]
      _ ≤ n := hn'
  obtain ⟨J, matrix_eq_zero_lem_168, hI⟩ := H _ (by linarith) n hf (1 / 2 ^ (C' * n))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine core_arithmetic_exists_lem_1196 (Nat.mul_pos (by omega) (by omega)) ?_
    (Nat.pow_le_pow_right two_pos (Nat.div_le_self n ρ)) (by nlinarith) (by omega) (hI.mono ?_)
  · have : Real.exp (Real.log 2 / (2 * ρ) * n) ≤ (2 : ℝ) ^ (n / ρ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, Real.exp_le_exp,
        div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (by exact_mod_cast hnq : (n : ℝ) ≤ 2 * ρ * ↑(n / ρ))
        (Real.log_pos one_lt_two).le
      nlinarith
    exact_mod_cast matrix_eq_zero_lem_168.trans this
  · rw [neg_mul]; exact exp_le_lem_598 (by push_cast; nlinarith)

end ExpanderPlaquetteDuality

end PlacedTensorLiouville
