module
public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureLogNnreal11
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnreal6
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodDistLe61

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Pair

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem aux_le_lem_6357 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {c τ S : ℝ}
    (hc : c ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_31128 : 0 ≤ τ) (hτ : τ ≤ sc.T ^ (-9 : ℝ)) (hS : S ≤ sc.T) :
    2 * (aux_sym_7357.aux_decl_302 sc 1 * √c) + 8 * aux_sym_406 τ S ≤ aux_sym_7357.aux_decl_302 sc 5 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have e1 : aux_sym_7357.aux_decl_302 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by simp [aux_sym_7357.aux_decl_302]
  have aux_sym_6595 : aux_sym_7357.aux_decl_302 sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by simp [aux_sym_7357.aux_decl_302]; norm_num
  have hsq : √c ≤ sc.T ^ (1 / 2000 : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]; norm_num; exact hc
  have hA : aux_sym_7357.aux_decl_302 sc 1 * √c ≤ sc.T ^ (-(1 / 4 : ℝ)) := by
    rw [e1]
    calc sc.T ^ (-(1 / 3 : ℝ)) * √c ≤ sc.T ^ (-(1 / 3 : ℝ)) * sc.T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = sc.T ^ (-(1 / 3 : ℝ) + 1 / 2000) := (Real.rpow_add aux_sym_4786 _ _).symm
      _ ≤ sc.T ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_46343 : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-6 : ℝ) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (sc.T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h_step_31128 hτ (by norm_num)
      _ = sc.T ^ ((-9 : ℝ) * (3 / 4)) := (Real.rpow_mul aux_sym_4786.le _ _).symm
      _ ≤ sc.T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_24743 : τ * S ≤ sc.T ^ (-6 : ℝ) := by
    calc τ * S ≤ sc.T ^ (-9 : ℝ) * sc.T := by
          rcases le_total 0 S with h | h
          · exact mul_le_mul hτ hS h (by positivity)
          · nlinarith [Real.rpow_nonneg aux_sym_4786.le (-9 : ℝ)]
      _ = sc.T ^ ((-9 : ℝ) + 1) := by rw [Real.rpow_add aux_sym_4786, Real.rpow_one]
      _ ≤ sc.T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have aux_sym_10106 : sc.T ^ (-6 : ℝ) ≤ (sc.T ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hk : aux_sym_406 τ S ≤ 2 * sc.T ^ (-(1 / 4 : ℝ)) := by
    unfold aux_sym_406
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.rpow_nonneg aux_sym_4786.le (-(1 / 4 : ℝ))]
  have h_step_34892 : (18 : ℝ) * sc.T ^ (-(1 / 4 : ℝ)) ≤ sc.T ^ (-(1 / 243 : ℝ)) := by
    have h_step_36220 : (18 : ℝ) ≤ sc.T ^ ((1 / 4 : ℝ) - 1 / 243) := by
      have hT' : (10 : ℝ) ^ (5000 : ℝ) ≤ sc.T := by
        rw [show (5000 : ℝ) = ((5000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hT.1
      have : (100 : ℝ) ≤ sc.T ^ ((1 / 4 : ℝ) - 1 / 243) := by
        calc (100 : ℝ) ≤ (10 : ℝ) ^ ((1000 : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
              exact le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
          _ = ((10 : ℝ) ^ (5000 : ℝ)) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ sc.T ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hT' (by norm_num)
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      linarith
    calc (18 : ℝ) * sc.T ^ (-(1 / 4 : ℝ)) ≤ sc.T ^ ((1 / 4 : ℝ) - 1 / 243) * sc.T ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right h_step_36220 (by positivity)
      _ = sc.T ^ (-(1 / 243 : ℝ)) := by rw [← Real.rpow_add aux_sym_4786]; norm_num
  rw [aux_sym_6595]
  linarith [h_step_34892, hA, hk]
theorem finset_card_le_of_zmod_lem_11 {U : Type*} [Fintype U] (N N₁ : ℕ) [NeZero N] (ξ : U → ZMod N) (d : U → ℕ)
    (hd : ∀ q, d q ≤ N₁) (u : ZMod N → U → U) (hu : ∀ t, Function.Bijective (u t))
    (hξ : ∀ t q, ξ (u t q) = ξ q + t) (hdu : ∀ t q, d (u t q) = d q) :
    N * (Finset.univ.filter fun q => N ≤ (ξ q).val + d q).card ≤ N₁ * Fintype.card U := by
  classical
  have key : ∀ t, (Finset.univ.filter fun q => N ≤ (ξ (u t q)).val + d (u t q)).card =
      (Finset.univ.filter fun q => N ≤ (ξ q).val + d q).card := by
    intro t
    refine Finset.card_nbij (u t) ?_ ?_ ?_
    · intro a ha; simpa using ha
    · intro a _ b _ h; exact (hu t).1 h
    · intro b hb
      obtain ⟨a, ha⟩ := (hu t).2 b
      exact ⟨a, by simpa [ha] using hb, ha⟩
  have fib : ∀ q, (Finset.univ.filter fun t : ZMod N => N ≤ (ξ (u t q)).val + d (u t q)).card ≤ N₁ := by
    intro q
    have hle : (Finset.univ.filter fun t : ZMod N => N ≤ (ξ (u t q)).val + d (u t q)).card ≤
        (Finset.Ico (N - d q) N).card := by
      apply Finset.card_le_card_of_injOn (fun t => (ξ q + t).val)
      · intro t ht
        have ht' : N ≤ (ξ (u t q)).val + d (u t q) := by simpa using ht
        rw [hξ, hdu] at ht'
        have hlt := ZMod.val_lt (ξ q + t)
        simp only [Finset.coe_Ico, Set.mem_Ico]
        omega
      · intro a _ b _ h; exact add_left_cancel (ZMod.val_injective N h)
    rw [Nat.card_Ico] at hle; have := hd q; omega
  calc N * (Finset.univ.filter fun q => N ≤ (ξ q).val + d q).card
      = ∑ _t : ZMod N, (Finset.univ.filter fun q => N ≤ (ξ q).val + d q).card := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    _ = ∑ t : ZMod N, (Finset.univ.filter fun q => N ≤ (ξ (u t q)).val + d (u t q)).card :=
        Finset.sum_congr rfl fun t _ => (key t).symm
    _ = ∑ t : ZMod N, ∑ q : U, if N ≤ (ξ (u t q)).val + d (u t q) then 1 else 0 := by
        simp only [Finset.card_filter]
    _ = ∑ q : U, ∑ t : ZMod N, if N ≤ (ξ (u t q)).val + d (u t q) then 1 else 0 := Finset.sum_comm
    _ = ∑ q : U, (Finset.univ.filter fun t : ZMod N => N ≤ (ξ (u t q)).val + d (u t q)).card := by
        simp only [Finset.card_filter]
    _ ≤ ∑ _q : U, N₁ := Finset.sum_le_sum fun q _ => fib q
    _ = N₁ * Fintype.card U := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
theorem exp_log_le_lem_51 {u q : ℝ} (hu : (10 : ℝ) ^ 8 ≤ u) (hq : 0 < q) (h_step_22354 : Real.log q ≤ u / 2) :
    q * u ^ 10000 ≤ (⌊Real.exp u⌋₊ : ℝ) ∧ Real.log ⌊Real.exp u⌋₊ ≤ u ∧
      √u ≤ Real.log ⌊Real.exp u⌋₊ ∧ 1 ≤ ⌊Real.exp u⌋₊ := by
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hfl : Real.exp u - 1 < ⌊Real.exp u⌋₊ := Nat.sub_one_lt_floor _
  have h_step_10845 : (⌊Real.exp u⌋₊ : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have aux_sym_5010 : q ≤ Real.exp (u / 2) := by
    rw [← Real.exp_log hq]; exact Real.exp_le_exp.mpr h_step_22354
  have hlu : Real.log u ≤ u ^ (1 / 4 : ℝ) / (1 / 4) := Real.log_le_rpow_div hu0.le (by norm_num)
  set v := u ^ (1 / 4 : ℝ) with h_step_46596
  have aux_sym_10642 : 0 ≤ v := Real.rpow_nonneg hu0.le _
  have h_step_4784 : v ^ 4 = u := by
    rw [h_step_46596, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have aux_sym_6589 : 100 ≤ v := by
    by_contra h
    have := pow_lt_pow_left₀ (lt_of_not_ge h) aux_sym_10642 (by norm_num : (4 : ℕ) ≠ 0)
    rw [h_step_4784] at this
    linarith
  have h_step_38136 : (10 : ℝ) ^ 6 ≤ v ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) aux_sym_6589 3
    norm_num at this ⊢; linarith
  have aux_sym_7560 := Real.log_two_lt_d9
  have h_step_2030 : Real.log 2 + 10000 * Real.log u ≤ u / 2 := by
    have h_step_55305 : Real.log u ≤ 4 * v := by
      have e : v / (1 / 4) = 4 * v := by ring
      linarith
    have hu' : u = v * v ^ 3 := by rw [← h_step_4784]; ring
    have hm := mul_le_mul_of_nonneg_left h_step_38136 aux_sym_10642
    linarith
  have aux_sym_4200 : 2 * u ^ 10000 ≤ Real.exp (u / 2) := by
    have h2u : 2 * u ^ 10000 = Real.exp (Real.log 2 + 10000 * Real.log u) := by
      have e : (10000 : ℝ) * Real.log u = Real.log (u ^ 10000) := by rw [Real.log_pow]; norm_num
      rw [Real.exp_add, Real.exp_log (by norm_num), e, Real.exp_log (by positivity)]
    rw [h2u]; exact Real.exp_le_exp.mpr h_step_2030
  have h_step_8547 : 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hsq : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by rw [← Real.exp_add]; ring_nf
  have hM1 : (1 : ℝ) < ⌊Real.exp u⌋₊ := by linarith
  refine ⟨?_, ?_, ?_, by exact_mod_cast hM1.le⟩
  · have hp : 0 ≤ u ^ 10000 := by positivity
    have h1 : q * u ^ 10000 ≤ Real.exp (u / 2) * u ^ 10000 := mul_le_mul_of_nonneg_right aux_sym_5010 hp
    have h2 : Real.exp (u / 2) * (2 * u ^ 10000) ≤ Real.exp (u / 2) * Real.exp (u / 2) :=
      mul_le_mul_of_nonneg_left aux_sym_4200 (Real.exp_pos _).le
    linarith
  · calc Real.log ⌊Real.exp u⌋₊ ≤ Real.log (Real.exp u) := Real.log_le_log (by linarith) h_step_10845
      _ = u := Real.log_exp u
  · have he : Real.exp (u - 1) ≤ Real.exp u - 1 := by
      have h1 : Real.exp u = Real.exp (u - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
      have h2 : 1 ≤ Real.exp (u - 1) := Real.one_le_exp (by linarith)
      have h3 := Real.exp_one_gt_d9
      rw [h1]; nlinarith
    have aux_sym_5417 : u - 1 ≤ Real.log ⌊Real.exp u⌋₊ := by
      rw [← Real.log_exp (u - 1)]
      exact Real.log_le_log (Real.exp_pos _) (by linarith)
    have hs := Real.sq_sqrt hu0.le
    have hs0 := Real.sqrt_nonneg u
    nlinarith

end aux_sym_10207.Pair
