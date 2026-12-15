import Proofs.WittSubspace.WittSubspaceLawsNs2ArtinGaloisNs1088

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceLawsNs2

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting WittSubspaceNs2 Polynomial
open SmoothCurve (IsNormSumIntegralEqPred IsSchemesCurvesEqPred MatrixLinearNs1476 logHeightSuppCoeffDef)
open scoped Classical

theorem coeff_prod_le_lem_2 (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (T : Finset ℕ) :
    ∀ j, v ((∏ m ∈ T, (X - C (m : ArtinGaloisStruct462))).coeff j) ≤ 1 := by
  have hA : ∀ a : ℕ, v (a : ArtinGaloisStruct462) ≤ 1 := fun a =>
    IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) core_arithmetic_eq_lem_15176
  induction T using Finset.induction_on with
  | empty =>
    intro j
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a T ha ih =>
    intro j
    rw [Finset.prod_insert ha, mul_comm]
    cases j with
    | zero =>
      rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, map_mul, AbsoluteValue.map_neg]
      exact (mul_le_mul (ih 0) (hA a) (v.nonneg _) zero_le_one).trans (by norm_num)
    | succ j =>
      rw [coeff_mul_X_sub_C, sub_eq_add_neg]
      refine (core_arithmetic_eq_lem_15176 _ _).trans (max_le (ih j) ?_)
      rw [AbsoluteValue.map_neg, map_mul]
      exact (mul_le_mul (ih (j + 1)) (hA a) (v.nonneg _) zero_le_one).trans (by norm_num)

theorem card_coeff_prod_le_lem (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (core_arithmetic_eq_lem_15176 : ∀ j : ℕ, v j = j) (N : ℕ)
    (T : Finset ℕ) (hT : ∀ m ∈ T, m ≤ N) :
    ∀ j, v ((∏ m ∈ T, (X - C (m : ArtinGaloisStruct462))).coeff j) ≤ ((N : ℝ) + 1) ^ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    intro j
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a T ha ih =>
    intro j
    have ih' := ih (fun m hm => hT m (Finset.mem_insert_of_mem hm))
    have haN : (a : ℝ) ≤ N := by exact_mod_cast hT a (Finset.mem_insert_self a T)
    have h0 : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ T.card := by positivity
    rw [Finset.prod_insert ha, mul_comm, Finset.card_insert_of_notMem ha, pow_succ]
    cases j with
    | zero =>
      rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, map_mul, AbsoluteValue.map_neg,
        core_arithmetic_eq_lem_15176]
      exact mul_le_mul (ih' 0) (by linarith) (by positivity) h0
    | succ j =>
      rw [coeff_mul_X_sub_C, sub_eq_add_neg]
      refine (v.add_le _ _).trans ?_
      rw [AbsoluteValue.map_neg, map_mul, core_arithmetic_eq_lem_15176]
      have h1 := ih' j
      have h2 := mul_le_mul (ih' (j + 1)) haN (by positivity) h0
      nlinarith

theorem artin_galois_le_lem_2192 (v : AbsoluteValue ArtinGaloisStruct462 ℝ) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {N k : ℕ}
    (hk : 0 < k) (h_le_hyp_13218 : k ≤ N) : v (N.factorial : ArtinGaloisStruct462) ≤ v (k : ArtinGaloisStruct462) := by
  obtain ⟨r, hr⟩ := Nat.dvd_factorial hk h_le_hyp_13218
  rw [hr, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (v.nonneg _)
    (IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) core_arithmetic_eq_lem_15176)

theorem artin_galois_le_lem_3148 (v : AbsoluteValue ArtinGaloisStruct462 ℝ) {N l m : ℕ} (hl : l ≤ N) (hm : m ≤ N)
    (hlm : l ≠ m) : ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ v ((l : ArtinGaloisStruct462) - m) = v (k : ArtinGaloisStruct462) := by
  rcases le_total m l with h | h
  · refine ⟨l - m, by omega, by omega, ?_⟩
    rw [Nat.cast_sub h]
  · refine ⟨m - l, by omega, by omega, ?_⟩
    rw [Nat.cast_sub h, ← AbsoluteValue.map_neg, neg_sub]

theorem artin_galois_eq_lem_1092 : IsWittSubspaceEqPred788 := by
  intro v p c e N Λ t he hΛ IsPolyCoeffNatDegLePred6
  set q : ArtinGaloisStruct462[X] := (taylor c p).comp (C e * X) with h_step_hyp_4582
  have hqc : ∀ j, q.coeff j = (taylor c p).coeff j * e ^ j := fun j => comp_C_mul_X_coeff
  have h_step_hyp_14030 : ∀ l : ℕ, q.eval (l : ArtinGaloisStruct462) = p.eval (c + l * e) := by
    intro l
    rw [h_step_hyp_4582, eval_comp, eval_mul, eval_C, eval_X, taylor_eval]
    ring_nf
  have h_step_hyp_9328 : q.degree < Λ.card := by
    have h1 : q.natDegree ≤ p.natDegree := by
      refine natDegree_comp_le.trans ?_
      rw [natDegree_taylor, natDegree_C_mul_X e he, mul_one]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast h1.trans_lt IsPolyCoeffNatDegLePred6)
  have hinj : Set.InjOn (fun l : ℕ => (l : ArtinGaloisStruct462)) (Λ : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective h
  have hq := Lagrange.eq_interpolate (v := fun l : ℕ => (l : ArtinGaloisStruct462)) hinj h_step_hyp_9328
  rw [Lagrange.interpolate_apply] at hq
  have hcoeff : ∀ j, q.coeff j = ∑ l ∈ Λ, q.eval (l : ArtinGaloisStruct462) *
      (∏ m ∈ Λ.erase l, ((l : ArtinGaloisStruct462) - m))⁻¹ * (∏ m ∈ Λ.erase l, (X - C (m : ArtinGaloisStruct462))).coeff j := by
    intro j
    conv_lhs => rw [hq]
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, ← map_prod,
      ← mul_assoc, ← C_mul, coeff_C_mul, Finset.prod_inv_distrib]
  have h_step_hyp_43754 : ∀ j, v ((taylor c p).coeff j) * v e ^ j = v (q.coeff j) := by
    intro j; rw [hqc, map_mul, map_pow]
  have coeff_ne_zero_of_val_lem : Λ.Nonempty := Finset.card_pos.mp (by omega)
  have hcard : Λ.card ≤ N + 1 := by
    calc Λ.card ≤ (Finset.range (N + 1)).card :=
          Finset.card_le_card fun l hl => Finset.mem_range.mpr (Nat.lt_succ_of_le (hΛ l hl).1)
      _ = N + 1 := Finset.card_range _
  have h_card_le_hyp_198 : ∀ l ∈ Λ, (Λ.erase l).card ≤ N := by
    intro l hl; rw [Finset.card_erase_of_mem hl]; omega
  have hmem : ∀ l ∈ Λ, ∀ m ∈ Λ.erase l, m ≤ N ∧ m ≠ l := fun l _ m hm =>
    ⟨(hΛ m (Finset.mem_of_mem_erase hm)).1, Finset.ne_of_mem_erase hm⟩
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by
    obtain ⟨l, hl⟩ := coeff_ne_zero_of_val_lem
    exact (v.nonneg _).trans (hΛ l hl).2
  constructor
  · intro core_arithmetic_eq_lem_15176
    have core_arithmetic_eq_zero_lem_46 : 0 < v (N.factorial : ArtinGaloisStruct462) :=
      v.pos (by exact_mod_cast (Nat.factorial_pos N).ne')
    have hf1 : v (N.factorial : ArtinGaloisStruct462) ≤ 1 :=
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) core_arithmetic_eq_lem_15176
    have hpos : 0 < v (N.factorial : ArtinGaloisStruct462) ^ N := pow_pos core_arithmetic_eq_zero_lem_46 N
    have h_abs_hyp_36 : ∀ j, ∀ l ∈ Λ, v (N.factorial : ArtinGaloisStruct462) ^ N * v (q.eval (l : ArtinGaloisStruct462) *
        (∏ m ∈ Λ.erase l, ((l : ArtinGaloisStruct462) - m))⁻¹ *
          (∏ m ∈ Λ.erase l, (X - C (m : ArtinGaloisStruct462))).coeff j) ≤ t := by
      intro j l hl
      have hD : v (N.factorial : ArtinGaloisStruct462) ^ N ≤ v (∏ m ∈ Λ.erase l, ((l : ArtinGaloisStruct462) - m)) := by
        rw [map_prod]
        calc v (N.factorial : ArtinGaloisStruct462) ^ N ≤ v (N.factorial : ArtinGaloisStruct462) ^ (Λ.erase l).card :=
              pow_le_pow_of_le_one core_arithmetic_eq_zero_lem_46.le hf1 (h_card_le_hyp_198 l hl)
          _ = ∏ m ∈ Λ.erase l, v (N.factorial : ArtinGaloisStruct462) := (Finset.prod_const _).symm
          _ ≤ ∏ m ∈ Λ.erase l, v ((l : ArtinGaloisStruct462) - m) := by
            refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun m hm => ?_
            obtain ⟨k, core_arithmetic_exists_lem_758, h_le_hyp_13218, hk⟩ :=
              artin_galois_le_lem_3148 v (hΛ l hl).1 (hmem l hl m hm).1 (hmem l hl m hm).2.symm
            rw [hk]; exact artin_galois_le_lem_2192 v core_arithmetic_eq_lem_15176 core_arithmetic_exists_lem_758 h_le_hyp_13218
      have h_lt_hyp_780 : 0 < v (∏ m ∈ Λ.erase l, ((l : ArtinGaloisStruct462) - m)) := hpos.trans_le hD
      rw [map_mul, map_mul, map_inv₀, h_step_hyp_14030]
      have hc := coeff_prod_le_lem_2 v core_arithmetic_eq_lem_15176 (Λ.erase l) j
      have hp := (hΛ l hl).2
      have log_height_le_lem_26 : v (N.factorial : ArtinGaloisStruct462) ^ N * (v (∏ m ∈ Λ.erase l, ((l : ArtinGaloisStruct462) - m)))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one h_lt_hyp_780]; exact hD
      calc v (N.factorial : ArtinGaloisStruct462) ^ N * (v (p.eval (c + l * e)) *
            (v (∏ m ∈ Λ.erase l, ((l : ArtinGaloisStruct462) - m)))⁻¹ *
              v ((∏ m ∈ Λ.erase l, (X - C (m : ArtinGaloisStruct462))).coeff j))
          = (v (N.factorial : ArtinGaloisStruct462) ^ N * (v (∏ m ∈ Λ.erase l, ((l : ArtinGaloisStruct462) - m)))⁻¹) *
              v (p.eval (c + l * e)) * v ((∏ m ∈ Λ.erase l, (X - C (m : ArtinGaloisStruct462))).coeff j) := by ring
        _ ≤ 1 * t * 1 := by
          gcongr
        _ = t := by ring
    have hle : matrix_linear_dvd_of_ideal_prime_lem v p c (v e) ≤ t / v (N.factorial : ArtinGaloisStruct462) ^ N := by
      refine ciSup_le fun j => ?_
      rw [h_step_hyp_43754, le_div_iff₀ hpos, mul_comm, hcoeff]
      obtain ⟨l, hl, hb⟩ := IsNonarchimedean.finset_image_add_of_nonempty
        (fun l : ℕ => q.eval (l : ArtinGaloisStruct462) * (∏ m ∈ Λ.erase l, ((l : ArtinGaloisStruct462) - m))⁻¹ *
          (∏ m ∈ Λ.erase l, (X - C (m : ArtinGaloisStruct462))).coeff j) core_arithmetic_eq_lem_15176 coeff_ne_zero_of_val_lem
      exact (mul_le_mul_of_nonneg_left hb hpos.le).trans (h_abs_hyp_36 j l hl)
    rw [le_div_iff₀ hpos] at hle
    linarith
  · intro core_arithmetic_eq_lem_15176
    have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
    have h_abs_hyp_36 : ∀ j, ∀ l ∈ Λ, v (q.eval (l : ArtinGaloisStruct462) * (∏ m ∈ Λ.erase l, ((l : ArtinGaloisStruct462) - m))⁻¹ *
          (∏ m ∈ Λ.erase l, (X - C (m : ArtinGaloisStruct462))).coeff j) ≤ t * ((N : ℝ) + 1) ^ N := by
      intro j l hl
      have hD : 1 ≤ v (∏ m ∈ Λ.erase l, ((l : ArtinGaloisStruct462) - m)) := by
        rw [map_prod]
        calc (1 : ℝ) = ∏ m ∈ Λ.erase l, (1 : ℝ) := by simp
          _ ≤ _ := by
            refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun m hm => ?_
            obtain ⟨k, core_arithmetic_exists_lem_758, h_le_hyp_13218, hk⟩ :=
              artin_galois_le_lem_3148 v (hΛ l hl).1 (hmem l            hl m hm).1 (hmem l hl m hm).2.symm
            rw [hk, core_arithmetic_eq_lem_15176]; exact_mod_cast core_arithmetic_exists_lem_758
      have hc := (card_coeff_prod_le_lem v core_arithmetic_eq_lem_15176 N (Λ.erase l) (fun m hm => (hmem l hl m hm).1) j).trans
        (pow_le_pow_right₀ hN1 (h_card_le_hyp_198 l hl))
      rw [map_mul, map_mul, map_inv₀, h_step_hyp_14030]
      have hp := (hΛ l hl).2
      have hinv : (v (∏ m ∈ Λ.erase l, ((l : ArtinGaloisStruct462) - m)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD
      calc v (p.eval (c + l * e)) * (v (∏ m ∈ Λ.erase l, ((l : ArtinGaloisStruct462) - m)))⁻¹ *
              v ((∏ m ∈ Λ.erase l, (X - C (m : ArtinGaloisStruct462))).coeff j)
          ≤ t * 1 * ((N : ℝ) + 1) ^ N := by
            gcongr
        _ = t * ((N : ℝ) + 1) ^ N := by ring
    refine ciSup_le fun j => ?_
    rw [h_step_hyp_43754, hcoeff]
    refine (v.sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ (h_abs_hyp_36 j)).trans ?_
    rw [nsmul_eq_mul, pow_succ]
    have : (Λ.card : ℝ) ≤ N + 1 := by exact_mod_cast hcard
    have h0 : 0 ≤ t * ((N : ℝ) + 1) ^ N := by positivity
    nlinarith

end Arithmetic2.Parshin.WittSubspaceLawsNs2
