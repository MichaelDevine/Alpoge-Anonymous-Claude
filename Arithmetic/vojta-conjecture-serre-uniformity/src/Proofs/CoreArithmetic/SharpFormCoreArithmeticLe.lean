module

public import Proofs.PolynomialRings.SharpFormPolyProdPoly

@[expose] public section

namespace Arithmetic2.V.SharpForm

open Finset

private def IsCoreArithmeticLePred370 (x : ℕ) : ℕ := (x + 3) / 2

private lemma core_arithmetic_le_lem_5798 (x : ℕ) : 1 ≤ IsCoreArithmeticLePred370 x := by unfold IsCoreArithmeticLePred370; omega

private lemma core_arithmetic_le_lem_566 (x : ℕ) : x ≤ 2 * (IsCoreArithmeticLePred370 x - 1) := by
  unfold IsCoreArithmeticLePred370; omega

private lemma sum_prod_le_lem_54 {x ν : ℕ} (h : x + 2 ≤ 2 * ν) : IsCoreArithmeticLePred370 x ≤ ν := by
  unfold IsCoreArithmeticLePred370; omega

private lemma sum_prod_le_lem_6 {ι : Type*} (s : Finset ι) (g : ι → ℕ)
    (hg : ∀ i, 1 ≤ g i) : ∑ i ∈ s, (g i - 1) + 1 ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    obtain ⟨k, hk⟩ : ∃ k, g a = k + 1 := ⟨g a - 1, by have := hg a; omega⟩
    rw [hk, Nat.add_sub_cancel, add_mul, one_mul]
    have hP : 1 ≤ ∏ i ∈ s, g i := by omega
    have := Nat.mul_le_mul_left k hP
    omega

private lemma sum_le_of_prod_lem {c n : ℕ} (a : Fin c → ℕ) (h : ∏ j, IsCoreArithmeticLePred370 (a j) ≤ n) :
    ∑ j, a j ≤ 2 * n := by
  have h1 := sum_prod_le_lem_6 univ (fun j => IsCoreArithmeticLePred370 (a j))
    (fun j => core_arithmetic_le_lem_5798 _)
  calc ∑ j, a j ≤ ∑ j, 2 * (IsCoreArithmeticLePred370 (a j) - 1) :=
        sum_le_sum fun j _ => core_arithmetic_le_lem_566 _
    _ = 2 * ∑ j, (IsCoreArithmeticLePred370 (a j) - 1) := by rw [mul_sum]
    _ ≤ 2 * n := by omega

private lemma exp_le_lem_82 {x : ℕ} (hx : 1 ≤ x) :
    (1 : ℝ) / (IsCoreArithmeticLePred370 x : ℝ) ^ 4 ≤ 1 / x - 1 / (x + 1) := by
  have hq : x + 2 ≤ 2 * IsCoreArithmeticLePred370 x := by unfold IsCoreArithmeticLePred370; omega
  have h_step_hyp_16228 : (x : ℝ) + 2 ≤ 2 * IsCoreArithmeticLePred370 x := by exact_mod_cast hq
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have h_dvd_hyp_98 : 8 * (x : ℝ) ≤ ((x : ℝ) + 2) ^ 2 := by nlinarith [sq_nonneg ((x : ℝ) - 2)]
  have h2 : 2 * ((x : ℝ) + 1) ≤ ((x : ℝ) + 2) ^ 2 := by nlinarith
  have h4 : 16 * ((x : ℝ) * (x + 1)) ≤ ((x : ℝ) + 2) ^ 4 := by
    have := mul_le_mul h_dvd_hyp_98 h2 (by positivity) (by positivity)
    nlinarith
  have hp : ((x : ℝ) + 2) ^ 4 ≤ (2 * (IsCoreArithmeticLePred370 x : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h_step_hyp_16228 4
  have h_eq_hyp_1326 : (x : ℝ) * (x + 1) ≤ (IsCoreArithmeticLePred370 x : ℝ) ^ 4 := by nlinarith
  have hpos : (0 : ℝ) < x * (x + 1) := by positivity
  rw [show (1 : ℝ) / x - 1 / (x + 1) = 1 / (x * (x + 1)) by field_simp; ring]
  exact one_div_le_one_div_of_le hpos h_eq_hyp_1326

private lemma sum_le_lem_322 (M : ℕ) :
    ∑ x ∈ range (M + 1), (1 : ℝ) / (IsCoreArithmeticLePred370 x : ℝ) ^ 4 ≤ 2 - 1 / (M + 1) := by
  induction M with
  | zero => norm_num [IsCoreArithmeticLePred370]
  | succ M ih =>
    rw [sum_range_succ]
    have := exp_le_lem_82 (x := M + 1) (by omega)
    push_cast at this ⊢
    linarith

private lemma sum_le_lem_486 (M : ℕ) :
    ∑ x ∈ range M, (1 : ℝ) / (IsCoreArithmeticLePred370 x : ℝ) ^ 4 ≤ 2 := by
  rcases M with _ | M
  · simp
  · have := sum_le_lem_322 M
    have : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
    linarith

theorem core_arithmetic_eq_lem_14008 : IsCardSumProdExistsPred := by
  intro n c
  classical
  let t : Fin c → Finset ℕ := fun _ => range (2 * n + 1)
  let 𝒜 := (Fintype.piFinset t).filter (fun a => ∏ j, IsCoreArithmeticLePred370 (a j) ≤ n)
  refine ⟨𝒜, ?_, fun a ha => sum_le_of_prod_lem a (mem_filter.1 ha).2, ?_⟩
  · have key : ∀ a ∈ 𝒜, (1 : ℝ) ≤ (n : ℝ) ^ 4 * ∏ j, 1 / (IsCoreArithmeticLePred370 (a j) : ℝ) ^ 4 := by
      intro a ha
      have hn : ∏ j, IsCoreArithmeticLePred370 (a j) ≤ n := (mem_filter.1 ha).2
      have h1 : 0 < ∏ j, IsCoreArithmeticLePred370 (a j) := prod_pos fun j _ => core_arithmetic_le_lem_5798 _
      have hP : (1 : ℝ) ≤ ∏ j, (IsCoreArithmeticLePred370 (a j) : ℝ) := by exact_mod_cast h1
      have h_mem_hyp_3346 : ∏ j, (IsCoreArithmeticLePred370 (a j) : ℝ) ≤ n := by exact_mod_cast hn
      have deriv_coeff_nat_deg_le_lem_6 : (∏ j, (IsCoreArithmeticLePred370 (a j) : ℝ)) ^ 4 ≤ (n : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) h_mem_hyp_3346 4
      rw [show ∏ j, 1 / (IsCoreArithmeticLePred370 (a j) : ℝ) ^ 4 = 1 / (∏ j, (IsCoreArithmeticLePred370 (a j) : ℝ)) ^ 4 by
        simp [one_div, prod_inv_distrib, prod_pow]]
      rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
      exact deriv_coeff_nat_deg_le_lem_6
    have hR : (𝒜.card : ℝ) ≤ 2 ^ c * (n : ℝ) ^ 4 := by
      calc (𝒜.card : ℝ) = ∑ a ∈ 𝒜, (1 : ℝ) := by simp
        _ ≤ ∑ a ∈ 𝒜, (n : ℝ) ^ 4 * ∏ j, 1 / (IsCoreArithmeticLePred370 (a j) : ℝ) ^ 4 := sum_le_sum key
        _ ≤ ∑ a ∈ Fintype.piFinset t, (n : ℝ) ^ 4 * ∏ j, 1 / (IsCoreArithmeticLePred370 (a j) : ℝ) ^ 4 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = (n : ℝ) ^ 4 * ∏ j, ∑ x ∈ t j, 1 / (IsCoreArithmeticLePred370 x : ℝ) ^ 4 := by
          rw [prod_univ_sum, mul_sum]
        _ ≤ (n : ℝ) ^ 4 * ∏ _j : Fin c, (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity)
            fun _ _ => sum_le_lem_486 _) (by positivity)
        _ = 2 ^ c * (n : ℝ) ^ 4 := by simp [mul_comm]
    exact_mod_cast hR
  · intro ν a hν ha
    have hle : ∏ j, IsCoreArithmeticLePred370 (a j) ≤ n :=
      (prod_le_prod fun j _ => sum_prod_le_lem_54 (ha j)).trans hν
    have hsum := sum_le_of_prod_lem a hle
    refine mem_filter.2 ⟨Fintype.mem_piFinset.2 fun j => mem_range.2 ?_, hle⟩
    have := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ j)
    omega

end Arithmetic2.V.SharpForm
