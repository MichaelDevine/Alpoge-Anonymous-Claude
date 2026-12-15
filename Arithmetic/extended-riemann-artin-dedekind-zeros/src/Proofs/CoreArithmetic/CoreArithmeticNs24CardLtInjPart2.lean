module

public import Proofs.CoreArithmetic.ConvexMeasureNs2096CoreArithmeticEqPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
open Finset ConvexMeasureNs2096
variable {ι K : Type} [Fintype ι] {ν : ι → K} {π : ℝ}
theorem card_lt_of_inj_lem [Nonempty ι] (h : Function.Injective ν) :
    CoreArithmeticNs48 ν (1 / Fintype.card ι) := by
  classical
  intro c
  rw [one_div_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  exact Nat.cast_le_one.2 (card_le_one.2 fun a ha b hb =>
    h ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm))
theorem core_arithmetic_eq_lem_11140 [Field K] (p : ℕ) [CharP K p] (hp : 0 < p) {N : ℕ} (hN : p ≤ N) :
    CoreArithmeticNs48 (fun i : Fin N => (((i : ℕ) + 1 : ℕ) : K)) (2 / p) := by
  intro c
  have pp : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 : (1 : ℝ) ≤ N / p := by rw [le_div_iff₀ pp]; exact_mod_cast (by simpa using hN)
  have h2 : ((N / p : ℕ) : ℝ) ≤ N / p := Nat.cast_div_le
  classical
  have hS : (univ.filter fun i : Fin N => (((i : ℕ) + 1 : ℕ) : K) = c).card ≤ N / p + 1 := by
    refine (card_le_card_of_injOn (fun i : Fin N => ((i : ℕ) + 1) / p)
      (fun i _ => mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right i.2)))
      fun a ha b hb e => ?_).trans (card_range _).le
    simp only [mem_coe, mem_filter, mem_univ, true_and] at ha hb e
    have m := (CharP.natCast_eq_natCast K p).1 (ha.trans hb.symm)
    have := Nat.div_add_mod ((a : ℕ) + 1) p
    have := Nat.div_add_mod ((b : ℕ) + 1) p
    rw [Nat.ModEq] at m
    rw [e, m] at *
    exact Fin.ext (by omega)
  calc _ ≤ ((N / p : ℕ) : ℝ) + 1 := by exact_mod_cast hS
    _ ≤ 2 / p * Fintype.card (Fin N) := by
      rw [Fintype.card_fin, div_mul_eq_mul_div, mul_div_assoc]; linarith

open Classical in
def IsInjNeZeroPred8 [Zero K] (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ :=
  if Function.Injective (ν ∘ σ) ∧ ∀ v, ν (σ v) ≠ 0 then 0 else 1

omit [Fintype ι] in
theorem inj_ne_zero_lem_6 [Zero K] {k : ℕ} (σ : Fin k → ι) : 0 ≤ IsInjNeZeroPred8 ν σ := by
  unfold IsInjNeZeroPred8; split_ifs <;> norm_num

omit [Fintype ι] in
theorem inj_ne_zero_lem_24 [Zero K] {k : ℕ} {σ : Fin k → ι} (h : IsInjNeZeroPred8 ν σ < 1) :
    Function.Injective (ν ∘ σ) ∧ ∀ v, ν (σ v) ≠ 0 := by
  by_contra g
  simp [IsInjNeZeroPred8, g] at h
theorem core_arithmetic_le_lem_4940 [Nonempty ι] [Zero K] (hν : CoreArithmeticNs48 ν π) (k : ℕ) :
    (𝔼 σ : Fin k → ι, IsInjNeZeroPred8 ν σ) ≤ (k ^ 2 / 2 + k) * π := by
  classical
  have pt : ∀ σ : Fin k → ι, IsInjNeZeroPred8 ν σ ≤ (if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) +
      ∑ v, if ν (σ v) = 0 then (1 : ℝ) else 0 := fun σ => by
    by_cases hz : ∀ v, ν (σ v) ≠ 0
    · simp [IsInjNeZeroPred8, hz]
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := not_forall_not.1 hz
    have := single_le_sum (f := fun v => if ν (σ v) = 0 then (1 : ℝ) else 0)
      (fun _ _ => by positivity) (mem_univ v)
    simp only [IsInjNeZeroPred8, core_arithmetic_eq_lem_15176, ite_true] at this ⊢
    split_ifs <;> linarith
  refine (expect_le_expect fun σ _ => pt σ).trans ?_
  rw [expect_add_distrib, expect_sum_comm]
  have := sum_le_card_nsmul (univ : Finset (Fin k)) _ π fun v (_ : v ∈ univ) => (core_arithmetic_le_lem_2540
    (fun i => if ν i = 0 then (1 : ℝ) else 0) v).trans_le (card_le_lem_1068 hν 0)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith [inj_le_lem_20 hν k]

open Classical in
theorem card_exists_lem_114 (hν : CoreArithmeticNs48 ν π) {k : ℕ} (c : Fin k → K) :
    ((univ.filter fun i => ∃ v, ν i = c v).card : ℝ) ≤ k * π * Fintype.card ι := by
  calc _ ≤ ((univ.biUnion fun v => univ.filter fun i => ν i = c v).card : ℝ) := by
        exact_mod_cast card_le_card fun (i : ι) hi => by simpa using hi
    _ ≤ ∑ v : Fin k, ((univ.filter fun i => ν i = c v).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ v : Fin k, π * Fintype.card ι := sum_le_sum fun v _ => hν (c v)
    _ = _ := by simp [mul_assoc]
theorem core_arithmetic_le_lem_1182 {N p : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i)
    (schemes_curves_prop_lem_1272 : Finset (Fin N)) (h : 2 * (schemes_curves_prop_lem_1272.card + p) ≤ N) :
    ∃ i i' : Fin N, i ∉ schemes_curves_prop_lem_1272 ∧ (i' : ℕ) = i + p ∧ f i + f i' ≤ 4 * 𝔼 i, f i := by
  classical
  have : NeZero N := ⟨hN.ne'⟩
  let c : Fin N := ⟨p, by omega⟩
  let A := univ.filter fun i : Fin N => i ∉ schemes_curves_prop_lem_1272 ∧ (i : ℕ) + p < N
  have mvpoly_poly_eventually_lem_2 : (univ.filter fun i : Fin N => N ≤ (i : ℕ) + p).card ≤ p :=
    (card_le_card_of_injOn (fun i : Fin N => (i : ℕ) + p - N)
      (fun i hi => mem_range.2 (by
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hi; have := i.2; dsimp only; omega))
      fun i hi j hj e => by
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hi hj e
        exact Fin.ext (by omega)).trans (card_range p).le
  have cover : univ.filter (fun i : Fin N => ¬(i ∉ schemes_curves_prop_lem_1272 ∧ (i : ℕ) + p < N)) ⊆
      schemes_curves_prop_lem_1272 ∪ univ.filter fun i : Fin N => N ≤ (i : ℕ) + p := fun i hi => by
    simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
    exact or_iff_not_imp_left.2 fun b => not_lt.1 fun l => hi ⟨b, l⟩
  have coreArithmeticDef_2748 : N ≤ A.card + schemes_curves_prop_lem_1272.card + p := by
    have := card_filter_add_card_filter_not (s := univ)
      fun i : Fin N => i ∉ schemes_curves_prop_lem_1272 ∧ (i : ℕ) + p < N
    have := (card_le_card cover).trans (card_union_le _ _)
    rw [card_univ, Fintype.card_fin] at *; simp only [A]; omega
  have hE := Fintype.card_mul_expect f
  rw [Fintype.card_fin] at hE
  have PolynomialRingsNs1206 : 0 ≤ 𝔼 i, f i := expect_nonneg fun i _ => hf i
  have s1 : ∑ i ∈ A, f i ≤ ∑ i, f i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hf i
  have s2 : ∑ i ∈ A, f (i + c) ≤ ∑ i, f i := by
    rw [← Equiv.sum_comp (Equiv.addRight c) f]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hf _
  have CombinatoricsGraphGenNs : (N : ℝ) ≤ 2 * A.card := by exact_mod_cast (by omega : N ≤ 2 * A.card)
  obtain ⟨i, hi, le⟩ := exists_le_of_sum_le (card_pos.1 (by omega : 0 < A.card))
    (f := fun i => f i + f (i + c)) (g := fun _ => 4 * 𝔼 i, f i) (by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_right CombinatoricsGraphGenNs PolynomialRingsNs1206])
  simp only [A, mem_filter] at hi
  exact ⟨i, i + c, hi.2.1, by rw [Fin.val_add]; exact Nat.mod_eq_of_lt hi.2.2, le⟩
theorem core_arithmetic_ne_lem_18 [Field K] (p : ℕ) [CharP K p] (hp : 0 < p) {N k : ℕ} (hk : 8 * k ≤ p)
    (hN : 4 * p ≤ N) (c : Fin k → K) (f : Fin N → ℝ) :
    ∃ i i' : Fin N, (∀ v, (((i : ℕ) + 1 : ℕ) : K) ≠ c v) ∧ (i' : ℕ) = i + p ∧
      f i + f i' ≤ 3 * √(𝔼 i, f i ^ 2) := by
  classical
  have core_arithmetic_le_of_exp_norm_lem := card_exists_lem_114 (core_arithmetic_eq_lem_11140 (K := K) p hp (by omega : p ≤ N)) c
  rw [Fintype.card_fin] at core_arithmetic_le_of_exp_norm_lem
  have pp : (0 : ℝ) < p := by exact_mod_cast hp
  have core_arithmetic_eq_lem_17608 : (8 * k : ℝ) ≤ p := by exact_mod_cast hk
  set schemes_curves_prop_lem_1272 := univ.filter fun i : Fin N => ∃ v, (((i : ℕ) + 1 : ℕ) : K) = c v
  have q : (4 * schemes_curves_prop_lem_1272.card : ℝ) ≤ N := by
    have := mul_le_mul_of_nonneg_right ((div_le_one pp).2 core_arithmetic_eq_lem_17608) (Nat.cast_nonneg (α := ℝ) N)
    rw [div_mul_eq_mul_div, div_le_iff₀ pp] at this
    rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ pp] at core_arithmetic_le_of_exp_norm_lem
    nlinarith
  have q' : 4 * schemes_curves_prop_lem_1272.card ≤ N := by exact_mod_cast q
  obtain ⟨i, i', hi, hi', le⟩ :=
    core_arithmetic_le_lem_1182 (by omega) (fun i => f i ^ 2) (fun i => sq_nonneg _) schemes_curves_prop_lem_1272
      (by show 2 * (schemes_curves_prop_lem_1272.card + p) ≤ N; omega)
  refine ⟨i, i', fun v e => hi (mem_filter.2 ⟨mem_univ _, v, e⟩), hi', ?_⟩
  have S0 : 0 ≤ 𝔼 i, f i ^ 2 := expect_nonneg fun i _ => sq_nonneg _
  nlinarith [Real.sqrt_nonneg (𝔼 i, f i ^ 2), Real.sq_sqrt S0, sq_nonneg (f i - f i')]
end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24
