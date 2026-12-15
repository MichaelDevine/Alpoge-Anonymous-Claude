module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticIff

@[expose] public section

open Finset

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552

set_option linter.unusedSectionVars false

variable {Q : Type} [Fintype Q] [DecidableEq Q] {J k : ℕ} (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ) (R : Fin J → (CoreArithmeticNs2748 → Q) → ℚ)

def poly_tot_deg_mem_of_mvpoly_lem (c : Fin 3) (o : Option (Fin J)) : (CoreArithmeticNs2748 → Q) → ℚ :=
  if c = 0 then o.elim 0 R else o.elim (L c) 0

def schemes_curves_prop_lem_20 (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : CoreArithmeticNs2748 → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, poly_tot_deg_mem_of_mvpoly_lem L R (ω i) (ν i) fun l => z l i else 0

def IsAbsSumProdIffPred (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : CoreArithmeticNs2748 → {i // ν i = none} → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ ∀ i, ω i = 0 ↔ ν i ≠ none then
    ∏ i : {i // ν i = none}, L (ω i) fun l => z l i else 0

variable {L R}

theorem sum_eq_lem_1666 (h : L 0 = ∑ j, R j) (τ : Fin 3 → ℕ) : IsSumProdMemPred2 L k τ = ∑ ν, schemes_curves_prop_lem_20 L R τ ν := by
  have hp : ∀ c z, L c z = ∑ o, poly_tot_deg_mem_of_mvpoly_lem L R c o z := fun c z => by
    by_cases hc : c = 0 <;> simp [poly_tot_deg_mem_of_mvpoly_lem, hc, h]
  funext z
  simp only [IsSumProdMemPred2, schemes_curves_prop_lem_20, Finset.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs
  · simp only [hp, prod_univ_sum, Fintype.piFinset_univ]
  · simp

theorem core_arithmetic_eq_lem_22652 (q : ℚ) (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) :
    schemes_curves_prop_lem_20 (q • L) (q • R) τ ν = q ^ k • schemes_curves_prop_lem_20 L R τ ν := by
  have hp : ∀ c o z, poly_tot_deg_mem_of_mvpoly_lem (q • L) (q • R) c o z = q * poly_tot_deg_mem_of_mvpoly_lem L R c o z := fun c o z => by
    by_cases hc : c = 0 <;> cases o <;> simp [poly_tot_deg_mem_of_mvpoly_lem, hc]
  funext z
  simp [schemes_curves_prop_lem_20, hp, prod_mul_distrib, mul_sum]

theorem abs_sum_le_lem_40 (τ : Fin 3 → ℕ) : ∑ ν : Fin k → Option (Fin J), ∑ z, |(schemes_curves_prop_lem_20 L R τ ν z : ℝ)| ≤
    (∑ o, ∑ c, ∑ z, |(poly_tot_deg_mem_of_mvpoly_lem L R c o z : ℝ)|) ^ k := by
  rw [Fintype.sum_pow]
  refine sum_le_sum fun ν _ => ?_
  rw [prod_univ_sum, Fintype.piFinset_univ]
  simp only [schemes_curves_prop_lem_20, Rat.cast_sum]
  refine (sum_le_sum fun z _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  rw [prod_univ_sum, Fintype.piFinset_univ, ← (Equiv.piComm _).sum_comp]
  refine sum_le_sum fun z _ => ?_
  split_ifs
  · simp [abs_prod, Equiv.piComm, Function.swap]
  · simpa using prod_nonneg fun _ _ => abs_nonneg _

theorem prod_eq_lem_314 (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : CoreArithmeticNs2748 → Fin k → Q) :
    schemes_curves_prop_lem_20 L R τ ν z = (∏ i, (ν i).elim 1 R fun l => z l i) * IsAbsSumProdIffPred L τ ν fun l i => z l i := by
  rw [schemes_curves_prop_lem_20, IsAbsSumProdIffPred, mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hc : ∀ c, #{i | ω i = c} = τ c
  swap
  · simp [hc]
  rw [ite_eq_left hc, ite_and, ite_eq_left hc]
  split_ifs with hω
  · rw [← prod_subtype (p := fun i => ν i = none) {i | ν i = none} (by simp) fun i => L (ω i) fun l => z l i,
      prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have := hω i
    cases hi : ν i <;> simp_all [poly_tot_deg_mem_of_mvpoly_lem]
  · push Not at hω
    obtain ⟨i, hi⟩ := hω
    rw [mul_zero]
    refine prod_eq_zero (mem_univ i) ?_
    cases hi' : ν i <;> simp_all [poly_tot_deg_mem_of_mvpoly_lem]

theorem core_arithmetic_prop_lem_1118 (h : ∀ c, Integral (L c)) (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) :
    Integral (IsAbsSumProdIffPred L τ ν) := by
  choose n hn using h
  exact fun z => ⟨∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ ∀ i, ω i = 0 ↔ ν i ≠ none then
    ∏ i : {i // ν i = none}, n (ω i) fun l => z l i else 0, by simp [IsAbsSumProdIffPred, hn]⟩

theorem core_arithmetic_eq_zero_of_abs_lem_4 {τ : Fin 3 → ℕ} {ν : Fin k → Option (Fin J)} (h : #{i | ν i ≠ none} ≠ τ 0) :
    schemes_curves_prop_lem_20 L R τ ν = 0 := by
  funext z
  rw [prod_eq_lem_314, IsAbsSumProdIffPred, sum_eq_zero, mul_zero, Pi.zero_apply]
  refine fun ω _ => ite_eq_right fun hω => h ?_
  simp only [← hω.1 0, hω.2]

variable {u : ℕ} {p : Fin J → ℕ}

theorem core_arithmetic_eq_of_card_abs_lem (hQ : Fintype.card Q = 2 ^ u) (hL : ∀ c, Integral (L c))
    (hR : ∀ j, CoreArithmeticNs3876 coreArithmeticDef_1762 (R j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e) (τ : Fin 3 → ℕ)
    (ν : Fin k → Option (Fin J)) {a b n : ℕ} (ha : ∑ i, (ν i).elim 0 p = a)
    (hb : ∑ i, (ν i).elim 0 (fun j => u - p j) = b) (hn : #{i | ν i = none} = n) :
    CoreArithmeticNs3876 coreArithmeticDef_1762 (schemes_curves_prop_lem_20 L R τ ν) fun e => 2 ^ (![a, a, b, b] e + u * n * ![1, 1, 2, 0] e) := by
  have : Nonempty Q := Fintype.card_pos_iff.1 (hQ ▸ Nat.two_pow_pos u)
  have h1 : ∀ o : Option (Fin J), CoreArithmeticNs3876 coreArithmeticDef_1762 (o.elim 1 R) fun e =>
      2 ^ ![o.elim 0 p, o.elim 0 p, o.elim 0 fun j => u - p j, o.elim 0 fun j => u - p j] e := by
    rintro (_ | j)
    exacts [CoreArithmeticNs3876.mvpoly_poly_eq_lem.mono fun _ => Nat.one_le_two_pow, hR j]
  have h2 := (CoreArithmeticNs3876.sum_eq_lem_390 (X := fun _ _ => Q) fun i => h1 (ν i)).tensorKronecker (card_eq_lem_646 (core_arithmetic_prop_lem_1118 hL τ ν))
  refine CoreArithmeticNs3876.mono ((CoreArithmeticNs1646.sub' (fun _ x => (x, fun i => x i)) (prod_eq_lem_314 τ ν)).trans h2) fun e => le_of_eq ?_
  rw [Fintype.card_fun, Fintype.card_subtype, hn, hQ, ← pow_mul, ← pow_mul, prod_pow_eq_pow_sum, pow_add, mul_assoc,
    ← ha, ← hb]
  fin_cases e <;> rfl

theorem sum_eq_of_card_lem_2 (hQ : Fintype.card Q = 2 ^ u) (hL : ∀ c, Integral (L c)) (hp : ∀ j, p j ≤ u)
    (hR : ∀ j, CoreArithmeticNs3876 coreArithmeticDef_1762 (R j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e) (τ : Fin 3 → ℕ) (P : ℕ) :
    CoreArithmeticNs3876 coreArithmeticDef_1762 (∑ ν : Fin k → Option (Fin J), if ∑ i, (ν i).elim 0 p = P then schemes_curves_prop_lem_20 L R τ ν else 0) fun e =>
      ((J + 1) ^ k) ^ ![1, 1, 1, 0] e * 2 ^ (![min P (u * τ 0), min P (u * τ 0), u * τ 0 - P, u * τ 0 - P] e +
        u * (k - τ 0) * ![1, 1, 2, 0] e) := by
  have h1 : ∀ ν : Fin k → Option (Fin J), CoreArithmeticNs3876 coreArithmeticDef_1762 (if ∑ i, (ν i).elim 0 p = P then schemes_curves_prop_lem_20 L R τ ν else 0)
      fun e => 2 ^ (![min P (u * τ 0), min P (u * τ 0), u * τ 0 - P, u * τ 0 - P] e +
        u * (k - τ 0) * ![1, 1, 2, 0] e) := fun ν => by
    split_ifs with hP
    swap
    · exact CoreArithmeticNs3876.mvpoly_poly_eq_lem_20
    by_cases hm : #{i | ν i ≠ none} = τ 0
    swap
    · exact core_arithmetic_eq_zero_of_abs_lem_4 (L := L) (R := R) hm ▸ CoreArithmeticNs3876.mvpoly_poly_eq_lem_20
    have hsum : P + ∑ i, (ν i).elim 0 (fun j => u - p j) = u * τ 0 := by
      rw [← hP, ← hm, ← sum_add_distrib, card_filter, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      cases ν i <;> simp [hp]
    have hcard := card_filter_add_card_filter_not (s := univ) fun i => ν i = none
    rw [card_univ, Fintype.card_fin] at hcard
    exact core_arithmetic_eq_of_card_abs_lem hQ hL hR τ ν (by omega) (by omega) (by simp only [ne_eq] at hm; omega)
  have h2 := (CoreArithmeticNs1646.core_arithmetic_prop_lem_8 h1).trans (CoreArithmeticNs1646.tensorKronecker card_eq_lem_340 (CoreArithmeticNs1646.core_arithmetic_eq_lem_114 _))
  exact CoreArithmeticNs3876.mono (h2.trans (CoreArithmeticNs3876.tensorKronecker (CoreArithmeticNs1646.core_arithmetic_eq_lem_114 _) (CoreArithmeticNs1646.core_arithmetic_eq_lem_114 _))) fun e => by simp

theorem log_sum_le_of_prime_lem_58 {m : ℕ} (matrix_eq_zero_lem_168 : 0 < J) (hm : m ≤ k) (P : ℕ) :
    ∑ e : Fin 4, Real.log (((J + 1) ^ k) ^ ![1, 1, 1, 0] e * 2 ^ (![min P (u * m), min P (u * m), u * m - P,
      u * m - P] e + u * (k - m) * ![1, 1, 2, 0] e) : ℕ) ≤
      (2 * u * k + 2 * u * (k - m) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  have diff_on_diff_exists_lem_8 : ∀ a b : ℕ, Real.log (((J + 1) ^ k) ^ a * 2 ^ b : ℕ) = a * (k * Real.log (J + 1)) + b * Real.log 2 :=
    fun a b => by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  have hJ' : (1 : ℝ) ≤ J := Nat.one_le_cast.2 matrix_eq_zero_lem_168
  have h1 : Real.log (J + 1) ≤ Real.log 2 + Real.log J := by
    rw [← Real.log_mul two_ne_zero (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have h2 : ((min P (u * m) : ℕ) : ℝ) + (u * m - P : ℕ) = u * m := by
    exact_mod_cast (by omega : min P (u * m) + (u * m - P) = u * m)
  simp only [diff_on_diff_exists_lem_8]
  simp only [Fin.sum_univ_four, Matrix.cons_val, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm]
  have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
  have h4 := congrArg (· * Real.log 2) h2
  push_cast at h4 ⊢
  linarith

end CoreArithmeticNs552

end PlacedTensorLiouville
