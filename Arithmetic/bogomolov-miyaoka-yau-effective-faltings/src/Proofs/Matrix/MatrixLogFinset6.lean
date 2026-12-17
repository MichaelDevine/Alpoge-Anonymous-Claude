module

public import Proofs.Matrix.MatrixFinsetCardIff

@[expose] public section

open Finset

namespace aux_sym_4249

namespace AuxNs1051

set_option linter.unusedSectionVars false

variable {Q : Type} [Fintype Q] [DecidableEq Q] {J k : ℕ} (L : Fin 3 → (aux_sym_7379 → Q) → ℚ) (R : Fin J → (aux_sym_7379 → Q) → ℚ)

def aux_decl_365 (c : Fin 3) (o : Option (Fin J)) : (aux_sym_7379 → Q) → ℚ :=
  if c = 0 then o.elim 0 R else o.elim (L c) 0

def aux_decl_435 (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : aux_sym_7379 → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, aux_decl_365 L R (ω i) (ν i) fun l => z l i else 0

def optionSumProdDef_3 (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : aux_sym_7379 → {i // ν i = none} → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ ∀ i, ω i = 0 ↔ ν i ≠ none then
    ∏ i : {i // ν i = none}, L (ω i) fun l => z l i else 0

variable {L R}

theorem sum_eq_lem_575 (h : L 0 = ∑ j, R j) (τ : Fin 3 → ℕ) : aux_decl_1013 L k τ = ∑ ν, aux_decl_435 L R τ ν := by
  have hp : ∀ c z, L c z = ∑ o, aux_decl_365 L R c o z := fun c z => by
    by_cases hc : c = 0 <;> simp [aux_decl_365, hc, h]
  funext z
  simp only [aux_decl_1013, aux_decl_435, Finset.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs
  · simp only [hp, prod_univ_sum, Fintype.piFinset_univ]
  · simp

theorem eq_of_option_lem_83 (q : ℚ) (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) :
    aux_decl_435 (q • L) (q • R) τ ν = q ^ k • aux_decl_435 L R τ ν := by
  have hp : ∀ c o z, aux_decl_365 (q • L) (q • R) c o z = q * aux_decl_365 L R c o z := fun c o z => by
    by_cases hc : c = 0 <;> cases o <;> simp [aux_decl_365, hc]
  funext z
  simp [aux_decl_435, hp, prod_mul_distrib, mul_sum]

theorem option_sum_le_lem_2 (τ : Fin 3 → ℕ) : ∑ ν : Fin k → Option (Fin J), ∑ z, |(aux_decl_435 L R τ ν z : ℝ)| ≤
    (∑ o, ∑ c, ∑ z, |(aux_decl_365 L R c o z : ℝ)|) ^ k := by
  rw [Fintype.sum_pow]
  refine sum_le_sum fun ν _ => ?_
  rw [prod_univ_sum, Fintype.piFinset_univ]
  simp only [aux_decl_435, Rat.cast_sum]
  refine (sum_le_sum fun z _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  rw [prod_univ_sum, Fintype.piFinset_univ, ← (Equiv.piComm _).sum_comp]
  refine sum_le_sum fun z _ => ?_
  split_ifs
  · simp [abs_prod, Equiv.piComm, Function.swap]
  · simpa using prod_nonneg fun _ _ => abs_nonneg _

theorem prod_eq_of_option_lem_4 (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : aux_sym_7379 → Fin k → Q) :
    aux_decl_435 L R τ ν z = (∏ i, (ν i).elim 1 R fun l => z l i) * optionSumProdDef_3 L τ ν fun l i => z l i := by
  rw [aux_decl_435, optionSumProdDef_3, mul_sum]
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
    cases hi : ν i <;> simp_all [aux_decl_365]
  · push Not at hω
    obtain ⟨i, hi⟩ := hω
    rw [mul_zero]
    refine prod_eq_zero (mem_univ i) ?_
    cases hi' : ν i <;> simp_all [aux_decl_365]

theorem of_option_lem_17 (h : ∀ c, Integral (L c)) (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) :
    Integral (optionSumProdDef_3 L τ ν) := by
  choose n hn using h
  exact fun z => ⟨∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ ∀ i, ω i = 0 ↔ ν i ≠ none then
    ∏ i : {i // ν i = none}, n (ω i) fun l => z l i else 0, by simp [optionSumProdDef_3, hn]⟩

theorem eq_zero_of_option_lem_8 {τ : Fin 3 → ℕ} {ν : Fin k → Option (Fin J)} (h : #{i | ν i ≠ none} ≠ τ 0) :
    aux_decl_435 L R τ ν = 0 := by
  funext z
  rw [prod_eq_of_option_lem_4, optionSumProdDef_3, sum_eq_zero, mul_zero, Pi.zero_apply]
  refine fun ω _ => ite_eq_right fun hω => h ?_
  simp only [← hω.1 0, hω.2]

variable {u : ℕ} {p : Fin J → ℕ}

theorem of_card_option_lem_4 (hQ : Fintype.card Q = 2 ^ u) (hL : ∀ c, Integral (L c))
    (hR : ∀ j, AuxNs6664 auxDef_8380 (R j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e) (τ : Fin 3 → ℕ)
    (ν : Fin k → Option (Fin J)) {a b n : ℕ} (ha : ∑ i, (ν i).elim 0 p = a)
    (hb : ∑ i, (ν i).elim 0 (fun j => u - p j) = b) (hn : #{i | ν i = none} = n) :
    AuxNs6664 auxDef_8380 (aux_decl_435 L R τ ν) fun e => 2 ^ (![a, a, b, b] e + u * n * ![1, 1, 2, 0] e) := by
  have : Nonempty Q := Fintype.card_pos_iff.1 (hQ ▸ Nat.two_pow_pos u)
  have h1 : ∀ o : Option (Fin J), AuxNs6664 auxDef_8380 (o.elim 1 R) fun e =>
      2 ^ ![o.elim 0 p, o.elim 0 p, o.elim 0 fun j => u - p j, o.elim 0 fun j => u - p j] e := by
    rintro (_ | j)
    exacts [AuxNs6664.aux_sym_62.mono fun _ => Nat.one_le_two_pow, hR j]
  have h2 := (AuxNs6664.aux_decl_529 (X := fun _ _ => Q) fun i => h1 (ν i)).aux_sym_6806 (card_lem_166 (of_option_lem_17 hL τ ν))
  refine AuxNs6664.mono ((AuxNs2818.sub' (fun _ x => (x, fun i => x i)) (prod_eq_of_option_lem_4 τ ν)).trans h2) fun e => le_of_eq ?_
  rw [Fintype.card_fun, Fintype.card_subtype, hn, hQ, ← pow_mul, ← pow_mul, prod_pow_eq_pow_sum, pow_add, mul_assoc,
    ← ha, ← hb]
  fin_cases e <;> rfl

theorem option_sum_eq_of_card_lem (hQ : Fintype.card Q = 2 ^ u) (hL : ∀ c, Integral (L c)) (hp : ∀ j, p j ≤ u)
    (hR : ∀ j, AuxNs6664 auxDef_8380 (R j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e) (τ : Fin 3 → ℕ) (P : ℕ) :
    AuxNs6664 auxDef_8380 (∑ ν : Fin k → Option (Fin J), if ∑ i, (ν i).elim 0 p = P then aux_decl_435 L R τ ν else 0) fun e =>
      ((J + 1) ^ k) ^ ![1, 1, 1, 0] e * 2 ^ (![min P (u * τ 0), min P (u * τ 0), u * τ 0 - P, u * τ 0 - P] e +
        u * (k - τ 0) * ![1, 1, 2, 0] e) := by
  have h1 : ∀ ν : Fin k → Option (Fin J), AuxNs6664 auxDef_8380 (if ∑ i, (ν i).elim 0 p = P then aux_decl_435 L R τ ν else 0)
      fun e => 2 ^ (![min P (u * τ 0), min P (u * τ 0), u * τ 0 - P, u * τ 0 - P] e +
        u * (k - τ 0) * ![1, 1, 2, 0] e) := fun ν => by
    split_ifs with hP
    swap
    · exact AuxNs6664.aux_sym_256
    by_cases hm : #{i | ν i ≠ none} = τ 0
    swap
    · exact eq_zero_of_option_lem_8 (L := L) (R := R) hm ▸ AuxNs6664.aux_sym_256
    have hsum : P + ∑ i, (ν i).elim 0 (fun j => u - p j) = u * τ 0 := by
      rw [← hP, ← hm, ← sum_add_distrib, card_filter, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      cases ν i <;> simp [hp]
    have hcard := card_filter_add_card_filter_not (s := univ) fun i => ν i = none
    rw [card_univ, Fintype.card_fin] at hcard
    exact of_card_option_lem_4 hQ hL hR τ ν (by omega) (by omega) (by simp only [ne_eq] at hm; omega)
  have h2 := (AuxNs2818.aux_sym_39 h1).trans (AuxNs2818.aux_sym_6806 card_lem_79 (AuxNs2818.aux_sym_169 _))
  exact AuxNs6664.mono (h2.trans (AuxNs6664.aux_sym_6806 (AuxNs2818.aux_sym_169 _) (AuxNs2818.aux_sym_169 _))) fun e => by simp

theorem log_sum_le_lem_75 {m : ℕ} (aux_sym_5952 : 0 < J) (hm : m ≤ k) (P : ℕ) :
    ∑ e : Fin 4, Real.log (((J + 1) ^ k) ^ ![1, 1, 1, 0] e * 2 ^ (![min P (u * m), min P (u * m), u * m - P,
      u * m - P] e + u * (k - m) * ![1, 1, 2, 0] e) : ℕ) ≤
      (2 * u * k + 2 * u * (k - m) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  have aux_sym_5417 : ∀ a b : ℕ, Real.log (((J + 1) ^ k) ^ a * 2 ^ b : ℕ) = a * (k * Real.log (J + 1)) + b * Real.log 2 :=
    fun a b => by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  have hJ' : (1 : ℝ) ≤ J := Nat.one_le_cast.2 aux_sym_5952
  have h1 : Real.log (J + 1) ≤ Real.log 2 + Real.log J := by
    rw [← Real.log_mul two_ne_zero (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have h2 : ((min P (u * m) : ℕ) : ℝ) + (u * m - P : ℕ) = u * m := by
    exact_mod_cast (by omega : min P (u * m) + (u * m - P) = u * m)
  simp only [aux_sym_5417]
  simp only [Fin.sum_univ_four, Matrix.cons_val, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm]
  have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
  have h4 := congrArg (· * Real.log 2) h2
  push_cast at h4 ⊢
  linarith

end AuxNs1051

end aux_sym_4249
