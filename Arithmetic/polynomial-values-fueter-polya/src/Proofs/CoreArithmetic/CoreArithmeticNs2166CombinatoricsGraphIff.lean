module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart4

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2166
set_option linter.unusedSectionVars false
variable {V P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] {Y E : (∀ v, X v) → ℚ}

def IsCombinatoricsGraphIffPred16 (Y E : (∀ v, X v) → ℚ) (ν k : ℕ) : (∀ v, Fin ν → X v) → ℚ :=
  ∑ σ : Fin ν → Bool, if #{i | σ i = true} = k then sum_eq_lem_390 (X := fun _ => X) fun i => cond (σ i) Y E else 0

theorem abs_sum_eq_lem_18 (ν : ℕ) : tensorPower ν (Y + E) = ∑ k : Fin (ν + 1), IsCombinatoricsGraphIffPred16 Y E ν k := by
  have once (σ : Fin ν → Bool) (S : (∀ v, Fin ν → X v) → ℚ) :
      (∑ k : Fin (ν + 1), if #{i | σ i = true} = k then S else 0) = S := by
    have hσ : #{i | σ i = true} < ν + 1 := Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin ν))
    rw [Fintype.sum_eq_single ⟨_, hσ⟩ fun k hk => ite_eq_right fun e => hk (Fin.ext e.symm), ite_eq_left rfl]
  simp only [IsCombinatoricsGraphIffPred16]
  rw [sum_comm]
  funext w
  simp only [once, Finset.sum_apply, sum_eq_lem_390]
  rw [← Fintype.prod_sum fun i b => cond b Y E fun v => w v i]
  simp [tensorPower]

theorem core_arithmetic_eq_lem_20228 (hY : Integral Y) {N : ℕ} (hE : ∀ x, ∃ n : ℤ, E x = N * n) (ν k : ℕ) (w : ∀ v, Fin ν → X v) :
    ∃ n : ℤ, IsCombinatoricsGraphIffPred16 Y E ν k w = N ^ (ν - k) * n := by
  choose a ha using hY
  choose b hb using hE
  refine ⟨∑ σ : Fin ν → Bool, if #{i | σ i = true} = k then ∏ i, cond (σ i) a b fun v => w v i else 0, ?_⟩
  rw [IsCombinatoricsGraphIffPred16, Finset.sum_apply, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  split_ifs with hσ
  · have hcard : #{i | ¬σ i = true} = ν - k := by
      have := card_filter_add_card_filter_not (s := univ) fun i => σ i = true
      rw [card_univ, Fintype.card_fin] at this
      omega
    rw [← hcard, ← prod_const, prod_filter, Int.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    cases hi : σ i <;> simp [hi, ha, hb]
  · simp

theorem abs_le_lem_1668 {M : ℝ} (hM : ∀ x, |(Y x : ℝ)| + |(E x : ℝ)| ≤ M) (ν k : ℕ) (w : ∀ v, Fin ν → X v) :
    |(IsCombinatoricsGraphIffPred16 Y E ν k w : ℝ)| ≤ M ^ ν := by
  rw [IsCombinatoricsGraphIffPred16, Finset.sum_apply, Rat.cast_sum]
  calc _ ≤ ∑ σ : Fin ν → Bool, ∏ i, |((cond (σ i) Y E fun v => w v i : ℚ) : ℝ)| := by
        refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun σ _ => ?_)
        split_ifs
        · rw [sum_eq_lem_390, Rat.cast_prod, abs_prod]
        · simpa using prod_nonneg fun _ _ => abs_nonneg _
    _ = ∏ i, (|(Y fun v => w v i : ℝ)| + |(E fun v => w v i : ℝ)|) := by
        rw [← Fintype.prod_sum fun i b => |((cond b Y E fun v => w v i : ℚ) : ℝ)|]
        simp
    _ ≤ M ^ ν := by
        rw [← Fin.prod_const]
        exact prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => hM _

theorem log_le_lem_1172 (F : LogPlacedTensorCost P) (y : V → P) {β η : ℝ} (hY : Y ≠ 0 → F.val (core_arithmetic_eq_lem_4396 Y y) ≤ β - η)
    (hE : E ≠ 0 → F.val (core_arithmetic_eq_lem_4396 E y) ≤ β) {ν k : ℕ} (h : IsCombinatoricsGraphIffPred16 Y E ν k ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (IsCombinatoricsGraphIffPred16 Y E ν k) y) ≤ ν * (β + F.g y * Real.log 2) - k * η := by
  refine (F.log_card_sum_le_lem_2 _ y (s := ν * β - k * η) (fun σ hσ => ?_) h).trans_eq ?_
  · split_ifs at hσ ⊢ with hk
    · have coeff_ne_zero_of_val_lem (i) : cond (σ i) Y E ≠ 0 := fun e => hσ <| funext fun w => prod_eq_zero (mem_univ i) (congrFun e _)
      have coreArithmeticDef_646 (i) : F.val (core_arithmetic_eq_lem_4396 (cond (σ i) Y E) y) ≤ β - if σ i = true then η else 0 := by
        have := coeff_ne_zero_of_val_lem i
        cases hi : σ i <;> rw [hi] at this
        exacts [by simpa using hE this, hY this]
      rw [F.sum_eq_lem_390 _ coeff_ne_zero_of_val_lem]
      refine (sum_le_sum fun i _ => coreArithmeticDef_646 i).trans_eq ?_
      rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, hk]
      simp
    · exact absurd rfl hσ
  · simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    ring

theorem log_le_lem_948 (F : LogPlacedTensorCost P) (y : V → P) {T : (∀ v, X v) → ℚ} (hY : Y ≠ 0 → F.val (core_arithmetic_eq_lem_4396 Y y) ≤ F.val (core_arithmetic_eq_lem_4396 T y))
    (h : T - Y ≠ 0) : F.val (core_arithmetic_eq_lem_4396 (T - Y) y) ≤ F.val (core_arithmetic_eq_lem_4396 T y) + F.g y * Real.log 2 := by
  have e : T - Y = ∑ b : Bool, cond b T ((-1 : ℚ) • Y) := by simp [sub_eq_add_neg]
  rw [e] at h ⊢
  refine (F.log_card_sum_le_lem_2 _ y (s := F.val (core_arithmetic_eq_lem_4396 T y)) (fun b hb => ?_) h).trans_eq (by simp)
  cases b
  · exact (F.smul (by norm_num) Y y).trans_le (hY fun e => hb (by simp [e]))
  · exact le_rfl

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2166
