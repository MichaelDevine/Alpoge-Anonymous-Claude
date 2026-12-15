module

public import Proofs.CoreArithmetic.CoreArithmeticNs2166CoreArithmeticExistsPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs2166CombinatoricsGraphIffPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2166SumEq1238Part2

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2166
set_option linter.unusedSectionVars false
variable {V A : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (X v)]
  {m ν : ℕ} {Y E : (∀ v, X v) → ℚ} (r : (V → Fin m) → A → ∀ v, Fin ν → X v)
  {θ : (V → Fin m) → A → ℚ}

variable (Y E θ) in
def pattern (c : (V → Fin (m + 1)) → Fin (ν + 1)) : (∀ s : WittSubspaceNs64 V m, Fin ν → X s.1.2) → ℚ :=
  absDef_574 (Ξ := fun v => Fin ν → X v) r θ fun t => IsCombinatoricsGraphIffPred16 Y E ν (c t)

variable (Y E θ) in
def IsSumExistsPred118 (k : ℝ) : (∀ s : WittSubspaceNs64 V m, Fin ν → X s.1.2) → ℚ :=
  ∑ c : (V → Fin (m + 1)) → Fin (ν + 1), if k ≤ ∑ t, ((c t : ℕ) : ℝ) then pattern Y E r θ c else 0

private theorem sum_eq_lem_334 {ι : Type} [Fintype ι] {f : ι → ℚ} {D : ℚ} (h : ∀ i, ∃ n : ℤ, f i = D * n) :
    ∃ n : ℤ, ∑ i, f i = D * n := by
  choose n hn using h
  exact ⟨∑ i, n i, by simp [hn, mul_sum]⟩

section integers
variable (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1)
include hθ

private theorem sum_eq_lem_686 (hY : Integral Y) {N : ℕ} (hE : ∀ x, ∃ n : ℤ, E x = N * n)
    (c : (V → Fin (m + 1)) → Fin (ν + 1)) (x : ∀ s : WittSubspaceNs64 V m, Fin ν → X s.1.2) :
    ∃ n : ℤ, pattern Y E r θ c x = N ^ (∑ t, (ν - (c t : ℕ))) * n :=
  sum_eq_lem_1272 r hθ (fun t => core_arithmetic_eq_lem_20228 hY hE ν (c t)) x

theorem core_arithmetic_eq_lem_14058 (hY : Integral Y) (hE : Integral E) (k : ℝ) : Integral (IsSumExistsPred118 Y E r θ k) := by
  intro x
  rw [IsSumExistsPred118, Finset.sum_apply]
  refine (sum_eq_lem_334 (D := 1) fun c => ?_).imp fun n h => h.trans (one_mul _)
  split_ifs
  · obtain ⟨n, hn⟩ := sum_eq_lem_686 r hθ hY (E := E) (N := 1) (fun x => by simpa using hE x) c x
    exact ⟨n, by simp [hn]⟩
  · exact ⟨0, by simp⟩

theorem core_arithmetic_prop_of_card_lem_44 (hY : Integral Y) {N : ℕ} (hE : ∀ x, ∃ n : ℤ, E x = N * n) {k : ℝ} {e : ℕ}
    (he : e + k ≤ ν * (m + 1) ^ Fintype.card V) (x : ∀ s : WittSubspaceNs64 V m, Fin ν → X s.1.2) :
    ∃ n : ℤ, absDef_574 (Ξ := fun v => Fin ν → X v) r θ (fun _ => tensorPower ν (Y + E)) x - IsSumExistsPred118 Y E r θ k x =
      N ^ e * n := by
  rw [abs_sum_eq_lem_18, core_arithmetic_eq_of_sum_lem_20, IsSumExistsPred118, Finset.sum_apply, Finset.sum_apply, ← sum_sub_distrib]
  refine sum_eq_lem_334 fun c => ?_
  split_ifs with hc
  · exact ⟨0, by simp [pattern]⟩
  · obtain ⟨n, hn⟩ := sum_eq_lem_686 r hθ hY hE c x
    have : (e : ℝ) ≤ ∑ t, ((ν - (c t : ℕ) : ℕ) : ℝ) := by
      simp [Nat.cast_sub, Fin.is_le, sum_sub_distrib]
      linarith [not_le.mp hc]
    refine ⟨N ^ (∑ t, (ν - (c t : ℕ)) - e) * n, ?_⟩
    rw [Pi.zero_apply, sub_zero]
    refine hn.trans ?_
    push_cast
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by exact_mod_cast this)]

theorem card_abs_le_lem_92 {M : ℝ} (hM : ∀ x, |(Y x : ℝ)| + |(E x : ℝ)| ≤ M) (prop_fld_1538 : 0 ≤ M) (k : ℝ)
    (x : ∀ s : WittSubspaceNs64 V m, Fin ν → X s.1.2) : |(IsSumExistsPred118 Y E r θ k x : ℝ)| ≤
      (Fintype.card A : ℝ) ^ m ^ Fintype.card V * ((2 * M) ^ (m + 1) ^ Fintype.card V) ^ ν := by
  rw [IsSumExistsPred118, Finset.sum_apply, Rat.cast_sum, pow_right_comm (2 * M), mul_pow]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _c : (V → Fin (m + 1)) → Fin (ν + 1), ∑ _z : (V → Fin m) → A,
        (M ^ ν) ^ (m + 1) ^ Fintype.card V := by
        refine sum_le_sum fun c _ => ?_
        split_ifs
        · refine (abs_prod_prop_of_sum_lem r hθ _ x).trans (sum_le_sum fun z _ => ?_)
          refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun t _ =>
            abs_le_lem_1668 hM ν _ _).trans_eq ?_
          rw [prod_const, card_univ, Fintype.card_fun, Fintype.card_fin]
        · simp only [Pi.zero_apply, Rat.cast_zero, abs_zero]
          positivity
    _ ≤ _ := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [mul_left_comm, ← mul_pow (ν + 1 : ℝ)]
        gcongr
        exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self

end integers

theorem log_card_le_lem_202 (F : Flat) (y : V → EuclideanPlaneR2) {β η : ℝ} (hη : 0 ≤ η)
    (hY : Y ≠ 0 → F.val (core_arithmetic_eq_lem_4396 Y y) ≤ β - η) (hE : E ≠ 0 → F.val (core_arithmetic_eq_lem_4396 E y) ≤ β) {k : ℝ}
    (h : IsSumExistsPred118 Y E r θ k ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (IsSumExistsPred118 Y E r θ k) fun s => IsSumEqPred34 y s.1) ≤
      ν * (m + 1) ^ Fintype.card V * (β + F.g y * Real.log 2) - k * η +
        (F.g fun s : WittSubspaceNs64 V m => IsSumEqPred34 y s.1) *
          ((m + 1) ^ Fintype.card V * Real.log (ν + 1)) := by
  refine (F.log_card_sum_le_lem_2 _ _ (s := ν * (m + 1) ^ Fintype.card V * (β + F.g y * Real.log 2) - k * η)
    (fun c hc => ?_) h).trans_eq ?_
  · split_ifs at hc ⊢ with hk
    · refine (sum_le_lem_88 r θ y F hc).trans ((sum_le_sum fun t _ =>
        log_le_lem_1172 F.toLogPlacedTensorCost y hY hE (core_arithmetic_ne_zero_lem_130 r θ hc t)).trans ?_)
      rw [sum_sub_distrib, sum_const, card_univ, ← sum_mul, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_fin]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hk hη]
    · exact absurd rfl hc
  · simp [Real.log_pow]

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2166
