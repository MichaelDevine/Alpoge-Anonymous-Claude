module

public import Proofs.CoreArithmetic.CoreArithmeticNs2166CoreArithmeticExists
public import Proofs.CoreArithmetic.CoreArithmeticNs2166CombinatoricsGraphIff
import Proofs.CoreArithmetic.CoreArithmeticNs2166SumEq1238

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2166
set_option linter.unusedSectionVars false
variable {V A : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (X v)] {m ν : ℕ}
  {Y E : (∀ v, X v) → ℚ} (r : (V → Fin m) → A → ∀ v, Fin ν → X v) {θ : (V → Fin m) → A → ℚ}

variable (Y E θ) in
def pattern (c : (V → Fin (m + 1)) → Fin (ν + 1)) : (∀ s : WittSubspaceNs64 V m, Fin ν → X s.1.2) → ℚ :=
  absDef_574 (Ξ := fun v => Fin ν → X v) r θ fun t => IsCombinatoricsGraphIffPred16 Y E ν (c t)

variable (Y E θ) in
def IsSumExistsPred118 (k : ℝ) : (∀ s : WittSubspaceNs64 V m, Fin ν → X s.1.2) → ℚ :=
  ∑ c : (V → Fin (m + 1)) → Fin (ν + 1), if k ≤ ∑ t, ((c t : ℕ) : ℝ) then pattern Y E r θ c else 0

private theorem sum_eq_lem_334 {ι : Type} [Fintype ι] {f : ι → ℚ} {D : ℚ} (h : ∀ i, ∃ n : ℤ, f i = D * n) :
    ∃ n : ℤ, ∑ i, f i = D * n := by
  choose n hn using h
  exact ⟨∑ i, n i, by simp only [hn, Int.cast_sum, mul_sum]⟩

section integers
variable (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1)
include hθ

theorem core_arithmetic_eq_lem_14058 (hY : Integral Y) (hE : Integral E) (k : ℝ) : Integral (IsSumExistsPred118 Y E r θ k) := fun x => by
  rw [IsSumExistsPred118, Finset.sum_apply]
  refine (sum_eq_lem_334 (D := 1) fun c => ?_).imp fun n hn => hn.trans (one_mul _)
  split_ifs
  · simpa [pattern] using sum_eq_lem_1272 r hθ (fun t => core_arithmetic_eq_lem_20228 (N := 1) hY (fun w => by simpa using hE w) ν (c t)) x
  · exact ⟨0, by simp⟩

theorem core_arithmetic_prop_of_card_lem_44 (hY : Integral Y) {N : ℕ} (hE : ∀ x, ∃ n : ℤ, E x = N * n) {k : ℝ} {e : ℕ}
    (he : e + k ≤ ν * (m + 1) ^ Fintype.card V) (x : ∀ s : WittSubspaceNs64 V m, Fin ν → X s.1.2) :
    ∃ n : ℤ, absDef_574 (Ξ := fun v => Fin ν → X v) r θ (fun _ => tensorPower ν (Y + E)) x - IsSumExistsPred118 Y E r θ k x = N ^ e * n := by
  rw [abs_sum_eq_lem_18, core_arithmetic_eq_of_sum_lem_20, IsSumExistsPred118, Finset.sum_apply, Finset.sum_apply, ← sum_sub_distrib]
  refine sum_eq_lem_334 fun c => ?_
  split_ifs with hc
  · exact ⟨0, by simp [pattern]⟩
  obtain ⟨n, hn⟩ := sum_eq_lem_1272 r hθ (fun t => core_arithmetic_eq_lem_20228 hY hE ν (c t)) x
  have hsum : ((∑ t, (ν - c t) : ℕ) : ℝ) = ν * (m + 1) ^ Fintype.card V - ∑ t, ((c t : ℕ) : ℝ) := by
    simp [Nat.cast_sub (Nat.le_of_lt_succ (c _).2), mul_comm]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show e ≤ ∑ t, (ν - c t) from Nat.cast_le (α := ℝ).1 (by linarith))
  exact ⟨N ^ d * n, by rw [hn, hd]; simp [pow_add, mul_assoc]⟩

theorem card_abs_le_lem_92 {M : ℝ} (hM : ∀ x, |(Y x : ℝ)| + |(E x : ℝ)| ≤ M) (prop_fld_1538 : 0 ≤ M) (k : ℝ)
    (x : ∀ s : WittSubspaceNs64 V m, Fin ν → X s.1.2) : |(IsSumExistsPred118 Y E r θ k x : ℝ)| ≤
      (Fintype.card A : ℝ) ^ m ^ Fintype.card V * ((2 * M) ^ (m + 1) ^ Fintype.card V) ^ ν := by
  have one (c) : |(pattern Y E r θ c x : ℝ)| ≤ (Fintype.card A : ℝ) ^ m ^ Fintype.card V *
      (M ^ ν) ^ (m + 1) ^ Fintype.card V := by
    refine (abs_prod_prop_of_sum_lem r hθ _ x).trans ((sum_le_sum fun z _ => prod_le_prod₀ (fun _ _ => abs_nonneg _)
      fun t _ => abs_le_lem_1668 hM ν (c t) _).trans_eq ?_)
    simp
  have count : (ν + 1 : ℝ) ≤ 2 ^ ν := by exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
  have term (c) :
      |((if k ≤ ∑ t, ((c t : ℕ) : ℝ) then pattern Y E r θ c else 0) x : ℝ)| ≤ |(pattern Y E r θ c x : ℝ)| := by
    split_ifs <;> simp
  rw [IsSumExistsPred118, Finset.sum_apply, Rat.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun c _ => (term c).trans (one c)).trans ?_)
  rw [← pow_mul (2 * M), mul_comm _ ν, pow_mul, mul_pow, mul_pow, nsmul_eq_mul, mul_left_comm]
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  gcongr

end integers

theorem log_card_le_lem_202 (F : Flat) (y : V → EuclideanPlaneR2) {β η : ℝ} (hη : 0 ≤ η) (hY : Y ≠ 0 → F.val (core_arithmetic_eq_lem_4396 Y y) ≤ β - η)
    (hE : E ≠ 0 → F.val (core_arithmetic_eq_lem_4396 E y) ≤ β) {k : ℝ} (h : IsSumExistsPred118 Y E r θ k ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (IsSumExistsPred118 Y E r θ k) fun s => IsSumEqPred34 y s.1) ≤
      ν * (m + 1) ^ Fintype.card V * (β + F.g y * Real.log 2) - k * η +
        (F.g fun s : WittSubspaceNs64 V m => IsSumEqPred34 y s.1) * ((m + 1) ^ Fintype.card V * Real.log (ν + 1)) := by
  refine (F.log_card_sum_le_lem_2 _ _ (fun c hc => ?_) h).trans_eq (by simp; rfl)
  split_ifs at hc ⊢ with hk
  · refine (sum_le_lem_88 r θ y F hc).trans
      ((sum_le_sum fun t _ => log_le_lem_1172 F.toLogPlacedTensorCost y hY hE (core_arithmetic_ne_zero_lem_130 r θ hc t)).trans ?_)
    rw [sum_sub_distrib, ← sum_mul _ _ η, sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ (ν : ℝ)]
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    gcongr
  · exact absurd rfl hc

theorem abs_eq_lem_1012 {U : Type} [Fintype U] [DecidableEq U] (F : Flat) (y : U → EuclideanPlaneR2) : F.g y = Flat.PolynomialRingsNs1990 y := by
  rcases isEmpty_or_nonempty U with hU | hU
  · rw [LogPlacedTensorCost.g, F.matrix_linear_prop_lem_2592 _ _ fun u => hU.elim u, zero_div, Subsingleton.elim y fun _ => 0, convex_measure_eq_zero_lem_996]
  · exact F.convex_measure_eq_lem_3028 y

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs2166
