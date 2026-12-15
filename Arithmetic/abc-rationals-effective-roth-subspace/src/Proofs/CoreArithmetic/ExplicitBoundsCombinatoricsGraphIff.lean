import Proofs.CoreArithmetic.ExplicitBoundsAbsSumEq
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

open Complex Finset
open scoped Real

namespace ExplicitBounds

variable {ι : Type} [Fintype ι] {Λ : AddSubgroup (ι → ℤ)} {U B : ℕ}

open scoped Classical in
private noncomputable def IsCombinatoricsGraphIffPred20 (Λ : AddSubgroup (ι → ℤ)) (U : ℕ) : Finset (ι → ℤ) :=
  (Fintype.piFinset fun _ : ι => Ico (0 : ℤ) U).filter (· ∈ Λ)

private theorem combinatorics_graph_iff_lem_56 {v : ι → ℤ} :
    v ∈ IsCombinatoricsGraphIffPred20 Λ U ↔ (∀ i, 0 ≤ v i ∧ v i < U) ∧ v ∈ Λ := by
  classical
  simp [IsCombinatoricsGraphIffPred20, Fintype.mem_piFinset]

private def combinatoricsGraphDef_500 (U : ℕ) (w v : ι → ℤ) : ι → ℤ := fun i => (v i + w i) % U

omit [Fintype ι] in
private theorem combinatorics_graph_eq_lem_1840 (U : ℕ) (w v : ι → ℤ) :
    combinatoricsGraphDef_500 U w v = v + w - (U : ℤ) • fun i => (v i + w i) / U := by
  funext i
  simp [combinatoricsGraphDef_500, Int.emod_def]

private theorem combinatorics_graph_mem_lem_112 (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) {w v : ι → ℤ}
    (hw : w ∈ Λ) (core_arithmetic_eq_lem_15176 : v ∈ IsCombinatoricsGraphIffPred20 Λ U) : combinatoricsGraphDef_500 U w v ∈ IsCombinatoricsGraphIffPred20 Λ U := by
  rw [combinatorics_graph_iff_lem_56] at core_arithmetic_eq_lem_15176 ⊢
  have hU' : (0 : ℤ) < U := by exact_mod_cast hU
  refine ⟨fun i => ⟨Int.emod_nonneg _ hU'.ne', Int.emod_lt_of_pos _ hU'⟩, ?_⟩
  rw [combinatorics_graph_eq_lem_1840]
  exact Λ.sub_mem (Λ.add_mem core_arithmetic_eq_lem_15176.2 hw) (hΛ _)

private theorem core_arithmetic_eq_lem_15922 {w w' v : ι → ℤ} (h : w + w' = 0) (core_arithmetic_eq_lem_15176 : v ∈ IsCombinatoricsGraphIffPred20 Λ U) :
    combinatoricsGraphDef_500 U w' (combinatoricsGraphDef_500 U w v) = v := by
  rw [combinatorics_graph_iff_lem_56] at core_arithmetic_eq_lem_15176
  funext i
  have hi : w i + w' i = 0 := congrFun h i
  simp only [combinatoricsGraphDef_500]
  rw [Int.emod_add_emod, add_assoc, hi, add_zero, Int.emod_eq_of_lt (core_arithmetic_eq_lem_15176.1 i).1 (core_arithmetic_eq_lem_15176.1 i).2]

private noncomputable def combinatoricsGraphDef_548 (U : ℕ) (n : ℤ) : ℂ := exp (2 * π * I * n / U)

private theorem combinatorics_graph_ne_zero_lem_390 (U : ℕ) (a b : ℤ) : combinatoricsGraphDef_548 U (a + b) = combinatoricsGraphDef_548 U a * combinatoricsGraphDef_548 U b := by
  simp only [combinatoricsGraphDef_548, ← exp_add]
  congr 1
  push_cast
  ring

private theorem combinatorics_graph_ne_zero_lem_16 (hU : U ≠ 0) (a q : ℤ) : combinatoricsGraphDef_548 U (a - U * q) = combinatoricsGraphDef_548 U a := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  have h : 2 * π * I * ((a - U * q : ℤ) : ℂ) / U
      = 2 * π * I * a / U + ((-q : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
    ring
  rw [combinatoricsGraphDef_548, h, exp_add, exp_int_mul_two_pi_mul_I, mul_one, combinatoricsGraphDef_548]

private theorem combinatorics_graph_ne_zero_lem_460 (hU : U ≠ 0) {m : ℤ} (h : combinatoricsGraphDef_548 U m = 1) : (U : ℤ) ∣ m := by
  have hU' : (U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hU
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h
  rw [div_eq_iff hU'] at hn
  have h2 : (2 * π * I) * ((m : ℂ) - n * U) = 0 := by linear_combination hn
  have h3 : (m : ℂ) = n * U := by
    linear_combination (mul_eq_zero.mp h2).resolve_left two_pi_I_ne_zero
  exact ⟨n, by rw [mul_comm]; exact_mod_cast h3⟩

private theorem sum_eq_zero_lem_180 (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (μ w : ι → ℤ) (hw : w ∈ Λ) (h_step_hyp_60608 : ¬ (U : ℤ) ∣ ∑ i, μ i * w i) :
    ∑ v ∈ IsCombinatoricsGraphIffPred20 Λ U, combinatoricsGraphDef_548 U (∑ i, μ i * v i) = 0 := by
  set S := ∑ v ∈ IsCombinatoricsGraphIffPred20 Λ U, combinatoricsGraphDef_548 U (∑ i, μ i * v i) with hS
  have h1 : ∑ v ∈ IsCombinatoricsGraphIffPred20 Λ U, combinatoricsGraphDef_548 U (∑ i, μ i * combinatoricsGraphDef_500 U w v i) = S :=
    sum_nbij' (combinatoricsGraphDef_500 U w) (combinatoricsGraphDef_500 U (-w)) (fun _ core_arithmetic_eq_lem_15176 => combinatorics_graph_mem_lem_112 hU hΛ hw core_arithmetic_eq_lem_15176)
      (fun _ core_arithmetic_eq_lem_15176 => combinatorics_graph_mem_lem_112 hU hΛ (neg_mem hw) core_arithmetic_eq_lem_15176)
      (fun _ core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15922 (by simp) core_arithmetic_eq_lem_15176) (fun _ core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15922 (by simp) core_arithmetic_eq_lem_15176)
      (fun _ _ => rfl)
  have hshift : S = combinatoricsGraphDef_548 U (∑ i, μ i * w i) * S := by
    conv_lhs => rw [← h1]
    rw [hS, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have e : ∑ i, μ i * combinatoricsGraphDef_500 U w v i
        = (∑ i, μ i * v i + ∑ i, μ i * w i) - U * ∑ i, μ i * ((v i + w i) / U) := by
      rw [combinatorics_graph_eq_lem_1840, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e, combinatorics_graph_ne_zero_lem_16 hU.ne', combinatorics_graph_ne_zero_lem_390, mul_comm]
  by_contra hS0
  exact h_step_hyp_60608 (combinatorics_graph_ne_zero_lem_460 hU.ne' ((mul_eq_right₀ hS0).mp hshift.symm))

private noncomputable def convexMeasureDef_888 (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) : ℂ :=
  exp (↑(2 * π * ((v i : ℝ) / U - c i)) * I)

private theorem sum_prod_eq_lem_46 (U : ℕ) (c : ι → ℝ) (v μ : ι → ℤ) :
    ∏ i, convexMeasureDef_888 U c v i ^ μ i
      = combinatoricsGraphDef_548 U (∑ i, μ i * v i) * exp (-(2 * π * I * ∑ i, (μ i : ℂ) * c i)) := by
  simp only [convexMeasureDef_888, ← exp_int_mul, ← exp_sum, combinatoricsGraphDef_548, ← exp_add]
  congr 1
  push_cast
  simp only [mul_sum, sum_div, ← sum_neg_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem card_sum_eq_zero_of_abs_lem {α : Type} (hU : 0 < U)
    (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (h_sum_hyp_218 : IsAbsSumEqZeroPred2 Λ U B) (c : ι → ℝ)
    (T : ι → Finset α) (a : ι → α → ℂ) (d : α → ℤ) (hd : ∀ i, ∀ p ∈ T i, |d p| ≤ B) :
    ∑ v ∈ IsCombinatoricsGraphIffPred20 Λ U, ∏ i, ∑ p ∈ T i, a i p * convexMeasureDef_888 U c v i ^ d p
      = #(IsCombinatoricsGraphIffPred20 Λ U) * ∏ i, ∑ p ∈ T i, if d p = 0 then a i p else 0 := by
  classical
  simp_rw [prod_univ_sum, prod_mul_distrib]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [← mul_sum, prod_ite_zero, mul_comm]
  have hx' : ∀ i, |d (x i)| ≤ B := fun i => hd i _ (Fintype.mem_piFinset.mp hx i)
  by_cases h : ∀ i ∈ univ, d (x i) = 0
  · simp [h]
  · obtain ⟨w, hw, hnd⟩ : ∃ w ∈ Λ, ¬ (U : ℤ) ∣ ∑ i, d (x i) * w i := by
      by_contra hcon
      push Not at hcon
      exact h fun i _ => congrFun (h_sum_hyp_218 _ hx' hcon) i
    simp only [h, ↓reduceIte, mul_zero, sum_prod_eq_lem_46, ← sum_mul,
      sum_eq_zero_lem_180 hU hΛ _ w hw hnd, zero_mul]

omit [Fintype ι] in
private theorem combinatorics_graph_eq_lem_6314 (U : ℕ) (c : ι → ℝ) (v : ι → ℤ) (i : ι) :
    (starRingEnd ℂ) (convexMeasureDef_888 U c v i) = (convexMeasureDef_888 U c v i)⁻¹ := by
  rw [convexMeasureDef_888, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, exp_neg]

private def IsAbsLePred144 (p : ℕ × ℕ) : ℤ := p.1 - p.2

private theorem sum_mem_lem_1066 {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0) (B : ℕ) :
    (normSq (∑ k ∈ range B, w ^ k) : ℂ) = ∑ p ∈ range B ×ˢ range B, w ^ IsAbsLePred144 p := by
  rw [← mul_conj, map_sum, sum_mul_sum, sum_product]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [map_pow, hw, IsAbsLePred144, zpow_sub₀ hw0, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

private def combinatoricsGraphDef_532 (B : ℕ) : Finset (ℕ × ℕ) := {(0, 0), (B, 0), (0, B)}

private def IsAbsLePred166 (p : ℕ × ℕ) : ℂ := if p = (0, 0) then 2 else -1

private theorem abs_sum_ne_zero_lem_18 {p : ℕ × ℕ} (hp : p ∈ range B ×ˢ range B ∨ p ∈ combinatoricsGraphDef_532 B) :
    |IsAbsLePred144 p| ≤ B := by
  simp only [combinatoricsGraphDef_532, mem_product, mem_range, mem_insert, mem_singleton] at hp
  rcases hp with hp | rfl | rfl | rfl <;> simp only [IsAbsLePred144] <;> rw [abs_le] <;> omega

private theorem sum_mem_lem_194 {w : ℂ} (hw : (starRingEnd ℂ) w = w⁻¹) (hw0 : w ≠ 0)
    (hB : 0 < B) : ((normSq (∑ k ∈ range B, w ^ k) * normSq (1 - w) : ℝ) : ℂ)
      = ∑ p ∈ combinatoricsGraphDef_532 B, IsAbsLePred166 p * w ^ IsAbsLePred144 p := by
  have h1 : (∑ k ∈ range B, w ^ k) * (1 - w) = 1 - w ^ B := by
    linear_combination -geom_sum_mul w B
  have h2 : w ^ B * w⁻¹ ^ B = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw0, one_pow]
  rw [← normSq_mul, h1, ← mul_conj, map_sub, map_one, map_pow, hw, combinatoricsGraphDef_532,
    sum_insert (by simp [hB.ne]), sum_insert (by simp [hB.ne, hB.ne']), sum_singleton]
  simp only [IsAbsLePred166, IsAbsLePred144, Nat.cast_zero, sub_zero, zero_sub, zpow_neg, zpow_natCast]
  simp [hB.ne']
  linear_combination h2

private theorem sum_eq_zero_lem_168 (B : ℕ) :
    (∑ p ∈ range B ×ˢ range B, if IsAbsLePred144 p = 0 then (1 : ℂ) else 0) = B := by
  rw [sum_product, sum_congr rfl (g := fun _ => (1 : ℂ))] <;> simp_all [IsAbsLePred144, sub_eq_zero]

private theorem sum_eq_zero_lem_16 (hB : 0 < B) :
    (∑ p ∈ combinatoricsGraphDef_532 B, if IsAbsLePred144 p = 0 then IsAbsLePred166 p else 0) = 2 := by
  rw [combinatoricsGraphDef_532, sum_insert (by simp [hB.ne]), sum_insert (by simp [hB.ne, hB.ne']), sum_singleton]
  simp [IsAbsLePred166, IsAbsLePred144, hB.ne']

private noncomputable def kernel (U B : ℕ) (c : ι → ℝ) (v : ι → ℤ) : ℝ :=
  ∏ i, normSq (∑ k ∈ range B, convexMeasureDef_888 U c v i ^ k)

private theorem card_sum_prod_mem_lem (hU : 0 < U) (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ)
    (h_sum_hyp_218 : IsAbsSumEqZeroPred2 Λ U B) (c : ι → ℝ) :
    ∑ v ∈ IsCombinatoricsGraphIffPred20 Λ U, kernel U B c v = #(IsCombinatoricsGraphIffPred20 Λ U) * (B : ℝ) ^ Fintype.card ι := by
  have h := card_sum_eq_zero_of_abs_lem hU hΛ h_sum_hyp_218 c (fun _ => range B ×ˢ range B)
    (fun _ _ => (1 : ℂ)) IsAbsLePred144 (fun _ _ hp => abs_sum_ne_zero_lem_18 (.inl hp))
  simp only [one_mul, sum_eq_zero_lem_168, prod_const, card_univ] at h
  apply ofReal_injective
  push_cast [kernel]
  simp_rw [sum_mem_lem_1066 (combinatorics_graph_eq_lem_6314 U c _ _) (exp_ne_zero _)]
  exact h

private theorem card_sum_prod_mem_lem_2 (hU : 0 < U) (hB : 0 < B)
    (hΛ : ∀ w : ι → ℤ, (U : ℤ) • w ∈ Λ) (h_sum_hyp_218 : IsAbsSumEqZeroPred2 Λ U B) (c : ι → ℝ) (j : ι) :
    B * ∑ v ∈ IsCombinatoricsGraphIffPred20 Λ U, kernel U B c v * normSq (1 - convexMeasureDef_888 U c v j)
      = 2 * #(IsCombinatoricsGraphIffPred20 Λ U) * (B : ℝ) ^ Fintype.card ι := by
  classical
  let T : ι → Finset (ℕ × ℕ) := fun i => if i = j then combinatoricsGraphDef_532 B else range B ×ˢ range B
  let a : ι → ℕ × ℕ → ℂ := fun i p => if i = j then IsAbsLePred166 p else 1
  have h := card_sum_eq_zero_of_abs_lem hU hΛ h_sum_hyp_218 c T a IsAbsLePred144 fun i p hp => by
    by_cases hij : i = j <;> simp only [T, hij, ↓reduceIte] at hp
    exacts [abs_sum_ne_zero_lem_18 (.inr hp), abs_sum_ne_zero_lem_18 (.inl hp)]
  have h_abs_hyp_36 : ∀ v, ((kernel U B c v * normSq (1 - convexMeasureDef_888 U c v j) : ℝ) : ℂ)
      = ∏ i, ∑ p ∈ T i, a i p * convexMeasureDef_888 U c v i ^ IsAbsLePred144 p := by
    intro v
    rw [kernel, ← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
      mul_right_comm]
    push_cast
    rw [← ofReal_mul, sum_mem_lem_194 (combinatorics_graph_eq_lem_6314 U c _ _) (exp_ne_zero _) hB]
    congr 1
    · simp [T, a]
    · refine prod_congr rfl fun i hi => ?_
      simp [T, a, ne_of_mem_erase hi, sum_mem_lem_1066 (combinatorics_graph_eq_lem_6314 U c _ _) (exp_ne_zero _)]
  have hconst : ∀ i, (∑ p ∈ T i, if IsAbsLePred144 p = 0 then a i p else 0)
      = if i = j then 2 else (B : ℂ) := by
    intro i
    by_cases hij : i = j
    · simp [T, a, hij, sum_eq_zero_lem_16 hB]
    · simpa [T, a, hij] using sum_eq_zero_lem_168 B
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.mpr (Fintype.card_pos_iff.mpr ⟨j⟩)
  apply ofReal_injective
  rw [ofReal_mul, ofReal_sum]
  simp_rw [h_abs_hyp_36]
  rw [h, prod_congr rfl fun i _ => hconst i, ← mul_prod_erase univ _ (mem_univ j), ite_eq_left rfl,
    prod_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi), prod_const, card_erase_of_mem
    (mem_univ j), card_univ, hm, Nat.add_sub_cancel]
  push_cast
  ring

private theorem norm_abs_le_lem_64 (t : ℝ) :
    4 * |t - round t| ≤ ‖1 - exp (↑(2 * π * t) * I)‖ := by
  have e : (↑(2 * π * t) * I : ℂ)
      = I * ↑(2 * π * (t - round t)) + (round t : ℤ) * (2 * π * I) := by
    push_cast
    ring
  have h2 : 2 * π * (t - round t) / 2 = π * (t - round t) := by ring
  have hπ : |π * (t - round t)| = π * |t - round t| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have h_mem_hyp_3698 := Real.mul_abs_le_abs_sin (x := π * (t - round t))
    (by rw [hπ]; nlinarith [Real.pi_pos, abs_sub_round t])
  rw [hπ, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at h_mem_hyp_3698
  rw [e, exp_add, exp_int_mul_two_pi_mul_I, mul_one, norm_sub_rev, norm_exp_I_mul_ofReal_sub_one,
    h2, Real.norm_eq_abs, abs_mul, abs_two]
  linarith

private theorem combinatorics_graph_exists_of_sum_lem_6 {β : Type} (s : Finset β) (P f : β → ℝ) (t : ℝ)
    (hP : ∀ v ∈ s, 0 ≤ P v) (hpos : 0 < ∑ v ∈ s, P v)
    (h : ∑ v ∈ s, P v * f v ≤ t * ∑ v ∈ s, P v) : ∃ v ∈ s, f v ≤ t := by
  by_contra! hcon
  obtain ⟨v₀, hv₀, hP₀⟩ := exists_lt_of_sum_lt (s := s) (f := fun _ => (0 : ℝ))
    (g := P) (by simpa using hpos)
  have := sum_lt_sum (fun v core_arithmetic_eq_lem_15176 => mul_le_mul_of_nonneg_left (hcon v core_arithmetic_eq_lem_15176).le (hP v core_arithmetic_eq_lem_15176))
    ⟨v₀, hv₀, mul_lt_mul_of_pos_left (hcon v₀ hv₀) hP₀⟩
  rw [← sum_mul, mul_comm] at this
  linarith

theorem card_lt_lem_22 : CardAbsStruct4 := by
  intro ι _ Λ U B hU hB hΛ h_sum_hyp_218 c
  classical
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hN : 0 < #(IsCombinatoricsGraphIffPred20 Λ U) := card_pos.mpr ⟨0, by simp [combinatorics_graph_iff_lem_56, hU, zero_mem]⟩
  have hK := card_sum_prod_mem_lem hU hΛ h_sum_hyp_218 c
  have hswap : ∑ v ∈ IsCombinatoricsGraphIffPred20 Λ U, kernel U B c v * ∑ j, normSq (1 - convexMeasureDef_888 U c v j)
      = ∑ j, ∑ v ∈ IsCombinatoricsGraphIffPred20 Λ U, kernel U B c v * normSq (1 - convexMeasureDef_888 U c v j) := by
    simp_rw [mul_sum]
    exact sum_comm
  obtain ⟨v, core_arithmetic_eq_lem_15176, hle⟩ := combinatorics_graph_exists_of_sum_lem_6 (IsCombinatoricsGraphIffPred20 Λ U) (kernel U B c)
    (fun v => ∑ j, normSq (1 - convexMeasureDef_888 U c v j)) (2 * Fintype.card ι / B)
    (fun v _ => prod_nonneg fun i _ => normSq_nonneg _) (by rw [hK]; positivity) <| by
      rw [hK, div_mul_eq_mul_div, le_div_iff₀ hB', mul_comm, hswap, mul_sum]
      simp only [card_sum_prod_mem_lem_2 hU hB hΛ h_sum_hyp_218 c, sum_const, card_univ, nsmul_eq_mul]
      linarith
  rw [combinatorics_graph_iff_lem_56] at core_arithmetic_eq_lem_15176
  refine ⟨v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i), Λ.sub_mem core_arithmetic_eq_lem_15176.2 (hΛ _), fun i => ?_⟩
  set s := (v i : ℝ) / U - c i - round ((v i : ℝ) / U - c i)
  have h_norm_lt_hyp_22 : 16 * s ^ 2 ≤ 2 * Fintype.card ι / B := by
    have h4 := norm_abs_le_lem_64 ((v i : ℝ) / U - c i)
    have hi := single_le_sum (fun j _ => normSq_nonneg (1 - convexMeasureDef_888 U c v j)) (mem_univ i)
    rw [convexMeasureDef_888, normSq_eq_norm_sq] at hi
    nlinarith [abs_nonneg s, sq_abs s]
  have habs : |2 * s| ≤ √(Fintype.card ι / B) := by
    apply Real.abs_le_sqrt
    rw [le_div_iff₀ hB'] at h_norm_lt_hyp_22 ⊢
    nlinarith
  have hU' : (0 : ℝ) < U := by exact_mod_cast hU
  calc |((v - (U : ℤ) • fun i => round ((v i : ℝ) / U - c i)) i : ℝ) - U * c i|
      = U * |s| := by
        rw [← abs_of_pos hU', ← abs_mul, abs_of_pos hU']
        congr 1
        simp only [s, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        ring
    _ ≤ U * (√(Fintype.card ι / B) / 2) := by
        rw [abs_mul, abs_two] at habs
        gcongr
        linarith

end ExplicitBounds
