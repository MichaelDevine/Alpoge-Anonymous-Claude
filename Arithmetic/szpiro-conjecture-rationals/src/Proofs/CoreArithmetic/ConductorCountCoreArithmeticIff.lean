module

public import Proofs.CoreArithmetic.ConductorCountPrimeIffPred20

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782 Finset Real

private def IsCoreArithmeticIffPred10 (m : ℕ) (q : ℤ × ℤ) : ℕ × ℕ :=
  ((q.1 % (m : ℤ)).toNat, (q.2 % (m : ℤ)).toNat)

private theorem core_arithmetic_iff_lem_1060 {m a : ℕ} (ha : a < m) (x : ℤ) :
    (x % (m : ℤ)).toNat = a ↔ x ≡ a [ZMOD m] := by
  have h0 : 0 ≤ x % (m : ℤ) := Int.emod_nonneg x (by omega)
  have ha' : (a : ℤ) < m := by exact_mod_cast ha
  rw [Int.ModEq, Int.emod_eq_of_lt (by positivity : (0 : ℤ) ≤ a) ha']
  omega

private theorem core_arithmetic_mem_lem_700 {m : ℕ} (hm : 0 < m) (q : ℤ × ℤ) :
    IsCoreArithmeticIffPred10 m q ∈ range m ×ˢ range m := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h1 := Int.emod_nonneg q.1 hm'.ne'
  have h2 := Int.emod_lt_of_pos q.1 hm'
  have h3 := Int.emod_nonneg q.2 hm'.ne'
  have h4 := Int.emod_lt_of_pos q.2 hm'
  simp only [IsCoreArithmeticIffPred10, mem_product, mem_range]
  omega

private theorem core_arithmetic_iff_lem_746 {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ range m ×ˢ range m)
    (q : ℤ × ℤ) : IsCoreArithmeticIffPred10 m q = p ↔ q.1 ≡ p.1 [ZMOD m] ∧ q.2 ≡ p.2 [ZMOD m] := by
  rw [mem_product, mem_range, mem_range] at hp
  rw [IsCoreArithmeticIffPred10, Prod.ext_iff, core_arithmetic_iff_lem_1060 hp.1, core_arithmetic_iff_lem_1060 hp.2]

private theorem core_arithmetic_le_lem_2070 {n : ℕ} {X V : ℝ} (hn : 1 ≤ n) (hX : 1 ≤ X) (hV0 : 0 ≤ V)
    (hV : V ≤ n * X) :
    16 * ((X ^ 2) ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * (X ^ 2) ^ (-(1 : ℝ) / 6)) ≤
      48 * n * X ^ ((2 : ℝ) / 3) := by
  have h_step_hyp_61424 : 0 < X := zero_lt_one.trans_le hX
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have deriv_coeff_nat_deg_le_lem_6 : ∀ r : ℝ, (X ^ 2) ^ r = X ^ (2 * r) := fun r => by
    rw [← rpow_natCast, ← rpow_mul h_step_hyp_61424.le]; norm_num
  rw [deriv_coeff_nat_deg_le_lem_6, deriv_coeff_nat_deg_le_lem_6]
  have hXe : 0 ≤ X ^ ((2 : ℝ) / 3) := rpow_nonneg h_step_hyp_61424.le _
  have h1 : X ^ (2 * ((1 : ℝ) / 3)) ≤ n * X ^ ((2 : ℝ) / 3) := by
    rw [show 2 * ((1 : ℝ) / 3) = 2 / 3 by norm_num]
    exact le_mul_of_one_le_left hXe hn1
  have h2 : V ^ ((1 : ℝ) / 2) ≤ n * X ^ ((2 : ℝ) / 3) := by
    calc V ^ ((1 : ℝ) / 2) ≤ (n * X) ^ ((1 : ℝ) / 2) := rpow_le_rpow hV0 hV (by norm_num)
      _ = (n : ℝ) ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) := mul_rpow (by positivity) h_step_hyp_61424.le
      _ ≤ (n : ℝ) ^ (1 : ℝ) * X ^ ((2 : ℝ) / 3) :=
          mul_le_mul (rpow_le_rpow_of_exponent_le hn1 (by norm_num))
            (rpow_le_rpow_of_exponent_le hX (by norm_num)) (rpow_nonneg h_step_hyp_61424.le _) (by positivity)
      _ = n * X ^ ((2 : ℝ) / 3) := by rw [rpow_one]
  have h3 : V * X ^ (2 * (-(1 : ℝ) / 6)) ≤ n * X ^ ((2 : ℝ) / 3) := by
    have hsplit : X ^ ((2 : ℝ) / 3) = X * X ^ (2 * (-(1 : ℝ) / 6)) := by
      rw [← rpow_one_add' h_step_hyp_61424.le (by norm_num)]; norm_num
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hV (rpow_nonneg h_step_hyp_61424.le _)
  linarith

private noncomputable def IsAbsNeZeroPred58 (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  wittSubspaceDef_884 n p.1 p.2 *
    (wittSubspaceDef_256 * (wittSubspaceDef_886 f n p.1 p.2 * X) ^ ((5 : ℝ) / 6) / ((n ^ 6 : ℕ) : ℝ) ^ 2)

private theorem abs_sum_mem_lem (h_card_hyp_132 : NcardAbsStruct2) (hper : IsCoreArithmeticNeZeroPred4)
    (supp_coeff_le_of_mvpoly_poly_lem_80 : IsAbsLePred124) {f : ℕ → ℤ → ℤ → ℕ} (hf : IsWittSubspaceNeZeroPred30 f) {n : ℕ} {X : ℝ}
    (hn : 1 ≤ n) (h_le_hyp_11888 : (n : ℝ) ≤ X) {U : Finset (ℤ × ℤ)}
    (hU : ∀ q ∈ U, wittSubspaceDef_222 q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2)
    (h_step_hyp_2584 : ∀ q : ℤ × ℤ, wittSubspaceDef_222 q.1 q.2 ≠ 0 → ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 →
      ((|wittSubspaceDef_222 q.1 q.2| : ℤ) : ℝ) ≤ n * X → q ∈ U)
    {p : ℕ × ℕ} (hp : p ∈ range (n ^ 6) ×ˢ range (n ^ 6)) :
    |∑ q ∈ U with IsCoreArithmeticIffPred10 (n ^ 6) q = p, IsAbsLePred176 f X n q.1 q.2 - IsAbsNeZeroPred58 f X n p| ≤
      48 * n * X ^ ((2 : ℝ) / 3) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hX : 1 ≤ X := hn1.trans h_le_hyp_11888
  have h_step_hyp_61424 : 0 < X := zero_lt_one.trans_le hX
  have h_step_hyp_13042 : ∀ q ∈ {q ∈ U | IsCoreArithmeticIffPred10 (n ^ 6) q = p},
      wittSubspaceDef_884 n q.1 q.2 = wittSubspaceDef_884 n p.1 p.2 ∧
      (wittSubspaceDef_884 n p.1 p.2 ≠ 0 → wittSubspaceDef_886 f n q.1 q.2 = wittSubspaceDef_886 f n p.1 p.2) := by
    intro q hq
    rw [mem_filter, core_arithmetic_iff_lem_746 hp] at hq
    have h := hper f hf n q.1 q.2 p.1 p.2 (by exact_mod_cast hq.2.1) (by exact_mod_cast hq.2.2)
    exact ⟨h.1, fun hs => h.2 (h.1 ▸ hs)⟩
  rcases eq_or_ne (wittSubspaceDef_884 n p.1 p.2) 0 with hs | hs
  · have witt_subspace_eq_zero_lem_174 : ∑ q ∈ U with IsCoreArithmeticIffPred10 (n ^ 6) q = p, IsAbsLePred176 f X n q.1 q.2 = 0 :=
      sum_eq_zero fun q hq => by simp [IsAbsLePred176, (h_step_hyp_13042 q hq).1, hs]
    rw [witt_subspace_eq_zero_lem_174, IsAbsNeZeroPred58, hs]
    simp only [Int.cast_zero, zero_mul, sub_zero, abs_zero]
    positivity
  set v := wittSubspaceDef_886 f n p.1 p.2
  have core_arithmetic_eq_lem_15176 := (supp_coeff_le_of_mvpoly_poly_lem_80 f n p.1 p.2).2 hn
  set S := {q ∈ U | IsCoreArithmeticIffPred10 (n ^ 6) q = p ∧ ((|wittSubspaceDef_222 q.1 q.2| : ℤ) : ℝ) ≤ v * X}
  have hsum : ∑ q ∈ U with IsCoreArithmeticIffPred10 (n ^ 6) q = p, IsAbsLePred176 f X n q.1 q.2 =
      wittSubspaceDef_884 n p.1 p.2 * (S.card : ℝ) := by
    rw [card_filter, Nat.cast_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun q hq => ?_
    by_cases hqp : IsCoreArithmeticIffPred10 (n ^ 6) q = p
    · have hq' : q ∈ {q ∈ U | IsCoreArithmeticIffPred10 (n ^ 6) q = p} := mem_filter.2 ⟨hq, hqp⟩
      simp only [hqp, true_and, IsAbsLePred176, (h_step_hyp_13042 q hq').1, (h_step_hyp_13042 q hq').2 hs, wittSubspaceDef_934]
      split_ifs <;> simp
    · simp [hqp]
  have hS : ∀ q : ℤ × ℤ, q ∈ S ↔ wittSubspaceDef_222 q.1 q.2 ≠ 0 ∧
      ((|wittSubspaceDef_222 q.1 q.2| : ℤ) : ℝ) ≤ v * X ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 ∧
      q.1 ≡ p.1 [ZMOD (n ^ 6 : ℕ)] ∧ q.2 ≡ p.2 [ZMOD (n ^ 6 : ℕ)] := by
    intro q
    rw [mem_filter, core_arithmetic_iff_lem_746 hp]
    constructor
    · rintro ⟨hq, polynomial_rings_eq_lem_148, hD⟩
      exact ⟨(hU q hq).1, hD, (hU q hq).2, polynomial_rings_eq_lem_148⟩
    · rintro ⟨hD0, hD, hA, polynomial_rings_eq_lem_148⟩
      refine ⟨h_step_hyp_2584 q hD0 hA (hD.trans ?_), polynomial_rings_eq_lem_148, hD⟩
      exact mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_15176.2 h_step_hyp_61424.le
  have h_step_hyp_43244 : v * X ≤ X ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (core_arithmetic_eq_lem_15176.2.trans h_le_hyp_11888) h_step_hyp_61424.le
  have h_step_hyp_51620 := h_card_hyp_132 (v * X) (X ^ 2) (mul_pos core_arithmetic_eq_lem_15176.1 h_step_hyp_61424) h_step_hyp_43244 (one_le_pow₀ hX) (n ^ 6)
    (Nat.one_le_iff_ne_zero.2 (by positivity)) p.1 p.2 S hS
  have hs1 : |(wittSubspaceDef_884 n p.1 p.2 : ℝ)| ≤ 1 := by exact_mod_cast (supp_coeff_le_of_mvpoly_poly_lem_80 f n p.1 p.2).1
  rw [hsum, IsAbsNeZeroPred58, ← mul_sub, abs_mul]
  calc |(wittSubspaceDef_884 n p.1 p.2 : ℝ)| *
        |(S.card : ℝ) - wittSubspaceDef_256 * (v * X) ^ ((5 : ℝ) / 6) / ((n ^ 6 : ℕ) : ℝ) ^ 2|
      ≤ 1 * (16 * ((X ^ 2) ^ ((1 : ℝ) / 3) + (v * X) ^ ((1 : ℝ) / 2) +
          v * X * (X ^ 2) ^ (-(1 : ℝ) / 6))) :=
        mul_le_mul hs1 h_step_hyp_51620 (abs_nonneg _) zero_le_one
    _ ≤ 48 * n * X ^ ((2 : ℝ) / 3) := by
        rw [one_mul]
        exact core_arithmetic_le_lem_2070 hn hX (mul_pos core_arithmetic_eq_lem_15176.1 h_step_hyp_61424).le
          (mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_15176.2 h_step_hyp_61424.le)

theorem core_arithmetic_lt_lem_680 : IsCoreArithmeticEqPred260 := by
  intro h_card_hyp_132 hper supp_coeff_le_of_mvpoly_poly_lem_80 f hf n X hn h_le_hyp_11888 U hU h_step_hyp_2584
  have hm : 0 < n ^ 6 := by positivity
  have h_step_hyp_61424 : 0 ≤ X := (Nat.cast_nonneg n).trans h_le_hyp_11888
  have h_eq_hyp_1326 : wittSubspaceDef_256 * wittSubspaceDef_632 f n * X ^ ((5 : ℝ) / 6) =
      ∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6), IsAbsNeZeroPred58 f X n p := by
    rw [sum_product, wittSubspaceDef_632, sumDef_338]
    simp only [IsAbsNeZeroPred58, mul_sum, sum_mul, sum_div]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [mul_rpow ((supp_coeff_le_of_mvpoly_poly_lem_80 f n a b).2 hn).1.le h_step_hyp_61424]
    ring
  rw [h_eq_hyp_1326, ← sum_fiberwise_of_maps_to (fun q _ => core_arithmetic_mem_lem_700 hm q), ← sum_sub_distrib]
  calc |∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6),
        (∑ q ∈ U with IsCoreArithmeticIffPred10 (n ^ 6) q = p, IsAbsLePred176 f X n q.1 q.2 -
          IsAbsNeZeroPred58 f X n p)|
      ≤ ∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6),
          |∑ q ∈ U with IsCoreArithmeticIffPred10 (n ^ 6) q = p, IsAbsLePred176 f X n q.1 q.2 -
            IsAbsNeZeroPred58 f X n p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ range (n ^ 6) ×ˢ range (n ^ 6), 48 * (n : ℝ) * X ^ ((2 : ℝ) / 3) :=
        sum_le_sum fun p hp => abs_sum_mem_lem h_card_hyp_132 hper supp_coeff_le_of_mvpoly_poly_lem_80 hf hn h_le_hyp_11888 hU h_step_hyp_2584 hp
    _ = 48 * (n : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3) := by
        rw [sum_const, card_product, card_range, nsmul_eq_mul]
        push_cast
        ring

end Corollaries.ConductorCount
