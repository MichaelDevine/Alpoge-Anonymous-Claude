import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEq
import Proofs.ConvexMeasure.HeightsCoreArithmeticNePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 CoreArithmeticNs176

namespace CoreArithmeticNs2532
section Weights
variable {n : ℕ} (j : Fin n)
theorem sum_le_lem_1164 (l : ℕ) : core_arithmetic_eq_of_matrix_lem_476 (fun i => wittSubspaceDef_758 j (false, i)) l = if l ≤ j then 1 else 0 := by
  rw [core_arithmetic_eq_of_matrix_lem_476, Finset.sum_eq_single j (fun i _ h => by simp [wittSubspaceDef_758, h]) (by simp)]
  simp [wittSubspaceDef_758]
theorem core_arithmetic_lt_of_sum_lem_8 {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = j then f i else 0) = if 0 < (j : ℕ) then f (j - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n) (fun i _ hi => if_neg fun e => hi (Fin.ext (by simp; omega))) (by simp),
      if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
theorem core_arithmetic_le_lem_618 (l : ℕ) : core_arithmetic_eq_of_matrix_lem_476 (fun i => wittSubspaceDef_758 j (true, i)) l = if l + 1 ≤ j then 1 else 0 := by
  rw [core_arithmetic_eq_of_matrix_lem_476, Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 = j then (if l ≤ (i : ℕ) then 1 else 0) else 0)
    fun i _ => by simp only [wittSubspaceDef_758, if_true]; split_ifs <;> rfl, core_arithmetic_lt_of_sum_lem_8 j fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
theorem abs_lt_lem_508 : IsConvexMeasureLePred8 (fun i => wittSubspaceDef_758 j (false, i)) fun i => wittSubspaceDef_758 j (true, i) := fun l => by
  simp only [sum_le_lem_1164, core_arithmetic_le_lem_618]
  refine ⟨?_, ?_, le_rfl⟩ <;> split_ifs <;> first | omega | simp
theorem card_lt_lem_30 (κ : ℝ) :
    Heights.mass_2 n κ (fun i => wittSubspaceDef_758 j (false, i)) - Heights.mass_2 n κ (fun i => wittSubspaceDef_758 j (true, i)) = κ := by
  rw [Heights.mass_2, Heights.mass_2, Finset.sum_eq_single j (fun i _ h => by simp [wittSubspaceDef_758, h]) (by simp),
    Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 = j then (((i : ℕ) : ℝ) + 1) * κ else 0)
      fun i _ => by simp only [wittSubspaceDef_758, if_true]; split_ifs <;> simp, core_arithmetic_lt_of_sum_lem_8 j fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp [wittSubspaceDef_758]
    ring
  · simp [wittSubspaceDef_758, Nat.eq_zero_of_not_pos h]
theorem sum_le_lem_820 {A : ConvexMeasureReductionNs} (S : CoreArithmeticNs106 A n) :
    S.κ ≤ tac_step_4 S (wittSubspaceDef_758 j) 0 ^ 2 ∧ tac_step_4 S (wittSubspaceDef_758 j) 0 ^ 2 ≤ n * S.κ * (∑ q, (wittSubspaceDef_758 j q : ℝ)) ^ 2 := by
  have linear_recurrence_eq_lem_476 := S.prop_fld_2326
  have matrixLinearDef_936 : ∀ x y, 0 ≤ matrixMatrixDef_4 Bool n S.κ x y := fun x y => by unfold matrixMatrixDef_4; split_ifs <;> positivity
  have g1 : ∀ x y, matrixMatrixDef_4 Bool n S.κ x y ≤ n * S.κ := fun x y => by
    unfold matrixMatrixDef_4
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ linear_recurrence_eq_lem_476
      exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by have := x.2.2; omega)
    · positivity
  have t0 : ∀ x y, 0 ≤ (wittSubspaceDef_758 j x : ℝ) * matrixMatrixDef_4 Bool n S.κ x y * wittSubspaceDef_758 j y := fun x y =>
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (matrixLinearDef_936 x y)) (NNReal.coe_nonneg _)
  simp only [tac_step_4, polynomialRingsDef_1168, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => t0 x y)]
  constructor
  · refine le_trans ?_ ((Finset.single_le_sum (fun y _ => t0 (false, j) y) (Finset.mem_univ (false, j))).trans
      (Finset.single_le_sum (f := fun x => ∑ y, (wittSubspaceDef_758 j x : ℝ) * matrixMatrixDef_4 Bool n S.κ x y * wittSubspaceDef_758 j y)
        (fun x _ => Finset.sum_nonneg fun y _ => t0 x y) (Finset.mem_univ (false, j))))
    simp only [wittSubspaceDef_758, matrixMatrixDef_4, Bool.false_eq_true, if_false, if_true, NNReal.coe_one, one_mul, mul_one, min_self]
    exact le_mul_of_one_le_left linear_recurrence_eq_lem_476 (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (g1 x y) (mul_nonneg (wittSubspaceDef_758 j x).coe_nonneg (wittSubspaceDef_758 j y).coe_nonneg)
    linarith
end Weights

def CombinatoricsGraphNs350 {R 𝒜 : Type} [CommRing R] (w : 𝒜 → R) (s : R) : Bool → 𝒜 ⊕ 𝒜 → R :=
  fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => s * w l)
def shift {𝒜 : Type} (N : ℤ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 ⊕ 𝒜 → ℤ := Sum.elim (fun α => N * v (.inr α)) 0
def tendstoCardNcardDef {K : ℕ} (v : Fin (K + 2)) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 2⁻¹

theorem core_arithmetic_eq_lem_20326 {R 𝒜 : Type} [CommRing R] [Fintype 𝒜] (w : 𝒜 → R) (N : ℤ) :
    IsCoreArithmeticPropPred62 (fun v => v + shift N v) (CombinatoricsGraphNs350 w 0) (CombinatoricsGraphNs350 w N) := by
  refine ⟨⟨fun v v' => funext fun x => ?_, fun v => ⟨v + shift (-N) v, funext fun x => ?_⟩⟩, fun b v => ?_⟩
  · cases x <;> simp [shift]
    ring
  · cases x <;> simp [shift]
  · cases b <;> simp [sum_eq_lem_32, CombinatoricsGraphNs350, shift, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib, mul_left_comm, mul_assoc]
theorem matrix_eq_lem_558 {A : ConvexMeasureReductionNs} {𝒜 : Type} (P : A.CoreArithmeticInjNs2) (w : 𝒜 → A.CoreArithmeticNs16) (s : A.CoreArithmeticNs16) :
    (Matrix.of fun α l => P.2 (CombinatoricsGraphNs350 w s α l)) =
      matrixMatrixDef_234 (fun _ : Unit => false) (fun _ => true) (P.2 s) (Matrix.of fun α l => P.2 (CombinatoricsGraphNs350 w 0 α l)) := by
  ext b l : 1
  cases b <;> cases l <;> simp [CombinatoricsGraphNs350, matrixMatrixDef_234]
theorem sum_lt_lem_108 {K : ℕ} (a b : ℝ) : ∑ v : Fin (K + 2), (if (v : ℕ) < 2 then a else b) = 2 * a + K * b := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => if_neg (by simp)]
  simp
  ring
theorem core_arithmetic_eq_of_sum_lem_70 (K : ℕ) : ∑ v : Fin (K + 2), (tendstoCardNcardDef v : ℝ) = 2 + K / 2 := by
  rw [Finset.sum_congr rfl (g := fun v : Fin (K + 2) => if (v : ℕ) < 2 then (1 : ℝ) else 2⁻¹)
    fun v _ => by unfold tendstoCardNcardDef; split_ifs <;> simp, sum_lt_lem_108]
  ring
theorem sum_le_lem_434 (det_eq_lem_278 : CoreArithmeticStruct148) {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {K : ℕ} {u y z : Fin (K + 2) → X}
    {r ρ e : ℝ} (abelianHeightsDef_526 : 0 < r) (he : 2 * e ≤ r) (hz : ∀ v, norm_integral_eq_of_measurable_lem (z v) = r) (hy : ∀ v, norm_integral_eq_of_measurable_lem (y v) = ρ)
    (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (tendstoCardNcardDef v • y v) ≤ 2) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e) - K * e ^ 2 ≤ ∑ v, r * (r - dist (u v) (z v)) := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun v : Fin (K + 2) =>
    if (v : ℕ) < 2 then r * (ρ - 2 * e - 2) else r * (ρ / 2 - e ^ 2 / r - 2)) fun v _ => ?_)
  · rw [sum_lt_lem_108]
    field_simp
    ring
  · have det_eq_lem_342 := dist_triangle (u v) (tendstoCardNcardDef v • y v) (z v)
    have hu := hu v
    unfold tendstoCardNcardDef at det_eq_lem_342 hu
    split_ifs at det_eq_lem_342 hu ⊢
    · have : ρ ≤ e + r := hy v ▸ (dist_triangle (y v) (z v) 0).trans (add_le_add (hd v) (hz v).le)
      rw [one_smul] at det_eq_lem_342 hu
      exact mul_le_mul_of_nonneg_left (by linarith [hd v]) abelianHeightsDef_526.le
    · have := det_eq_lem_278 (y v) (z v) r e (hz v) (hd v) abelianHeightsDef_526 he
      rw [hy v] at this
      exact mul_le_mul_of_nonneg_left (by linarith) abelianHeightsDef_526.le
theorem combinatorics_graph_le_lem_3074 {h S k r e G lam κ₁ : ℝ} (h0 : 0 ≤ h) (linear_recurrence_eq_lem_476 : 0 ≤ k) (e0 : 0 ≤ e) (artin_galois_eq_lem_1644 : 0 < lam) (hr : lam / 2 ≤ r)
    (hh : h ≤ k * (r + e)) (hG : (S - h) * r ≤ G) (MatrixLinearNs1222 : 0 ≤ G) (CoreArithmeticNs3954 : G ≤ lam ^ 2 / 2) (hκ : G + e * lam ≤ κ₁) :
    h * (S - h) ≤ k * κ₁ := by
  rcases le_total (S - h) 0 with d | d
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 d).trans (mul_nonneg linear_recurrence_eq_lem_476 (le_trans (by positivity) hκ))
  · have h₁ : S - h ≤ lam := le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hr d]) (half_pos artin_galois_eq_lem_1644)
    have h₂ := mul_le_mul_of_nonneg_left h₁ e0
    calc h * (S - h) ≤ k * (r + e) * (S - h) := mul_le_mul_of_nonneg_right hh d
      _ = k * ((S - h) * r + e * (S - h)) := by ring
      _ ≤ k * κ₁ := mul_le_mul_of_nonneg_left (by linarith) linear_recurrence_eq_lem_476
end CoreArithmeticNs2532

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854
