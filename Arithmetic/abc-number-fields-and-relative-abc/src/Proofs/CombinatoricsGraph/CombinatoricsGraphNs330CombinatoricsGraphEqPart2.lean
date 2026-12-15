import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CombinatoricsGraphNs330
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42

section ConvexMeasureNs2124
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} (S : ConvexMeasureNs412 d n)

theorem combinatorics_graph_eq_of_prime_lem_84 {m m' : ℝ} {q q' : Nat.Primes → Prop} (h : S.ConvexMeasureNs2124 m q) (h' : S.ConvexMeasureNs2124 m' q') :
    S.ConvexMeasureNs2124 (m + m') fun P => q P ∧ q' P := by
  obtain ⟨B, hB, hq⟩ := h
  obtain ⟨B', hB', hq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP hn => ⟨hq P hP fun hb => hn (Finset.mem_union_left _ hb),
    hq' P hP fun hb => hn (Finset.mem_union_right _ hb)⟩⟩
  have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
    exact_mod_cast Finset.card_union_le B B'
  linarith

theorem combinatorics_graph_exists_of_prime_card_lem {m : ℝ} {q : Nat.Primes → Prop} (h : S.ConvexMeasureNs2124 m q) (hlt : m < S.W.card) :
    ∃ P ∈ S.W, q P := by
  obtain ⟨B, hB, hq⟩ := h
  by_contra coeff_ne_zero_of_val_lem
  push_neg at coeff_ne_zero_of_val_lem
  have hsub : S.W ⊆ B := fun P hP => by
    by_contra hn
    exact coeff_ne_zero_of_val_lem P hP (hq P hP hn)
  have hc : (S.W.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hsub
  linarith

end ConvexMeasureNs2124

theorem combinatorics_graph_eq_lem_6352 : IsCoreArithmeticEqPred3008 := by
  intro _ _ h_step_hyp_44922 A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := h_step_hyp_44922 S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP hn E hE => ?_⟩
  have hU : MatrixLinearNs1134 (fun ω α => E α ω) := hE.1
  have t := hT P hP hn E hE
  simp only at t
  show dist (A.primeDef_126 P (y ⊞₂ y')) (S.ζ P E (a + b)) ≤ _
  rw [(S.convex_measure_prop_lem_1608 P hP).add E a b hU]
  exact t

theorem combinatorics_graph_eq_lem_714 : IsCoreArithmeticEqPred2770 := by
  intro _ _ val_fld_5042 A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := combinatorics_graph_exists_of_prime_card_lem S (combinatorics_graph_eq_of_prime_lem_84 S h hF) hlt
  have hd : dist (A.primeDef_126 P y) (S.ζ P E a) ≤ e := hT E hE
  have hU : MatrixLinearNs1134 (fun ω α => E α ω) := hE.1
  obtain ⟨-, hn, -⟩ := val_fld_5042 S P E a a hP hU
  have hm : (S.ζ P E a).integrable_integral_eq_of_tendsto_lem = 0 := (S.convex_measure_prop_lem_1608 P hP).mean E a hU
  have key : ∀ x z : (A.res P).M.F, |norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  refine ⟨?_, ?_, ?_⟩
  · rw [← MatrixLinearNs110.convex_measure_eq_lem_3584 P y, ← hn]
    exact (key _ _).trans hd
  · have hc : A.primeDef_126 P y.matrix_linear_eq_lem_3254 = (A.primeDef_126 P y).matrix_linear_eq_lem_3254 := by
      rw [show y.matrix_linear_eq_lem_3254 = y.convex_measure_eq_lem_126 (-y.integrable_integral_eq_of_tendsto_lem) from rfl, MatrixLinearNs110.convex_measure_eq_lem_7690, ← MatrixLinearNs110.convex_measure_eq_lem_1674 P y]
      rfl
    have hz : (S.ζ P E a).matrix_linear_eq_lem_3254 = S.ζ P E a := by
      rw [show (S.ζ P E a).matrix_linear_eq_lem_3254 = (S.ζ P E a).convex_measure_eq_lem_126 (-(S.ζ P E a).integrable_integral_eq_of_tendsto_lem) from rfl, hm, neg_zero]
      simp
    rw [← MatrixLinearNs110.convex_measure_eq_lem_3584 P y.matrix_linear_eq_lem_3254, hc, ← hn, ← hz]
    exact (key _ _).trans ((FilteredRingGrading.abs_le_lem_1176 (L := (A.res P).M.Sub Unit)
        (A.res P).mass _ _).trans hd)
  · have t := FilteredRingGrading.abs_le_lem_2170 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.primeDef_126 P y)
        (S.ζ P E a)
    rw [MatrixLinearNs110.convex_measure_eq_lem_1674, hm, sub_zero] at t
    exact t.trans hd

theorem combinatorics_graph_eq_lem_5182 : IsCoreArithmeticEqPred1340 := by
  intro _ _ h_le_hyp_5486 val_fld_5042 _ A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, ⟨⟨h1, h2⟩, E, hE⟩, hX⟩ :=
    combinatorics_graph_exists_of_prime_card_lem S (combinatorics_graph_eq_of_prime_lem_84 S (combinatorics_graph_eq_of_prime_lem_84 S (combinatorics_graph_eq_of_prime_lem_84 S h h') hF) (h_le_hyp_5486 S y y' hy hy')) hlt
  obtain ⟨-, -, hd, hip⟩ := hX
  have d1 : dist (A.primeDef_126 P y) (S.ζ P E a) ≤ e := h1 E hE
  have d2 : dist (A.primeDef_126 P y') (S.ζ P E b) ≤ e' := h2 E hE
  have hU : MatrixLinearNs1134 (fun ω α => E α ω) := hE.1
  obtain ⟨hdist, -, val_fld_1074⟩ := val_fld_5042 S P E a b hP hU
  obtain ⟨-, hnb, -⟩ := val_fld_5042 S P E b a hP hU
  have IsSumZmodLePred8 : dist (A.primeDef_126 P y) (A.primeDef_126 P y') ≤ dist y y' := by
    simpa using (MatrixLinearNs110.convex_measure_le_lem_2554 (A := A) P).dist_le_mul y y'
  have h_eq_hyp_6284 := MatrixLinearNs110.convex_measure_le_lem_922 (A := A) P y y'
  constructor
  · rw [← hdist]
    have q := dist_dist_dist_le (A.primeDef_126 P y) (A.primeDef_126 P y') (S.ζ P E a) (S.ζ P E b)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · rw [← val_fld_1074]
    have core_arithmetic_le_lem_4728 := abs_le_lem_896 (A.primeDef_126 P y) (A.primeDef_126 P y') (S.ζ P E b)
    have core_arithmetic_le_lem_2850 := abs_le_lem_896 (S.ζ P E b) (A.primeDef_126 P y) (S.ζ P E a)
    rw [convex_measure_eq_lem_500 (S.ζ P E b) (A.primeDef_126 P y), convex_measure_eq_lem_500 (S.ζ P E b) (S.ζ P E a), hnb] at core_arithmetic_le_lem_2850
    rw [MatrixLinearNs110.convex_measure_eq_lem_3584] at core_arithmetic_le_lem_4728
    have hg : 0 ≤ tac_step_4 S b 0 := Real.sqrt_nonneg _
    have m1 : norm_integral_eq_of_measurable_lem y * dist (A.primeDef_126 P y') (S.ζ P E b) ≤ e' * norm_integral_eq_of_measurable_lem y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (convex_measure_eq_zero_lem_728 _)
    have log_sum_prod_exists_lem : tac_step_4 S b 0 * dist (A.primeDef_126 P y) (S.ζ P E a) ≤ e * tac_step_4 S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have mvpolyPolyDef_950 := abs_le.1 core_arithmetic_le_lem_4728
    have core_arithmetic_eq_lem_9840 := abs_le.1 core_arithmetic_le_lem_2850
    rw [abs_le]
    constructor <;> linarith [mvpolyPolyDef_950.1, mvpolyPolyDef_950.2, core_arithmetic_eq_lem_9840.1, core_arithmetic_eq_lem_9840.2]

end Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CombinatoricsGraphNs330
