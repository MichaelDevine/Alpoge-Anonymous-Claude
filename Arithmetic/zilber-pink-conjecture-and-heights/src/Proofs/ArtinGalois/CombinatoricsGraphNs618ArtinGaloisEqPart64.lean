module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois678
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart85
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart27
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNePart6
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbsEqZero
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart13
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumMem1366
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618AbsZmodStruct
public import Proofs.ConvexMeasure.ConvexMeasureNs1308DerivNormLePart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {sumDef_204 : κ → ℕ} [∀ α, NeZero (sumDef_204 α)] {matrix_linear_exists_lem_1364 : ℕ} [NeZero matrix_linear_exists_lem_1364]

namespace ArtinGaloisNs2172
variable (D : ArtinGaloisNs2172 w c c₁ k κ sumDef_204 matrix_linear_exists_lem_1364) {X : κ × Fin D.N → towerBound → convexMeasureDef_696 w.D matrix_linear_exists_lem_1364}

theorem artin_galois_eq_lem_10014 (p : CoreArithmeticNs226 L) (i : κ × Fin D.N) : IsConvexMeasureEqPred184 (D.artinGaloisDef_1000 X p i) (X i) := by
  intro o o' h
  simp only [artinGaloisDef_1000, artinGaloisDef_122, artinGaloisDef_352, CombinatoricsGraphNs232.artinGaloisDef_1058, h]

theorem artin_galois_eq_lem_2488 (i : κ × Fin D.N) : IsConvexMeasureEqPred184 (D.artinGaloisDef_860 X i) (X i) := by
  intro o o' h
  simp only [artinGaloisDef_860, artinGaloisDef_122, artinGaloisDef_352, CombinatoricsGraphNs232.artinGaloisDef_1058, h]

theorem artin_galois_eq_lem_2118 (p : CoreArithmeticNs226 L) : IsConvexMeasureEqPred184 (fun o i => D.artinGaloisDef_1000 X p i o) (fun o i => X i o) := by
  intro o o' h
  funext i
  exact D.artin_galois_eq_lem_10014 p i o o' (congrFun h i)

theorem artin_galois_eq_lem_3260 : IsConvexMeasureEqPred184 (fun o i => D.artinGaloisDef_860 X i o) (fun o i => X i o) := by
  intro o o' h
  funext i
  exact D.artin_galois_eq_lem_2488 i o o' (congrFun h i)

theorem artin_galois_eq_lem_6990 (hX : MatrixLinearNs1134 fun o i => X i o) : (∀ i, MatrixLinearNs1134 (X i)) ∧ CombinatoricsGraphNs454 X := convex_measure_iff_lem_316.mp hX

theorem artin_galois_eq_lem_10230 (hX : MatrixLinearNs1134 fun o i => X i o) (p : CoreArithmeticNs226 L) (i : κ × Fin D.N) : Loc (D.artinGaloisDef_1000 X p i) :=
  ((D.artin_galois_eq_lem_6990 hX).1 i).1.convex_measure_eq_lem_7476 (D.artin_galois_eq_lem_10014 p i)

theorem artin_galois_eq_lem_3454 (hX : MatrixLinearNs1134 fun o i => X i o) (p : CoreArithmeticNs226 L) : CombinatoricsGraphNs454 (D.artinGaloisDef_1000 X p) :=
  AnalyticZeroFree.CombinatoricsGraphNs454.combinatorics_graph_prop_lem_496 (D.artin_galois_eq_lem_6990 hX).2 (D.artin_galois_eq_lem_10014 p)

theorem artin_galois_eq_lem_1422 (hX : MatrixLinearNs1134 fun o i => X i o) : Loc fun o i => D.artinGaloisDef_860 X i o :=
  Loc.coreArithmeticDef_34 fun i => ((D.artin_galois_eq_lem_6990 hX).1 i).1.convex_measure_eq_lem_7476 (D.artin_galois_eq_lem_2488 i)

open Classical in
theorem artin_galois_eq_lem_5268 (hX : MatrixLinearNs1134 fun o i => X i o) (p : CoreArithmeticNs226 L) : ConvexMeasureConeNs14 (D.artinGaloisDef_1078 X p) := by
  unfold artinGaloisDef_1078
  split_ifs
  · exact MatrixLinearNs1402.artin_galois_prop_lem_3038 w.toConvexMeasureReductionNs _ _ (D.artin_galois_eq_lem_3454 hX p) (D.artin_galois_eq_lem_10230 hX p)
  · exact (convex_measure_eq_lem_3042 (D.artin_galois_eq_lem_1422 hX)).smul _

open Classical in
theorem artin_galois_eq_lem_4274 (hX : MatrixLinearNs1134 fun o i => X i o) (p : CoreArithmeticNs226 L) : ConvexMeasureConeNs2 (fun o i => X i o) (D.artinGaloisDef_1078 X p) := by
  unfold artinGaloisDef_1078
  split_ifs
  · exact (MatrixLinearNs1402.disjoint_exists_lem_42 w.toConvexMeasureReductionNs _ _ (D.artin_galois_eq_lem_10230 hX p)).mono (D.artin_galois_eq_lem_2118 p)
  · exact PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1308.convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 (D.artin_galois_eq_lem_1422 hX)).mono D.artin_galois_eq_lem_3260) _

open Classical in
theorem artin_galois_eq_zero_lem_746 (hX : MatrixLinearNs1134 fun o i => X i o) (p : CoreArithmeticNs226 L) : CoreArithmeticNs3832 w.toConvexMeasureReductionNs (D.artinGaloisDef_1078 X p) := by
  unfold artinGaloisDef_1078
  split_ifs
  · exact MatrixLinearNs1402.combinatorics_graph_eq_of_zmod_lem_158 w.toConvexMeasureReductionNs _ _ (D.artin_galois_eq_lem_3454 hX p) (D.artin_galois_eq_lem_10230 hX p)
  · exact (core_arithmetic_eq_lem_18084 (D.artin_galois_eq_lem_1422 hX)).smul _

theorem artin_galois_eq_zero_lem_630 (hX : MatrixLinearNs1134 fun o i => X i o) :
    (D.IsCoeffExistsPred14 X).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs14 (D.IsCoeffExistsPred14 X) ∧ ConvexMeasureConeNs2 (fun o i => X i o) (D.IsCoeffExistsPred14 X) :=
  ⟨(convex_measure_eq_lem_3042 (D.artin_galois_eq_lem_1422 hX)).integrable_integral_eq_of_tendsto_lem, convex_measure_eq_lem_3042 (D.artin_galois_eq_lem_1422 hX), (convex_measure_eq_lem_6708 (D.artin_galois_eq_lem_1422 hX)).mono D.artin_galois_eq_lem_3260⟩


theorem artin_galois_le_lem_3400 : 1 ≤ D.g.β := (one_le_pow₀ D.prop_fld_898).trans D.prop_fld_950

theorem artin_galois_le_lem_3006 : (2 : ℝ) ≤ D.sc.T := by
  have h : (2 : ℝ) ≤ ((D.q₀ : ℕ) : ℝ) := by exact_mod_cast D.q₀.2.two_le
  exact h.trans D.prop_fld_2394

theorem log_card_le_lem_142 : 0 < D.g.β * D.sc.T := mul_pos (by linarith [D.artin_galois_le_lem_3400]) (by linarith [D.artin_galois_le_lem_3006])

theorem log_card_le_lem_172 : Real.log (Fintype.card (convexMeasureDef_696 w.D matrix_linear_exists_lem_1364)) ≤ D.z := by
  have h : Real.log (Fintype.card (convexMeasureDef_696 w.D matrix_linear_exists_lem_1364)) = (Fintype.card w.D : ℝ) * Real.log matrix_linear_exists_lem_1364 := by
    show Real.log (Fintype.card (w.D → ZMod matrix_linear_exists_lem_1364)) = _
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  rw [h]; exact D.val_fld_4556

theorem witt_subspace_le_lem_940 : 0 ≤ D.z := by
  have h : (1 : ℝ) ≤ Fintype.card (convexMeasureDef_696 w.D matrix_linear_exists_lem_1364) := by exact_mod_cast Fintype.card_pos
  exact (Real.log_nonneg h).trans D.log_card_le_lem_172

open Classical in
theorem sqrt_card_le_lem_6 (hX : MatrixLinearNs1134 fun o i => X i o) {p : CoreArithmeticNs226 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    norm_integral_eq_of_measurable_lem (D.artinGaloisDef_1078 X p) ≤ min (D.idealDef_12 p) (D.g.β * D.sc.T) * Real.sqrt (Fintype.card κ * D.N * D.z) := by
  set m := min (D.idealDef_12 p) (D.g.β * D.sc.T) with hm
  have hz := D.witt_subspace_le_lem_940
  have hcard : (Fintype.card (κ × Fin D.N) : ℝ) = Fintype.card κ * D.N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hA : 0 ≤ (Fintype.card κ : ℝ) * D.N * D.z := by positivity
  have hsq : (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 = m ^ 2 * (Fintype.card κ * D.N * D.z) := by
    rw [mul_pow, Real.sq_sqrt hA]
  have h_cont_hyp_184 : ∀ i, H (X i) ≤ D.z := fun i => by
    rw [((D.artin_galois_eq_lem_6990 hX).1 i).H]; exact D.log_card_le_lem_172
  by_cases hP : p ∈ D.Ps
  · have hm0 : 0 ≤ m := le_min (by simp only [idealDef_12, if_pos hP]; exact D.prop_fld_1226 p) D.log_card_le_lem_142.le
    have hs : ∀ i : κ × Fin D.N, ((D.s i.1 p).toNNReal : ℝ) ≤ m := fun i => by
      rw [Real.coe_toNNReal']
      refine max_le (le_min ?_ ?_) hm0
      · simp only [idealDef_12, if_pos hP]; exact D.polynomial_rings_le_lem_132 _ _
      · rcases D.prop_fld_460 i.1 p with h | h
        · rw [h]; exact D.log_card_le_lem_142.le
        · exact h.2
    have key : norm_integral_eq_of_measurable_lem (D.artinGaloisDef_1078 X p) ^ 2 ≤ (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 := by
      rw [hsq]
      simp only [artinGaloisDef_1078, if_pos hP]
      rw [MatrixLinearNs1402.convex_measure_eq_of_measurable_lem_158 w.toConvexMeasureReductionNs _ _ (D.artin_galois_eq_lem_3454 hX p) (D.artin_galois_eq_lem_10230 hX p)]
      calc ∑ i, ((D.s i.1 p).toNNReal : ℝ) ^ 2 * H (D.artinGaloisDef_1000 X p i)
          ≤ ∑ _i : κ × Fin D.N, m ^ 2 * D.z := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : H (D.artinGaloisDef_1000 X p i) ≤ D.z :=
              (log_card_sum_le_lem_82 ((D.artin_galois_eq_lem_6990 hX).1 i).1 (D.artin_galois_eq_lem_10014 p i)).trans (h_cont_hyp_184 i)
            exact mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) (hs i) 2) h1 (log_le_lem_1278 _) (sq_nonneg _)
        _ = m ^ 2 * (Fintype.card κ * D.N * D.z) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
    exact (pow_le_pow_iff_left₀ (dist_nonneg) (by positivity) two_ne_zero).1 key
  · have hQ : p ∈ D.P₂ := (Finset.mem_union.1 hp).resolve_left hP
    have ha₂ : 0 ≤ D.a₂ := (div_nonneg (by linarith [D.artin_galois_le_lem_3400]) (by linarith [D.artin_galois_le_lem_3006])).trans D.prop_fld_528
    have h_step_hyp_43500 : m = D.a₂ := by
      simp only [hm, idealDef_12, if_neg hP, if_pos hQ]; exact min_eq_left D.prop_fld_1508
    have key : norm_integral_eq_of_measurable_lem (D.artinGaloisDef_1078 X p) ^ 2 ≤ (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 := by
      rw [hsq]
      simp only [artinGaloisDef_1078, if_neg hP]
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, mul_pow, IsCoeffExistsPred14, convex_measure_eq_lem_5852 (D.artin_galois_eq_lem_1422 hX), Real.coe_toNNReal _ ha₂, h_step_hyp_43500]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc H (fun o i => D.artinGaloisDef_860 X i o) ≤ H (fun o i => X i o) := log_card_sum_le_lem_82 (hX.1) D.artin_galois_eq_lem_3260
        _ = (Fintype.card (κ × Fin D.N) : ℝ) * Real.log (Fintype.card (convexMeasureDef_696 w.D matrix_linear_exists_lem_1364)) := by
            rw [hX.H, Fintype.card_fun, Nat.cast_pow, Real.log_pow]
        _ ≤ (Fintype.card (κ × Fin D.N) : ℝ) * D.z :=
            mul_le_mul_of_nonneg_left D.log_card_le_lem_172 (Nat.cast_nonneg _)
        _ = Fintype.card κ * D.N * D.z := by rw [hcard]
    exact (pow_le_pow_iff_left₀ (dist_nonneg) (by rw [h_step_hyp_43500]; positivity) two_ne_zero).1 key

open Classical in
theorem sqrt_card_sum_le_lem_6 (hX : MatrixLinearNs1134 fun o i => X i o) :
    w.logSumDef_12 (D.ν X) ≤ ∑ p ∈ D.Ps ∪ D.P₂, w.galoisLogCardDef p * (min (D.idealDef_12 p) (D.g.β * D.sc.T) *
      Real.sqrt (Fintype.card κ * D.N * D.z)) :=
  sum_le_lem_366 (D.artinGaloisDef_1078 X) _ fun p hp => by
    rw [combinatorics_graph_eq_lem_3636 (D.artin_galois_eq_lem_5268 hX p).integrable_integral_eq_of_tendsto_lem]
    exact D.sqrt_card_le_lem_6 hX hp

open Classical in
theorem ideal_eq_lem_348 (hX : MatrixLinearNs1134 fun o i => X i o) {p : CoreArithmeticNs226 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    core_arithmetic_prop_lem_1546 Finset.univ (fun i : κ × Fin D.N => (D.artinGaloisDef_678 i.1 p).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W (fun o =>
      (Ideal.Quotient.mk (D.idealDef_218 p) (w.artinGaloisDef_1058 1 (fun o => IsZmodZmodLePred (sumDef_204 i.1) (X i o)) o),
        injDef_126 (D.Ω i.1) (IsZmodZmodLePred (sumDef_204 i.1) (X i o)), zmodDef_248 (sumDef_204 i.1) (D.v' i.1) (X i o)))) = D.artinGaloisDef_1078 X p :=
  ArtinGaloisNs1586.ideal_eq_lem_156 D hX hp

open Classical in
theorem ideal_eq_lem_310 (hX : MatrixLinearNs1134 fun o i => X i o) {p : CoreArithmeticNs226 L} (hp : p ∈ D.Ps ∪ D.P₂) :
    core_arithmetic_prop_lem_1546 Finset.univ (fun i : κ × Fin D.N => (D.artinGaloisDef_678 i.1 p).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.W (fun o =>
      (Ideal.Quotient.mk (D.idealDef_218 p) (w.artinGaloisDef_1058 D.σ (X i) o), injDef_126 (D.Ω i.1) (X i o), ()))) = D.artinGaloisDef_1078 X p :=
  ConvexMeasureNs130.ideal_eq_lem_424 D hX hp

open Classical in
theorem log_card_le_of_sum_lem (hX : MatrixLinearNs1134 fun o i => X i o) :
    ∑ p ∈ D.Ps ∪ D.P₂, w.galoisLogCardDef p * ∑ i : κ × Fin D.N, D.artinGaloisDef_678 i.1 p * Real.log (Nat.card (D.CoreArithmeticNs706 i.1)) ≤
      zmodDef_96 (D.ν X) (IsMvpolyPolyIdealEqZeroPred12 w.W fun o i => zmodDef_248 (sumDef_204 i.1) (D.v' i.1) (X i o)) +
        zmodDef_96 (D.ν X) (IsMvpolyPolyIdealEqZeroPred12 w.W fun o i => zmodDef_24 w.m0 (D.M i.1) D.v₁ (sumDef_204 i.1) (X i o)) :=
  ArtinGaloisNs1544.log_card_le_of_sum_lem_2 D hX

end ArtinGaloisNs2172
end AnalyticZeroFree.Field.Quantitative
