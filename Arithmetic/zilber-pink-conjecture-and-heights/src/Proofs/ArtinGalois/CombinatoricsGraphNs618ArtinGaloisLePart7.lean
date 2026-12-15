module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardZmodNe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart30

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364}

theorem CombinatoricsGraphNs232.artin_galois_le_of_prime_zmod_lem (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) (B : WittSubspaceNs122) :
    -AnalyticZeroFree.Cone.mass_2 P n a ≤ tensorLiouvilleDef_126 (w.combinatoricsGraphDef_32.cone_2 P n a E) (B.mvpoly_poly_eq_lem_14 (w.A.res P)) :=
  w.combinatoricsGraphDef_32.artin_galois_le_of_prime_zmod_lem P hP ha hE B

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.artin_galois_le_lem_3088 {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc β q a) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) (B : WittSubspaceNs122) :
    sc.ω.ConvexMeasureNs2124 sc.e fun P => dist (w.zmodZmodDef P (J.Y X)) (w.zmodZmodDef P (B.mvpoly_poly_eq_lem_14 w.W)) ≤
      sc.e + √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.W) ^ 2 + 2 * IsPrimeSumIntegralNeZeroPred sc.n a) := by
  have hN : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names X hX
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ hN le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := J.artin_galois_le_lem_506 (Finset.mem_coe.2 hP)
  obtain ⟨E, h_step_hyp_4904⟩ := w.prime_exists_lem_16 hSp (n := sc.n) (β := β) hX
  have hE : w.ConvexMeasureNs1418 P sc.n sc.τ E (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem β) (X o)) := by
    refine ConvexMeasureNs1418.mono h_step_hyp_4904 ?_
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have hP0 : (0 : ℝ) ≤ P := by positivity
    have h_mem_hyp_3346 : ((P : ℝ) ^ sc.n) ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_step_hyp_49020 _
    have prod_prop_lem := J.hat
    have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
    have h_mem_hyp_2608 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_mem_hyp_3346
    rw [div_le_iff₀ hq]
    push_cast
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : (w.A.res P).M.F, c = w.combinatoricsGraphDef_32.cone_2 P sc.n a E := ⟨_, rfl⟩
  have h1 : dist (w.zmodZmodDef P (J.Y X)) c ≤ sc.e := by subst hc; exact hQ E hE
  have h_step_hyp_26672 : w.zmodZmodDef P (B.mvpoly_poly_eq_lem_14 w.W) = B.mvpoly_poly_eq_lem_14 (w.A.res P) := by
    unfold WittSubspaceNs122.mvpoly_poly_eq_lem_14
    rw [w.artin_galois_eq_lem_4642 hSp, w.artin_galois_eq_lem_8236 hSp]
  have hnB : norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 (w.A.res P)) = norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.W) := by
    rw [← h_step_hyp_26672]; exact (w.artin_galois_eq_lem_10470 hSp _).2
  rw [h_step_hyp_26672]
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
  have h_sum_hyp_258 : AnalyticZeroFree.Cone.mass_2 P sc.n a = IsPrimeSumIntegralNeZeroPred sc.n a :=
    convex_measure_eq_of_measurable_prime_lem_4 w.matrix_linear_mem_lem_64 P J.convex_measure_eq_lem_2594.1 J.supp (sc.computable_exists_lem_38 P hP).1
  have hpos : -IsPrimeSumIntegralNeZeroPred sc.n a ≤ tensorLiouvilleDef_126 c (B.mvpoly_poly_eq_lem_14 (w.A.res P)) := by
    subst hc
    have h := w.artin_galois_le_of_prime_zmod_lem P h7 J.convex_measure_eq_lem_2594 (ConvexMeasureNs1418.deriv_norm_eventually_lem hE) B
    rw [h_sum_hyp_258] at h
    exact h
  have hnc : norm_integral_eq_of_measurable_lem c ≤ norm_integral_eq_of_measurable_lem (J.Y X) + sc.e := by
    have h_eq_hyp_6180 := dist_triangle c (w.zmodZmodDef P (J.Y X)) 0
    have h_eq_hyp_8490 : dist c (w.zmodZmodDef P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : norm_integral_eq_of_measurable_lem c = dist c 0 := rfl
    have hr0 : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P (J.Y X)) = dist (w.zmodZmodDef P (J.Y X)) 0 := rfl
    have hr : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P (J.Y X)) = norm_integral_eq_of_measurable_lem (J.Y X) := (w.artin_galois_eq_lem_10470 hSp _).2
    linarith
  have hdc : dist c (B.mvpoly_poly_eq_lem_14 (w.A.res P)) ≤
      √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.W) ^ 2 + 2 * IsPrimeSumIntegralNeZeroPred sc.n a) := by
    apply Real.le_sqrt_of_sq_le
    rw [abs_le_lem_16, hnB]
    have h0 := convex_measure_eq_zero_lem_728 c
    nlinarith
  calc dist (w.zmodZmodDef P (J.Y X)) (B.mvpoly_poly_eq_lem_14 (w.A.res P))
      ≤ dist (w.zmodZmodDef P (J.Y X)) c + dist c (B.mvpoly_poly_eq_lem_14 (w.A.res P)) := dist_triangle _ _ _
    _ ≤ sc.e + √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.W) ^ 2 + 2 * IsPrimeSumIntegralNeZeroPred sc.n a) :=
        add_le_add h1 hdc

end AnalyticZeroFree.Field.Quantitative
