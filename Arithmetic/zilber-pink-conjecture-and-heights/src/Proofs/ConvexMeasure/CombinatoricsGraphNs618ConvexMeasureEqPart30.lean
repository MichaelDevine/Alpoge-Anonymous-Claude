module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart32
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart42
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMemPart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FieldConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

variable (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364}

theorem convex_measure_eq_lem_4210 {Γ : Type} [Fintype Γ] {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) : MatrixLinearNs1134 (fun ω (_ : Unit) => E ω) := by
  obtain ⟨⟨I, hI⟩, hpr⟩ := hE
  refine ⟨⟨I, ?_⟩, fun c => ?_⟩
  · intro x y h
    funext u
    exact hI h
  · have h_closed_hyp_32 : (fun ω => (fun _ : Unit => E ω) = c) = fun ω => E ω = c () := by
      funext ω
      apply propext
      constructor
      · intro h; exact congrFun h ()
      · intro h; funext u; cases u; exact h
    rw [h_closed_hyp_32, hpr, Fintype.card_fun, Fintype.card_unit, pow_one]

theorem CombinatoricsGraphNs232.artin_galois_le_of_prime_zmod_lem (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) {E : towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 E) (B : WittSubspaceNs122) :
    -AnalyticZeroFree.Cone.mass_2 P n a ≤ tensorLiouvilleDef_126 (w.cone_2 P n a E) (B.mvpoly_poly_eq_lem_14 (w.A.res P)) := by
  unfold CombinatoricsGraphNs232.cone_2
  rw [dif_pos hP]
  have hneg : B.mvpoly_poly_eq_lem_14 (w.A.res P) = (w.core P).convexMeasureDef_4 (B.mvpoly_poly_eq_lem_14 (w.core P).W') := by
    unfold WittSubspaceNs122.mvpoly_poly_eq_lem_14
    rw [(w.core P).convex_measure_eq_lem_3386, abs_mem_lem_372 (w.core P)]
  rw [hneg, ((w.core P).convex_measure_eq_lem_6734 _ _).1]
  have h := AnalyticZeroFree.Cone.sum_le_lem_228 (w.sys P hP) (σ := Unit) (A := fun _ => a) (F := fun ω _ => E ω)
    (fun _ => ha) (convex_measure_eq_lem_4210 hE) B
  simpa [AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem, core_arithmetic_prop_lem_1546] using h

theorem CombinatoricsGraphNs232.ConvexMeasureNs1206.artin_galois_le_lem_3088 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.ConvexMeasureNs1206 sc q a)
    {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) (B : WittSubspaceNs122) :
    sc.ω.ConvexMeasureNs2124 sc.e fun P => dist (w.A.primeDef_126 P (J.Y X)) (w.A.primeDef_126 P (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)) ≤
      sc.e + √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) ^ 2 + 2 * IsPrimeSumIntegralNeZeroPred sc.n a) := by
  have hN : sc.ω.ConvexMeasureNs2124 sc.e _ := J.names X hX
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ hN le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨E, hE⟩ := J.zmod_prop_of_prime_lem_38 w hX hP
  have h1 := hQ E hE
  have h_step_hyp_26672 : w.A.primeDef_126 P (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) = B.mvpoly_poly_eq_lem_14 (w.A.res P) := by
    unfold WittSubspaceNs122.mvpoly_poly_eq_lem_14
    rw [convex_measure_eq_lem_3732, convex_measure_exists_lem_168]
  have hnB : norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 (w.A.res P)) = norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) := by
    rw [← h_step_hyp_26672]; exact MatrixLinearNs110.convex_measure_eq_lem_3584 P _
  rw [h_step_hyp_26672]
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
  have hpos := w.artin_galois_le_of_prime_zmod_lem P h7 J.convex_measure_eq_lem_2594 hE.deriv_norm_eventually_lem B
  have h_sum_hyp_258 : AnalyticZeroFree.Cone.mass_2 P sc.n a = IsPrimeSumIntegralNeZeroPred sc.n a :=
    convex_measure_eq_of_measurable_prime_lem_4 w.matrix_linear_mem_lem_64 P J.convex_measure_eq_lem_2594.1 J.supp (sc.computable_exists_lem_38 P hP).1
  rw [h_sum_hyp_258] at hpos
  have hnc : norm_integral_eq_of_measurable_lem (w.cone_2 P sc.n a E) ≤ norm_integral_eq_of_measurable_lem (J.Y X) + sc.e := by
    have h_eq_hyp_6180 := dist_triangle (w.cone_2 P sc.n a E) (w.A.primeDef_126 P (J.Y X)) 0
    have h_eq_hyp_8490 : dist (w.cone_2 P sc.n a E) (w.A.primeDef_126 P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : norm_integral_eq_of_measurable_lem (w.cone_2 P sc.n a E) = dist (w.cone_2 P sc.n a E) 0 := rfl
    have hr0 : norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P (J.Y X)) = dist (w.A.primeDef_126 P (J.Y X)) 0 := rfl
    have hr : norm_integral_eq_of_measurable_lem (w.A.primeDef_126 P (J.Y X)) = norm_integral_eq_of_measurable_lem (J.Y X) := MatrixLinearNs110.convex_measure_eq_lem_3584 P _
    linarith
  have hdc : dist (w.cone_2 P sc.n a E) (B.mvpoly_poly_eq_lem_14 (w.A.res P)) ≤
      √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) ^ 2 + 2 * IsPrimeSumIntegralNeZeroPred sc.n a) := by
    apply Real.le_sqrt_of_sq_le
    rw [abs_le_lem_16, hnB]
    have h0 := convex_measure_eq_zero_lem_728 (w.cone_2 P sc.n a E)
    nlinarith
  calc dist (w.A.primeDef_126 P (J.Y X)) (B.mvpoly_poly_eq_lem_14 (w.A.res P))
      ≤ dist (w.A.primeDef_126 P (J.Y X)) (w.cone_2 P sc.n a E) + dist (w.cone_2 P sc.n a E) (B.mvpoly_poly_eq_lem_14 (w.A.res P)) :=
        dist_triangle _ _ _
    _ ≤ sc.e + √((norm_integral_eq_of_measurable_lem (J.Y X) + sc.e) ^ 2 + norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) ^ 2 + 2 * IsPrimeSumIntegralNeZeroPred sc.n a) :=
        add_le_add h1 hdc

end AnalyticZeroFree
