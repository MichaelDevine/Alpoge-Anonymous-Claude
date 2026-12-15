module

public import Proofs.ArtinGalois.ArtinGaloisNs2488ArtinGaloisExists
public import Proofs.ArtinGalois.QuantitativeArtinGaloisLePart4
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs556CoreArithmeticLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814.ArtinGaloisNs3020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs36

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}
  (R : ArtinGaloisNs36 w sc c B)

theorem artin_galois_ne_zero_of_prime_lem_10 {m : ℕ} {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S) : ∀ τ k μ, a τ k μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := by
  obtain ⟨-, -, g, ⟨⟨-, ⟨-, hK, h_step_hyp_55652, hlo, -, hfl, h_step_hyp_55688, -⟩⟩, -⟩, -, h_mem_hyp_1824⟩ := ha
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_55652
  have h_mem_hyp_3552 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_lt_hyp_416 : sc.lo < ((P : ℕ) : ℝ) := by
    have h := (h_step_hyp_55688 P hP).1
    rw [hfl]
    exact_mod_cast h
  have hlt : g.β * sc.T < ((P : ℕ) : ℝ) :=
    lt_of_le_of_lt ((le_self_pow₀ h_mem_hyp_3552 (by omega)).trans hlo) h_lt_hyp_416
  exact fun τ => AnalyticZeroFree.CombinatoricsGraphNs556.combinatorics_graph_ne_zero_of_exp_lem (h_mem_hyp_1824 τ).2.1 h_le_hyp_2972 hK hlt

theorem artin_galois_le_lem_3088 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a)
    (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) (MatrixLinearNs2220 : WittSubspaceNs122) :
    sc.ω.ConvexMeasureNs2124 (1 / 10) fun P => dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X)) (w.zmodZmodDef P (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W)) ≤
      sc.e + √((norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) + sc.e) ^ 2 + norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) ^ 2 + 2 * sumDef_566 m a) := by
  classical
  obtain ⟨-, hIn, hn⟩ := ArtinGaloisNs2488.core_arithmetic_eq_lem_24 ha
  have hst : ∀ τ, ConvexMeasureNs1910 m (a τ) := fun τ => by
    obtain ⟨-, -, g, -, -, h_mem_hyp_1824⟩ := ha
    exact (h_mem_hyp_1824 τ).1
  obtain ⟨-, -, hM⟩ := ArtinGaloisNs2488.artin_galois_eq_lem_8284 R ha hq hX
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω hM le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
  have mvpoly_poly_submodule_exists_lem_6 := artin_galois_ne_zero_of_prime_lem_10 hc ha hP
  have h_step_hyp_4904 := ArtinGaloisNs2488.prime_zmod_eventually_lem hc ha hq hX P hP
  rw [← hn] at h_step_hyp_4904
  obtain ⟨E, val_fld_2826, val_fld_1674⟩ := h_step_hyp_4904
  set x := R.matrix_linear_exists_lem_470 a q X with hx
  obtain ⟨c0, hc0⟩ : ∃ c0 : (w.A.res P).M.F,
      c0 = core_arithmetic_prop_lem_1546 Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P (CoreArithmeticNs3364.depth sc m).n (a i.2) (E i) :=
    ⟨_, rfl⟩
  have h1 : dist (w.zmodZmodDef P x) c0 ≤ sc.e := by
    subst hc0
    exact hQ E ⟨val_fld_2826, fun α τ' => (val_fld_1674 α τ').trans (by linarith [sc.core_arithmetic_lt_lem_244] : sc.τ / 4 ≤ sc.τ)⟩
  have h_step_hyp_26672 : w.zmodZmodDef P (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) = MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P) := by
    unfold WittSubspaceNs122.mvpoly_poly_eq_lem_14
    rw [w.artin_galois_eq_lem_4642 hSp, w.artin_galois_eq_lem_8236 hSp]
  have hnB : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) = norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) := by
    rw [← h_step_hyp_26672]; exact (w.artin_galois_eq_lem_10470 hSp _).2
  rw [h_step_hyp_26672]
  have h_step_hyp_57612 : ∀ i, MatrixLinearNs1134 (E i) := fun i => ((convex_measure_iff_lem_316 (E := fun i o => E i o)).1 (by convert val_fld_2826)).1 i
  have h_abs_hyp_36 : ∀ i : Unit × (L ≃ₐ[ℚ] L),
      -IsPrimeSumIntegralNeZeroPred m (a i.2) ≤ tensorLiouvilleDef_126 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) (w.combinatoricsGraphDef_32.cone_2 P (CoreArithmeticNs3364.depth sc m).n (a i.2) (E i)) := by
    intro i
    have h_step_hyp_58290 : ConvexMeasureNs1910 (CoreArithmeticNs3364.depth sc m).n (a i.2) := by rw [hn]; exact hst i.2
    have h := w.combinatoricsGraphDef_32.artin_galois_le_of_prime_zmod_lem P h7 h_step_hyp_58290 (h_step_hyp_57612 i) MatrixLinearNs2220
    have h_sum_hyp_258 : AnalyticZeroFree.Cone.mass_2 P (CoreArithmeticNs3364.depth sc m).n (a i.2) = IsPrimeSumIntegralNeZeroPred m (a i.2) :=
      (AnalyticZeroFree.convex_measure_eq_of_measurable_prime_lem_4 w.matrix_linear_mem_lem_64 P h_step_hyp_58290.1 (mvpoly_poly_submodule_exists_lem_6 i.2) le_rfl).trans (by rw [hn])
    rw [h_sum_hyp_258] at h
    exact h.trans_eq (convex_measure_eq_lem_500 _ _)
  have hpos : -sumDef_566 m a ≤ tensorLiouvilleDef_126 c0 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) := by
    have hsum : ∑ i : Unit × (L ≃ₐ[ℚ] L), -IsPrimeSumIntegralNeZeroPred m (a i.2) = -sumDef_566 m a := by
      rw [Finset.sum_neg_distrib, Fintype.sum_prod_type]
      simp [sumDef_566]
    rw [← hsum]
    subst hc0
    exact ((Finset.sum_le_sum fun i _ => h_abs_hyp_36 i).trans (abs_sum_le_lem_160 _ Finset.univ _)).trans_eq (convex_measure_eq_lem_500 _ _)
  have hnc : norm_integral_eq_of_measurable_lem c0 ≤ norm_integral_eq_of_measurable_lem x + sc.e := by
    have h_eq_hyp_6180 := dist_triangle c0 (w.zmodZmodDef P x) 0
    have h_eq_hyp_8490 : dist c0 (w.zmodZmodDef P x) ≤ sc.e := (dist_comm _ _).trans_le h1
    have h_le_hyp_9722 : norm_integral_eq_of_measurable_lem c0 = dist c0 0 := rfl
    have hr0 : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P x) = dist (w.zmodZmodDef P x) 0 := rfl
    have hr : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P x) = norm_integral_eq_of_measurable_lem x := (w.artin_galois_eq_lem_10470 hSp _).2
    linarith
  have hdc : dist c0 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) ≤
      √((norm_integral_eq_of_measurable_lem x + sc.e) ^ 2 + norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) ^ 2 + 2 * sumDef_566 m a) := by
    apply Real.le_sqrt_of_sq_le
    rw [abs_le_lem_16, hnB]
    have h0 := convex_measure_eq_zero_lem_728 c0
    nlinarith
  calc dist (w.zmodZmodDef P x) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P))
      ≤ dist (w.zmodZmodDef P x) c0 + dist c0 (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 (w.A.res P)) := dist_triangle _ _ _
    _ ≤ sc.e + √((norm_integral_eq_of_measurable_lem x + sc.e) ^ 2 + norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) ^ 2 + 2 * sumDef_566 m a) := add_le_add h1 hdc

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814.ArtinGaloisNs3020
