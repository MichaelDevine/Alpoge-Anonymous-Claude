module

public import Proofs.ArtinGalois.ArtinGaloisNs2488ArtinGaloisExists
public import Proofs.ArtinGalois.QuantitativeConvexMeasureLePart5

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814.ArtinGaloisNs1300
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs36

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}
  (R : ArtinGaloisNs36 w sc c B)

theorem convex_measure_le_of_zmod_lem_36 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a)
    (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) {Δ : Type} [Fintype Δ] {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) :
    sc.ω.ConvexMeasureNs2124 (1 / 10) fun P => dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X)) (w.zmodZmodDef P (IsMvpolyPolyIdealEqZeroPred12 w.W Z)) ≤
      sc.e + √((norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) + sc.e) ^ 2 + H Z) := by
  obtain ⟨-, hIn, hn⟩ := ArtinGaloisNs2488.core_arithmetic_eq_lem_24 ha
  have hst : ∀ τ, ConvexMeasureNs1910 m (a τ) := by
    obtain ⟨-, -, g, -, -, h_mem_hyp_1824⟩ := ha
    exact fun τ => (h_mem_hyp_1824 τ).1
  obtain ⟨-, -, hM⟩ := ArtinGaloisNs2488.artin_galois_eq_lem_8284 R ha hq hX
  rw [hn] at hM
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ hM le_rfl ?_
  intro P hP hQ
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
  obtain ⟨E, hE⟩ := ArtinGaloisNs2488.prime_zmod_eventually_lem hc ha hq hX P hP
  have h_exp_le_hyp_114 : w.IsPrimeZmodPropPred2 P m sc.τ E (fun _ => w.artinGaloisDef_1058 1 X) :=
    ⟨hE.1, fun α τ' => (hE.2 α τ').trans (by linarith [sc.core_arithmetic_lt_lem_244])⟩
  set x := R.matrix_linear_exists_lem_470 a q X with hx
  set c : (w.A.res P).M.F := core_arithmetic_prop_lem_1546 Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) => w.combinatoricsGraphDef_32.cone_2 P m (a i.2) (E i)
    with h_step_hyp_53444
  have h1 : dist (w.zmodZmodDef P x) c ≤ sc.e := hQ E h_exp_le_hyp_114
  have hpos : 0 ≤ tensorLiouvilleDef_126 c (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) := by
    classical
    haveI : NeZero ((P : ℕ) ^ m) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    rw [convex_measure_eq_lem_500]
    refine le_trans ?_ (PlacedTensorLiouville.MatrixLinearNs370.abs_sum_le_lem_160 _ _ _)
    refine Finset.sum_nonneg fun i _ => ?_
    exact (w.convex_measure_le_of_prime_zmod_lem_4 P (hst i.2) (AnalyticZeroFree.convex_measure_prop_of_zmod_lem_206 (q := fun _ => (P : ℕ) ^ m) (by convert hE.1) i) IsConvexMeasureExistsPred82).trans_eq (convex_measure_eq_lem_500 _ _)
  rw [w.artin_galois_eq_lem_9932 hSp IsConvexMeasureExistsPred82]
  have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ^ 2 = H Z := convex_measure_eq_lem_5852 IsConvexMeasureExistsPred82
  have hr : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P x) = norm_integral_eq_of_measurable_lem x := (w.artin_galois_eq_lem_10470 hSp x).2
  have hnc : norm_integral_eq_of_measurable_lem c ≤ norm_integral_eq_of_measurable_lem x + sc.e := by
    have h_eq_hyp_6180 := dist_triangle c (w.zmodZmodDef P x) 0
    have h_eq_hyp_8490 : dist c (w.zmodZmodDef P x) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : norm_integral_eq_of_measurable_lem c = dist c 0 := rfl
    have hr0 : norm_integral_eq_of_measurable_lem (w.zmodZmodDef P x) = dist (w.zmodZmodDef P x) 0 := rfl
    linarith
  have hdc : dist c (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) ≤ √((norm_integral_eq_of_measurable_lem x + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [abs_le_lem_16]
    have h0 := convex_measure_eq_zero_lem_728 c
    nlinarith
  calc dist (w.zmodZmodDef P x) (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z)
      ≤ dist (w.zmodZmodDef P x) c + dist c (IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z) := dist_triangle _ _ _
    _ ≤ sc.e + √((norm_integral_eq_of_measurable_lem x + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814.ArtinGaloisNs1300
