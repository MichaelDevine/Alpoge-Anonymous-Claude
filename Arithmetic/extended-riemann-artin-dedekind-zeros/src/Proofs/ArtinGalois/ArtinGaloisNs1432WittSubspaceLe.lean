module
public import Proofs.ArtinGalois.ArtinGaloisNs2488ArtinGaloisExists
public import Proofs.ArtinGalois.ArtinGaloisNs1882ArtinGaloisLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814.ArtinGaloisNs1432
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs36

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}
  (R : ArtinGaloisNs36 w sc c B)

theorem witt_subspace_le_lem_242 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] {y y' z z' : X} {e N N' : ℝ}
    (h1 : dist y z ≤ e) (h2 : dist y' z' ≤ e) (hip : 0 ≤ tensorLiouvilleDef_126 z z') (hN : norm_integral_eq_of_measurable_lem y ≤ N) (hN' : norm_integral_eq_of_measurable_lem y' ≤ N') :
    dist y y' ≤ 2 * e + √((N + e) ^ 2 + (N' + e) ^ 2) := by
  have hz : norm_integral_eq_of_measurable_lem z ≤ N + e := by
    have := dist_triangle z y 0
    have h_step_hyp_21172 : norm_integral_eq_of_measurable_lem z = dist z 0 := rfl
    have hy0 : norm_integral_eq_of_measurable_lem y = dist y 0 := rfl
    rw [dist_comm] at h1
    linarith
  have hz' : norm_integral_eq_of_measurable_lem z' ≤ N' + e := by
    have := dist_triangle z' y' 0
    have h_step_hyp_21172 : norm_integral_eq_of_measurable_lem z' = dist z' 0 := rfl
    have hy0 : norm_integral_eq_of_measurable_lem y' = dist y' 0 := rfl
    rw [dist_comm] at h2
    linarith
  have h_eq_hyp_7932 : dist z z' ≤ √((N + e) ^ 2 + (N' + e) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [abs_le_lem_16]
    have a1 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 z) hz 2
    have a2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 z') hz' 2
    linarith
  have ht := dist_triangle4 y z z' y'
  rw [dist_comm z' y'] at ht
  linarith

theorem artin_galois_le_lem_574 {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ConvexMeasureNs884 L} (hc : 1 ≤ c)
    (ha : ArtinGaloisNs2378 w sc c B m a) (ha' : ArtinGaloisNs2378 w sc c B m' a') (hq : ConvexMeasureNs1540 w sc m q) (hq' : ConvexMeasureNs1540 w sc m' q')
    {X : towerBound → convexMeasureDef_696 w.D q} {X' : towerBound → convexMeasureDef_696 w.D q'} (hX : MatrixLinearNs1134 X) (hX' : MatrixLinearNs1134 X') :
    sc.ω.ConvexMeasureNs2124 (1 / 5) fun P => dist (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a q X)) (w.zmodZmodDef P (R.matrix_linear_exists_lem_470 a' q' X')) ≤
      2 * sc.e + √((norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) + sc.e) ^ 2 + (norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a' q' X') + sc.e) ^ 2) := by
  obtain ⟨-, hIn, hn⟩ := ArtinGaloisNs2488.core_arithmetic_eq_lem_24 ha
  obtain ⟨-, -, hn'⟩ := ArtinGaloisNs2488.core_arithmetic_eq_lem_24 ha'
  obtain ⟨-, -, g, -, -, h_mem_hyp_1824⟩ := id ha
  obtain ⟨-, -, g', -, -, h_step_hyp_62040⟩ := id ha'
  obtain ⟨-, -, hM1⟩ := ArtinGaloisNs2488.artin_galois_eq_lem_8284 R ha hq hX
  obtain ⟨-, -, hM2⟩ := ArtinGaloisNs2488.artin_galois_eq_lem_8284 R ha' hq' hX'
  rw [hn] at hM1
  rw [hn'] at hM2
  change sc.ω.ConvexMeasureNs2124 (1 / 10) _ at hM1 hM2
  have hτ : sc.τ / 4 ≤ sc.τ := by
    have := sc.core_arithmetic_lt_lem_244
    linarith
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono _ (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 _ hM1 hM2) (by norm_num) ?_
  rintro P hP ⟨h_step_hyp_9322, h_le_hyp_5894⟩
  obtain ⟨E, hE⟩ := ArtinGaloisNs2488.prime_zmod_eventually_lem hc ha hq hX P hP
  obtain ⟨E', h_exp_le_hyp_114⟩ := ArtinGaloisNs2488.prime_zmod_eventually_lem hc ha' hq' hX' P hP
  have hc1 := h_step_hyp_9322 E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩
  have norm_le_lem_26 := h_le_hyp_5894 E' ⟨h_exp_le_hyp_114.1, fun α τ' => (h_exp_le_hyp_114.2 α τ').trans hτ⟩
  have hip := ArtinGaloisNs1882.artin_galois_le_of_prime_zmod_lem_2 w P (A := fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2)
    (A' := fun p : Unit × (L ≃ₐ[ℚ] L) => a' p.2) (fun i => (h_mem_hyp_1824 i.2).1) (fun i => (h_step_hyp_62040 i.2).1) hE h_exp_le_hyp_114
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hIn hP
  exact witt_subspace_le_lem_242 hc1 norm_le_lem_26 hip (le_of_eq (w.artin_galois_eq_lem_10470 hSp _).2) (le_of_eq (w.artin_galois_eq_lem_10470 hSp _).2)

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814.ArtinGaloisNs1432
