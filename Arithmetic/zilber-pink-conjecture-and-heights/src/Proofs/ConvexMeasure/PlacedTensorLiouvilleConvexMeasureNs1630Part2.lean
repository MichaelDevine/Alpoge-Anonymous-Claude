module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {I : Type*}

def ConvexMeasureNs1630 (μ : I → Measure E) (l : Filter I) (γ : Measure E) : Prop :=
  ∀ f : E → ℝ, Continuous f → ∀ B, (∀ p, |f p| ≤ B) →
    Tendsto (fun i => ∫ p, f p ∂μ i) l (𝓝 (∫ p, f p ∂γ))

theorem integrable_prop_of_cont_abs_lem {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ} (hf : Continuous f)
    {B : ℝ} (hB : ∀ p, |f p| ≤ B) : Integrable f μ :=
  Integrable.mono' (integrable_const B) hf.aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_eq_abs _).trans_le (hB p))

omit [BorelSpace E] in
theorem norm_integral_le_of_integrable_lem {μ : Measure E} [IsFiniteMeasure μ]
    (int : Integrable (fun p => ‖p‖ ^ 2) μ) {R : ℝ} (hR : 0 < R) :
    μ.real (Metric.closedBall 0 R)ᶜ ≤ (∫ p, ‖p‖ ^ 2 ∂μ) / R ^ 2 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono fun p hp => ?_) (by positivity)).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun p => by positivity) int (R ^ 2))
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hp
  exact pow_le_pow_left₀ hR.le hp.le 2

theorem convex_measure_finite_of_integrable_norm_lem [ProperSpace E] (𝒰 : Ultrafilter I) (μ : I → Measure E)
    [∀ i, IsFiniteMeasure (μ i)] (int : ∀ i, Integrable (fun p => ‖p‖ ^ 2) (μ i)) {C M : ℝ}
    (hC : ∀ᶠ i in (𝒰 : Filter I), (μ i).real univ ≤ C)
    (hM : ∀ᶠ i in (𝒰 : Filter I), ∫ p, ‖p‖ ^ 2 ∂μ i ≤ M) :
    ∃ γ : Measure E, IsFiniteMeasure γ ∧ ConvexMeasureNs1630 μ 𝒰 γ := by
  let K : ℕ → Set E := fun n => Metric.closedBall 0 ((n : ℝ) + 1)
  let u : ℕ → ℝ≥0 := fun n => M.toNNReal / ((n + 1 : ℕ) : ℝ≥0)
  have hu : Tendsto u atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat M.toNNReal).comp (tendsto_add_atTop_nat 1)
  have hK : ∀ n, IsCompact (K n) := fun n => isCompact_closedBall _ _
  have hmono : Monotone K := fun a b hab =>
    Metric.closedBall_subset_closedBall (by simpa using hab)
  have hS := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le C.toNNReal hu hK
    (Or.inr hmono)
  let ν : I → FiniteMeasure E := fun i => ⟨μ i, inferInstance⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ i in (𝒰 : Filter I),
      ν i ∈ {ρ : FiniteMeasure E | ρ.mass ≤ C.toNNReal ∧ ∀ n, ρ (K n)ᶜ ≤ u n} := by
    filter_upwards [hC, hM] with i h_step_hyp_44032 h_eq_hyp_4702
    refine ⟨?_, fun n => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
      exact h_step_hyp_44032.trans (le_max_left _ _)
    · have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [← NNReal.coe_le_coe]
      simp only [u, NNReal.coe_div, Real.coe_toNNReal', Nat.cast_add, Nat.cast_one]
      refine (norm_integral_le_of_integrable_lem                        (int i) hR).trans ?_
      calc _ ≤ max M 0 / ((n : ℝ) + 1) ^ 2 := by gcongr; exact h_eq_hyp_4702.trans (le_max_left _ _)
        _ ≤ _ :=
          div_le_div_of_nonneg_left (le_max_right _ _) hR (le_self_pow₀ (by simp) two_ne_zero)
  obtain ⟨γ, -, hγ⟩ := hS.ultrafilter_le_nhds (𝒰.map ν) (le_principal_iff.2 matrix_linear_eq_of_mvpoly_poly_lem_12)
  exact ⟨γ, inferInstance, fun f hf B hB => FiniteMeasure.tendsto_iff_forall_integral_tendsto.1
    (show Tendsto ν 𝒰 (𝓝 γ) from hγ) (BoundedContinuousFunction.ofNormedAddCommGroup f hf B
      fun p => (Real.norm_eq_abs _).trans_le (hB p))⟩

variable {μ : I → Measure E} [∀ i, IsFiniteMeasure (μ i)] {l : Filter I} [l.NeBot] {γ : Measure E}
  [IsFiniteMeasure γ]

theorem ConvexMeasureNs1630.integral_le_lem_36 (h : ConvexMeasureNs1630 μ l γ) {g : E → ℝ} (hg : Continuous g)
    (h0 : ∀ p, 0 ≤ g p) (int : ∀ i, Integrable g (μ i)) {M : ℝ}
    (hM : ∀ᶠ i in l, ∫ p, g p ∂μ i ≤ M) : Integrable g γ ∧ ∫ p, g p ∂γ ≤ M := by
  have prop_fld_1538 : 0 ≤ M := let ⟨_, hi⟩ := hM.exists; (integral_nonneg h0).trans hi
  have hc : ∀ n : ℕ, Continuous fun p => min (g p) (n : ℝ) := fun n => hg.min continuous_const
  have hb : ∀ (n : ℕ) p, |min (g p) (n : ℝ)| ≤ n := fun n p =>
    abs_le.2 ⟨by linarith [le_min (h0 p) (Nat.cast_nonneg (α := ℝ) n)], min_le_right _ _⟩
  have hn : ∀ n : ℕ, ∫ p, min (g p) (n : ℝ) ∂γ ≤ M := fun n => by
    refine le_of_tendsto (h _ (hc n) n (hb n)) ?_
    filter_upwards [hM] with i hi
    exact (integral_mono (integrable_prop_of_cont_abs_lem (hc n) (hb n)) (int i)
      fun p => min_le_left _ _).trans hi
  have matrixLinearDef_1242 : ∫⁻ p, ENNReal.ofReal (g p) ∂γ ≤ ENNReal.ofReal M := by
    refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
      (f := fun (n : ℕ) p => ENNReal.ofReal (min (g p) (n : ℝ)))
      (fun n => (hc n).measurable.ennreal_ofReal.aemeasurable)
      (ae_of_all _ fun p a b hab => ENNReal.ofReal_le_ofReal
        (min_le_min_left _ (Nat.cast_le.2 hab))) (ae_of_all _ fun p => ?_)) fun n => ?_
    · refine ENNReal.tendsto_ofReal (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop ⌈g p⌉₊] with n hn
      exact (min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))).symm
    · rw [← ofReal_integral_eq_lintegral_ofReal (integrable_prop_of_cont_abs_lem (hc n) (hb n))
        (ae_of_all _ fun p => le_min (h0 p) n.cast_nonneg)]
      exact ENNReal.ofReal_le_ofReal (hn n)
  refine ⟨⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2
    (matrixLinearDef_1242.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hg.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal prop_fld_1538 matrixLinearDef_1242

def IsSumPrimeExistsPred2 (A : ℝ) (p : E) : ℝ := max (‖p‖ - A) 0 ^ 2

omit [MeasurableSpace E] [BorelSpace E] in
private theorem prime_sum_le_lem_24 (A : ℝ) (p : E) : 0 ≤ IsSumPrimeExistsPred2 A p := sq_nonneg _

omit [MeasurableSpace E] [BorelSpace E] in
theorem cont_measurable_norm_le_lem (A : ℝ) : Continuous (IsSumPrimeExistsPred2 A : E → ℝ) :=
  ((continuous_norm.sub continuous_const).max continuous_const).pow 2

omit [MeasurableSpace E] [BorelSpace E] in
theorem norm_le_lem_966 (A : ℝ) (p : E) : ‖p‖ ^ 2 ≤ 2 * A ^ 2 + 2 * IsSumPrimeExistsPred2 A p := by
  unfold IsSumPrimeExistsPred2
  nlinarith [le_max_left (‖p‖ - A) 0, norm_nonneg p, sq_nonneg (A - max (‖p‖ - A) 0)]

omit [MeasurableSpace E] [BorelSpace E] in
theorem sum_le_of_prime_lem_10 (A : ℝ) (p : E) : IsSumPrimeExistsPred2 A p ≤ 2 * A ^ 2 + 2 * ‖p‖ ^ 2 := by
  unfold IsSumPrimeExistsPred2
  rcases max_cases (‖p‖ - A) 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith [sq_nonneg (‖p‖ + A)]

theorem integrable_prop_of_cont_lem_2 {ν : Measure E} [IsFiniteMeasure ν]
    (int : Integrable (fun p => ‖p‖ ^ 2) ν) {f : E → ℝ} (hf : Continuous f) {K K' : ℝ}
    (hK : ∀ p, |f p| ≤ K + K' * ‖p‖ ^ 2) : Integrable f ν :=
  Integrable.mono' (g := fun p => K + K' * ‖p‖ ^ 2) ((integrable_const K).add (int.const_mul K'))
    hf.aestronglyMeasurable (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hK p)

theorem integrable_prop_of_norm_lem_2 {ν : Measure E} [IsFiniteMeasure ν] (int : Integrable (fun p => ‖p‖ ^ 2) ν)
    (A : ℝ) : Integrable (IsSumPrimeExistsPred2 A) ν :=
  integrable_prop_of_cont_lem_2 (K := 2 * A ^ 2) (K' := 2) int (cont_measurable_norm_le_lem A) fun p => by
    rw [abs_of_nonneg (prime_sum_le_lem_24 A p)]; exact sum_le_of_prime_lem_10 A p

theorem norm_integral_le_of_integrable_lem_2 {ν : Measure E} [IsFiniteMeasure ν]
    (int : Integrable (fun p => ‖p‖ ^ 2) ν) (A : ℝ) :
    ∫ p, ‖p‖ ^ 2 ∂ν ≤ 2 * A ^ 2 * ν.real univ + 2 * ∫ p, IsSumPrimeExistsPred2 A p ∂ν := by
  have hi : Integrable (fun p => 2 * IsSumPrimeExistsPred2 A p) ν := (integrable_prop_of_norm_lem_2 int A).const_mul 2
  have h := integral_mono (g := fun p => 2 * A ^ 2 + 2 * IsSumPrimeExistsPred2 A p) int
    ((integrable_const _).add hi) (fun p => norm_le_lem_966 A p)
  rw [integral_add (integrable_const _) hi, integral_const, integral_const_mul, smul_eq_mul] at h
  linarith

private def core_arithmetic_prop_lem_2 (L x : ℝ) : ℝ := max (-L) (min L x)

private theorem abs_le_lem_1868 {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : |core_arithmetic_prop_lem_2 L x| ≤ L :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem cont_eq_lem_256 (L : ℝ) {f : E → ℝ} (hf : Continuous f) :
    Continuous fun p => core_arithmetic_prop_lem_2 L (f p) :=
  continuous_const.max (continuous_const.min hf)

private theorem abs_integral_le_of_cont_integrable_lem {ν : Measure E} [IsFiniteMeasure ν]
    (int : Integrable (fun p => ‖p‖ ^ 2) ν) {f : E → ℝ} (hf : Continuous f) {K : ℝ}
    (hK : ∀ p, |f p| ≤ K * (1 + ‖p‖ ^ 2)) (A : ℝ) :
    |∫ p, f p ∂ν - ∫ p, core_arithmetic_prop_lem_2 (K * (1 + 2 * A ^ 2)) (f p) ∂ν| ≤ 2 * K * ∫ p, IsSumPrimeExistsPred2 A p ∂ν := by
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
  have hL : 0 ≤ K * (1 + 2 * A ^ 2) := mul_nonneg hK0 (by positivity)
  have hfi : Integrable f ν :=
    integrable_prop_of_cont_lem_2 (K := K) (K' := K) int hf fun p => by linarith [hK p]
  have hci := integrable_prop_of_cont_abs_lem (μ := ν) (cont_eq_lem_256 _ hf) fun p => abs_le_lem_1868 hL (f p)
  rw [← integral_sub hfi hci, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrable_prop_of_norm_lem_2 int A).const_mul _) (ae_of_all _ fun p => ?_)
  have h1 := abs_le.1 (hK p)
  have h2 := mul_le_mul_of_nonneg_left (norm_le_lem_966 A p) hK0
  have h3 := mul_nonneg hK0 (prime_sum_le_lem_24 A p)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> simp only [core_arithmetic_prop_lem_2, max_def, min_def] <;> split_ifs <;> nlinarith

theorem ConvexMeasureNs1630.tendsto_integral_eq_of_cont_integrable_lem_2 (h : ConvexMeasureNs1630 μ l γ)
    (int : ∀ i, Integrable (fun p => ‖p‖ ^ 2) (μ i)) (h_integrable_hyp_132 : Integrable (fun p => ‖p‖ ^ 2) γ)
    (hU : ∀ ε > 0, ∃ A, ∀ᶠ i in l, ∫ p, IsSumPrimeExistsPred2 A p ∂μ i ≤ ε) {f : E → ℝ} (hf : Continuous f) {K : ℝ}
    (hK : ∀ p, |f p| ≤ K * (1 + ‖p‖ ^ 2)) :
    Tendsto (fun i => ∫ p, f p ∂μ i) l (𝓝 (∫ p, f p ∂γ)) := by
  have hK0 : 0 ≤ K := by simpa using (abs_nonneg _).trans (hK 0)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hK1 : (0 : ℝ) < 6 * (K + 1) := by linarith
  have hδ := mul_div_cancel₀ ε hK1.ne'
  have prop_fld_1244 := div_pos hε hK1
  obtain ⟨A, hA⟩ := hU _ prop_fld_1244
  have h_mem_hyp_1718 := (h.integral_le_lem_36 (cont_measurable_norm_le_lem A) (prime_sum_le_lem_24 A)
    (fun i => integrable_prop_of_norm_lem_2 (int i) A) hA).2
  have hL : 0 ≤ K * (1 + 2 * A ^ 2) := mul_nonneg hK0 (by positivity)
  have hlim := Metric.tendsto_nhds.1 (h _ (cont_eq_lem_256 _ hf) _ fun p => abs_le_lem_1868 hL (f p))
    (ε / 3) (by positivity)
  filter_upwards [hlim, hA] with i hi h_submodule_hyp_62
  obtain ⟨e1, e2⟩ := abs_le.1 (abs_integral_le_of_cont_integrable_lem (int i) hf hK A)
  obtain ⟨matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := abs_le.1 (abs_integral_le_of_cont_integrable_lem h_integrable_hyp_132 hf hK A)
  rw [Real.dist_eq, abs_sub_lt_iff] at hi ⊢
  have mvpoly_poly_eq_lem_1986 := mul_le_mul_of_nonneg_left h_submodule_hyp_62 (by linarith : (0 : ℝ) ≤ 2 * K)
  have polynomial_rings_eq_lem_4406 := mul_le_mul_of_nonneg_left h_mem_hyp_1718 (by linarith : (0 : ℝ) ≤ 2 * K)
  constructor <;> linarith

omit [l.NeBot] in
private theorem cont_abs_le_of_closed_lem_2 {F G : Set E} (hF : IsClosed F) (hG : IsOpen G)
    (h : F ⊆ G) : ∃ f : E → ℝ, Continuous f ∧ (∀ z, |f z| ≤ 1) ∧
      ∀ (ν : Measure E) [IsFiniteMeasure ν], ν.real F ≤ ∫ z, f z ∂ν ∧ ∫ z, f z ∂ν ≤ ν.real G := by
  obtain ⟨f, h0, h1, matrix_linear_le_lem_662⟩ := exists_continuous_zero_one_of_isClosed hG.isClosed_compl hF
    (disjoint_compl_left_iff_subset.2 h)
  have hlo : F.indicator 1 ≤ ⇑f := indicator_le' (fun z hz => by simp [h1 hz]) fun z _ => (matrix_linear_le_lem_662 z).1
  have hhi : ⇑f ≤ G.indicator 1 := le_indicator (fun z _ => (matrix_linear_le_lem_662 z).2) fun z hz => (h0 hz).le
  have hb : ∀ z, |f z| ≤ 1 := fun z => abs_le.2 ⟨by linarith [(matrix_linear_le_lem_662 z).1], (matrix_linear_le_lem_662 z).2⟩
  refine ⟨f, f.continuous, hb, fun ν _ => ?_⟩
  have hfi : Integrable f ν := integrable_prop_of_cont_abs_lem f.continuous hb
  rw [← integral_indicator_one hF.measurableSet, ← integral_indicator_one hG.measurableSet]
  exact ⟨integral_mono ((integrable_const (1 : ℝ)).indicator hF.measurableSet) hfi hlo,
    integral_mono hfi ((integrable_const (1 : ℝ)).indicator hG.measurableSet) hhi⟩

theorem ConvexMeasureNs1630.tendsto_le_of_closed_lem (h : ConvexMeasureNs1630 μ l γ) {F G : Set E} (hF : IsClosed F)
    (hG : IsOpen G) (hFG : F ⊆ G) :
    (∀ v, Tendsto (fun i => (μ i).real F) l (𝓝 v) → v ≤ γ.real G) ∧
      ∀ (g : I → ℝ) v, Tendsto g l (𝓝 v) → (∀ i, (μ i).real G ≤ g i) → γ.real F ≤ v := by
  obtain ⟨f, hf, hb, hν⟩ := cont_abs_le_of_closed_lem_2 hF hG hFG
  have ht := h f hf 1 hb
  refine ⟨fun v core_arithmetic_eq_lem_15176 => ?_, fun g v hg h_le_hyp_13138 => ?_⟩
  · exact (le_of_tendsto_of_tendsto' core_arithmetic_eq_lem_15176 ht fun i => (hν (μ i)).1).trans (hν γ).2
  · exact (hν γ).1.trans (le_of_tendsto_of_tendsto' ht hg fun i => (hν (μ i)).2.trans (h_le_hyp_13138 i))

end PlacedTensorLiouville
