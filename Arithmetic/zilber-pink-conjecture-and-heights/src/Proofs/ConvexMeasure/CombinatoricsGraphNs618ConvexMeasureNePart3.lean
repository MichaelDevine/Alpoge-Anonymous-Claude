module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs706
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618DisjointSum

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150.ConvexMeasureNs2108
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] in
theorem convex_measure_ne_lem_6 (x y : ν) (hxy : x ≠ y) : IsCoreArithmeticExistsPred320 x y hxy none = x := rfl

omit [Fintype ν] in
theorem core_arithmetic_eq_lem_22644 (x y : ν) (hxy : x ≠ y) (u : Unit) : IsCoreArithmeticExistsPred320 x y hxy (some (.inr u)) = y := rfl

theorem convex_measure_lt_lem_402 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.absDef_114 i) (m : ℕ) :
    S.convex_measure_eq_lem_2594 m μ = if m < S.f i then S.φ i else 0 := by
  unfold WittSubspaceNs8.convex_measure_eq_lem_2594
  rw [Finset.sum_eq_single i]
  · simp [hμ]
  · intro j _ hji
    have hj : μ ∉ g.absDef_114 j := fun h => Set.disjoint_left.mp (ConvexMeasureNs130.disjoint_le_lem_14 g hji) h hμ
    simp [hj]
  · intro h
    exact absurd (Finset.mem_range.mpr hi) h

theorem convex_measure_eq_zero_lem_910 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.absDef_114 i) (m : ℕ) :
    S.convex_measure_eq_lem_2594 m μ = 0 := by
  unfold WittSubspaceNs8.convex_measure_eq_lem_2594
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [hμ i (Finset.mem_range.mp hi)]

theorem convex_measure_lt_lem_290 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.absDef_114 i)
    (h1 : S.φ i = 1) (m : ℕ) : (S.convex_measure_eq_lem_2594 m μ : ℝ) = if m < S.f i then 1 else 0 := by
  rw [convex_measure_lt_lem_402 S hi hμ, h1]
  split_ifs <;> simp

theorem measurable_exp_mono_le_lem {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) (m : ℕ) : Measurable fun μ => (S.convex_measure_eq_lem_2594 m μ : ℝ) := by
  apply measurable_coe_nnreal_real.comp
  show Measurable fun μ => ∑ i ∈ Finset.range g.K, (if m < S.f i then S.φ i * (g.absDef_114 i).indicator 1 μ else 0)
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hc : m < S.f i
  · simp only [hc, ite_true]
    exact measurable_const.mul (measurable_one.indicator (by unfold CoreArithmeticNs2422.absDef_114; exact measurableSet_Ioc))
  · simp only [hc, ite_false]
    exact measurable_const

theorem convex_measure_le_lem_84 {g : CoreArithmeticNs2422} {A B : WittSubspaceNs8 g} {lo hi : ℝ} (hD : IsArtinGaloisNePred A B lo hi) {i : ℕ} {μ : ℝ}
    (hμ : μ ∈ g.absDef_114 i) (coeff_ne_zero_of_val_lem : A.f i ≠ B.f i) : lo < μ ∧ μ ≤ hi := by
  obtain ⟨h1, h2⟩ := (hD i).2.2.2 coeff_ne_zero_of_val_lem
  have hμ' := hμ
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hμ'
  unfold expDef_36 at h1 h2
  push_cast at h2
  exact ⟨lt_of_le_of_lt h1 hμ'.1, hμ'.2.trans h2⟩

theorem convex_measure_exists_lem_284 {g : CoreArithmeticNs2422} {A B : WittSubspaceNs8 g} {lo hi : ℝ} (hD : IsArtinGaloisNePred A B lo hi) (hφ : ∀ i, A.φ i = 1)
    (m : ℕ) (μ : ℝ) :
    (A.convex_measure_eq_lem_2594 m μ : ℝ) - B.convex_measure_eq_lem_2594 m μ = 0 ∨
      ∃ i < g.K, μ ∈ g.absDef_114 i ∧ A.f i ≠ B.f i ∧ (A.convex_measure_eq_lem_2594 m μ : ℝ) - B.convex_measure_eq_lem_2594 m μ = 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.absDef_114 i
  · obtain ⟨i, h_step_hyp_53404, hμ⟩ := h
    obtain ⟨h_step_hyp_4032, h2, h3, -⟩ := hD i
    rw [convex_measure_lt_lem_290 A h_step_hyp_53404 hμ (hφ i), convex_measure_lt_lem_290 B h_step_hyp_53404 hμ (by rw [← h_step_hyp_4032]; exact hφ i)]
    by_cases hA : m < A.f i
    · by_cases val_fld_3706 : m < B.f i
      · left; simp [hA, val_fld_3706]
      · right; exact ⟨i, h_step_hyp_53404, hμ, by omega, by simp [hA, val_fld_3706]⟩
    · have val_fld_3706 : ¬ m < B.f i := by omega
      left; simp [hA, val_fld_3706]
  · push Not at h
    left; simp [convex_measure_eq_zero_lem_910 A h, convex_measure_eq_zero_lem_910 B h]

theorem convex_measure_le_lem_3240 {g : CoreArithmeticNs2422} {A B : WittSubspaceNs8 g} {lo hi MatrixLinearNs298 : ℝ} (hD : IsArtinGaloisNePred A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (h_measurable_hyp_14 : 0 ≤ MatrixLinearNs298) (m : ℕ) (μ : ℝ) :
    0 ≤ MatrixLinearNs298 * ((A.convex_measure_eq_lem_2594 m μ : ℝ) - B.convex_measure_eq_lem_2594 m μ) ∧
      MatrixLinearNs298 * ((A.convex_measure_eq_lem_2594 m μ : ℝ) - B.convex_measure_eq_lem_2594 m μ) ≤ (Set.Ioc lo hi).indicator (fun _ => MatrixLinearNs298) μ := by
  rcases convex_measure_exists_lem_284 hD hφ m μ with h0 | ⟨i, -, hμ, coeff_ne_zero_of_val_lem, h1⟩
  · rw [h0, mul_zero]
    exact ⟨le_rfl, Set.indicator_nonneg (fun _ _ => h_measurable_hyp_14) μ⟩
  · have hw := convex_measure_le_lem_84 hD hμ coeff_ne_zero_of_val_lem
    rw [h1, mul_one, Set.indicator_of_mem (show μ ∈ Set.Ioc lo hi from ⟨hw.1, hw.2⟩)]
    exact ⟨h_measurable_hyp_14, le_rfl⟩

theorem sum_le_lem_1172 {g : CoreArithmeticNs2422} {A B : WittSubspaceNs8 g} {lo hi MatrixLinearNs298 : ℝ} (hD : IsArtinGaloisNePred A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (h_measurable_hyp_14 : 0 ≤ MatrixLinearNs298) (n : ℕ) (μ : ℝ) :
    ∑ m ∈ Finset.range n, MatrixLinearNs298 * ((A.convex_measure_eq_lem_2594 m μ : ℝ) - B.convex_measure_eq_lem_2594 m μ) ≤
      (Set.Ioc lo hi).indicator (fun _ => MatrixLinearNs298) μ := by
  by_cases hμ : ∃ i < g.K, μ ∈ g.absDef_114 i
  · obtain ⟨i, h_step_hyp_53404, h_step_hyp_31552⟩ := hμ
    obtain ⟨h_step_hyp_4032, h2, h3, -⟩ := hD i
    have hAv := convex_measure_lt_lem_290 A h_step_hyp_53404 h_step_hyp_31552 (hφ i)
    have h_step_hyp_31994 := convex_measure_lt_lem_290 B h_step_hyp_53404 h_step_hyp_31552 (by rw [← h_step_hyp_4032]; exact hφ i)
    by_cases he : A.f i = B.f i
    · have h0 : ∀ m, MatrixLinearNs298 * ((A.convex_measure_eq_lem_2594 m μ : ℝ) - B.convex_measure_eq_lem_2594 m μ) = 0 := fun m => by simp [hAv, h_step_hyp_31994, he]
      simp only [h0, Finset.sum_const_zero]
      exact Set.indicator_nonneg (fun _ _ => h_measurable_hyp_14) μ
    · have hw := convex_measure_le_lem_84 hD h_step_hyp_31552 he
      rw [Set.indicator_of_mem (show μ ∈ Set.Ioc lo hi from ⟨hw.1, hw.2⟩)]
      calc ∑ m ∈ Finset.range n, MatrixLinearNs298 * ((A.convex_measure_eq_lem_2594 m μ : ℝ) - B.convex_measure_eq_lem_2594 m μ)
          ≤ ∑ m ∈ Finset.range n, MatrixLinearNs298 * (if m = B.f i then 1 else 0) := by
            refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ h_measurable_hyp_14
            rw [hAv, h_step_hyp_31994]
            split_ifs <;> first | (norm_num; done) | (exfalso; omega)
        _ ≤ MatrixLinearNs298 := by
            rw [← Finset.mul_sum, Finset.sum_ite_eq']
            split_ifs <;> simp [h_measurable_hyp_14]
  · push Not at hμ
    simp only [convex_measure_eq_zero_lem_910 A hμ, convex_measure_eq_zero_lem_910 B hμ, NNReal.coe_zero, sub_self, mul_zero,
      Finset.sum_const_zero]
    exact Set.indicator_nonneg (fun _ _ => h_measurable_hyp_14) μ

theorem sum_integral_le_lem_18 {g : CoreArithmeticNs2422} {A B : WittSubspaceNs8 g} {lo hi MatrixLinearNs298 : ℝ} (hD : IsArtinGaloisNePred A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (h_measurable_hyp_14 : 0 ≤ MatrixLinearNs298) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (n : ℕ) :
    ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), MatrixLinearNs298 * ((A.convex_measure_eq_lem_2594 m μ : ℝ) - B.convex_measure_eq_lem_2594 m μ) ≤ MatrixLinearNs298 * hi := by
  have h_exists_hyp_126 : Integrable ((Set.Ioc lo hi).indicator fun _ => MatrixLinearNs298) := by
    have hc : IntegrableOn (fun _ : ℝ => MatrixLinearNs298) (Set.Ioc lo hi) :=
      (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact hc.integrable_indicator measurableSet_Ioc
  have hI : ∀ m, Integrable (fun μ => MatrixLinearNs298 * ((A.convex_measure_eq_lem_2594 m μ : ℝ) - B.convex_measure_eq_lem_2594 m μ)) (volume.restrict (Set.Ioi 0)) :=
    fun m => Integrable.mono' h_exists_hyp_126.restrict
      (measurable_const.mul ((measurable_exp_mono_le_lem A m).sub (measurable_exp_mono_le_lem B m))).aestronglyMeasurable
      (ae_of_all _ fun μ => by
        rw [Real.norm_of_nonneg (convex_measure_le_lem_3240 hD hφ h_measurable_hyp_14 m μ).1]
        exact (convex_measure_le_lem_3240 hD hφ h_measurable_hyp_14 m μ).2)
  rw [← integral_finsetSum _ fun m _ => hI m]
  calc ∫ μ in Set.Ioi (0 : ℝ), ∑ m ∈ Finset.range n, MatrixLinearNs298 * ((A.convex_measure_eq_lem_2594 m μ : ℝ) - B.convex_measure_eq_lem_2594 m μ)
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc lo hi).indicator (fun _ => MatrixLinearNs298) μ :=
        integral_mono (integrable_finsetSum _ fun m _ => hI m) h_exists_hyp_126.restrict
          (fun μ => sum_le_lem_1172 hD hφ h_measurable_hyp_14 n μ)
    _ ≤ ∫ μ, (Set.Ioc lo hi).indicator (fun _ => MatrixLinearNs298) μ :=
        setIntegral_le_integral h_exists_hyp_126 (ae_of_all _ fun μ => Set.indicator_nonneg (fun _ _ => h_measurable_hyp_14) μ)
    _ ≤ MatrixLinearNs298 * hi := by
        rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal', mul_comm]
        exact mul_le_mul_of_nonneg_left (max_le (by linarith) hhi) h_measurable_hyp_14

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {MatrixLinearNs298 : ℝ}
  {MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c (CoreArithmeticNs706 x y) Unit (ArtinGaloisStruct256 w AlgebraicNumbers x y) (convexMeasureDef_696 w.D (AlgebraicNumbers y)) (AlgebraicNumbers x) (coreArithmeticDef_1582 AlgebraicNumbers x y)}

variable {lo hi : ℝ}

theorem convex_measure_ne_zero_lem_26 (h : IsArtinGaloisEqPred1026 (g := g) a x y τ lo hi) (hT : 1 ≤ sc.T) (hlo : g.β ≤ lo) (h_measurable_hyp_14 : g.β ≤ MatrixLinearNs298)
    (h_eq_hyp_5570 : MatrixLinearNs298 ≤ lo ∨ MatrixLinearNs298 = g.β) :
    ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ MatrixLinearNs298 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ MatrixLinearNs298 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ := by
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  intro m μ coeff_ne_zero_of_val_lem
  rw [hA τ, hB τ] at coeff_ne_zero_of_val_lem ⊢
  rcases convex_measure_exists_lem_284 hD hφ m μ with h0 | ⟨i, -, hμ, hne', h1⟩
  · exact absurd h0 coeff_ne_zero_of_val_lem
  · rw [h1, mul_one]
    have hw := convex_measure_le_lem_84 hD hμ hne'
    have h_le_hyp_9896 : MatrixLinearNs298 ≤ lo := h_eq_hyp_5570.elim id fun e => by rw [e]; exact hlo
    exact ⟨(div_le_self g.val_fld_5168.le (one_le_pow₀ hT)).trans h_measurable_hyp_14, h_le_hyp_9896.trans hw.1.le⟩

theorem convex_measure_eq_lem_3236 (h_step_hyp_56438 : IsArtinGaloisPropPred126 x y hxy X a τ MatrixLinearNs298 MatrixLinearNs2022) (h : IsArtinGaloisEqPred1026 (g := g) a x y τ lo hi) : MatrixLinearNs2022.ConvexMeasureNs1968 lo hi := by
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := h_step_hyp_56438
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  intro m μ coeff_ne_zero_of_val_lem
  simp only [ha, hτ, convex_measure_ne_lem_6, core_arithmetic_eq_lem_22644, hA, hB] at coeff_ne_zero_of_val_lem
  rcases convex_measure_exists_lem_284 hD hφ m μ with h0 | ⟨i, -, hμ, hne', -⟩
  · exact absurd h0 coeff_ne_zero_of_val_lem
  · exact (convex_measure_le_lem_84 hD hμ hne').imp le_of_lt id

theorem convex_measure_le_lem_3100 (h_step_hyp_56438 : IsArtinGaloisPropPred126 x y hxy X a τ MatrixLinearNs298 MatrixLinearNs2022) (h : IsArtinGaloisEqPred1026 (g := g) a x y τ lo hi)
    (hlo : 0 ≤ lo ∧ 0 ≤ hi) : MatrixLinearNs2022.D₁ ≤ MatrixLinearNs2022.MatrixLinearNs298 * hi := by
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := h_step_hyp_56438
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  have h_le_hyp_13260 : 0 ≤ MatrixLinearNs2022.MatrixLinearNs298 := g.val_fld_5168.le.trans MatrixLinearNs2022.prop_fld_398
  have hb : ∀ m μ, ((MatrixLinearNs2022.b (none, MatrixLinearNs2022.τ) m μ : ℝ) - MatrixLinearNs2022.b (some (.inr MatrixLinearNs2022.j), MatrixLinearNs2022.τ) m μ) =
      MatrixLinearNs2022.MatrixLinearNs298 * (((A τ).convex_measure_eq_lem_2594 m μ : ℝ) - (B τ).convex_measure_eq_lem_2594 m μ) := by
    intro m μ
    simp only [ArtinGaloisNs2146.b, ha, hτ, convex_measure_ne_lem_6, core_arithmetic_eq_lem_22644, hA, hB, NNReal.coe_mul,
      Real.coe_toNNReal _ h_le_hyp_13260]
    ring
  unfold ArtinGaloisNs2146.D₁ sumIntegralDef_2
  simp only [hb]
  exact sum_integral_le_lem_18 hD hφ h_le_hyp_13260 hlo.1 hlo.2 sc.n

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150.ConvexMeasureNs2108
