module
public import Proofs.Measure.MeasureGaloisNumberField342
public import Proofs.Measure.MeasurableMeasureIntegrable152

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624.MeasurableMeasureNs117
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] in
theorem aux_eq_lem_1373 (x y : ν) (hxy : x ≠ y) : aux_sym_6703 x y hxy none = x := rfl

omit [Fintype ν] in
theorem aux_eq_lem_14598 (x y : ν) (hxy : x ≠ y) (u : Unit) : aux_sym_6703 x y hxy (some (.inr u)) = y := rfl

theorem aux_lt_lem_1321 {g : aux_sym_6503} (S : AuxNs38 g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i) (m : ℕ) :
    S.aux_sym_3831 m μ = if m < S.f i then S.φ i else 0 := by
  unfold AuxNs38.aux_sym_3831
  rw [Finset.sum_eq_single i]
  · simp [hμ]
  · intro j _ hji
    have hj : μ ∉ g.aux_sym_2084 j := fun h => Set.disjoint_left.mp (AuxNs589.aux_lem_23971 g hji) h hμ
    simp [hj]
  · intro h
    exact absurd (Finset.mem_range.mpr hi) h

theorem aux_eq_zero_lem_1740 {g : aux_sym_6503} (S : AuxNs38 g) {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.aux_sym_2084 i) (m : ℕ) :
    S.aux_sym_3831 m μ = 0 := by
  unfold AuxNs38.aux_sym_3831
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [hμ i (Finset.mem_range.mp hi)]

theorem aux_lt_lem_965 {g : aux_sym_6503} (S : AuxNs38 g) {i : ℕ} (hi : i < g.K) {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i)
    (h1 : S.φ i = 1) (m : ℕ) : (S.aux_sym_3831 m μ : ℝ) = if m < S.f i then 1 else 0 := by
  rw [aux_lt_lem_1321 S hi hμ, h1]
  split_ifs <;> simp

theorem measurable_lem_25 {g : aux_sym_6503} (S : AuxNs38 g) (m : ℕ) : Measurable fun μ => (S.aux_sym_3831 m μ : ℝ) := by
  apply measurable_coe_nnreal_real.comp
  show Measurable fun μ => ∑ i ∈ Finset.range g.K, (if m < S.f i then S.φ i * (g.aux_sym_2084 i).indicator 1 μ else 0)
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hc : m < S.f i
  · simp only [hc, ite_true]
    exact measurable_const.mul (measurable_one.indicator (by unfold aux_sym_6503.aux_sym_2084; exact measurableSet_Ioc))
  · simp only [hc, ite_false]
    exact measurable_const

theorem aux_le_lem_202 {g : aux_sym_6503} {A B : AuxNs38 g} {lo hi : ℝ} (hD : auxDef_487 A B lo hi) {i : ℕ} {μ : ℝ}
    (hμ : μ ∈ g.aux_sym_2084 i) (aux_sym_8036 : A.f i ≠ B.f i) : lo < μ ∧ μ ≤ hi := by
  obtain ⟨h1, h2⟩ := (hD i).2.2.2 aux_sym_8036
  have hμ' := hμ
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hμ'
  unfold expDef_47 at h1 h2
  push_cast at h2
  exact ⟨lt_of_le_of_lt h1 hμ'.1, hμ'.2.trans h2⟩

theorem aux_sym_5858 {g : aux_sym_6503} {A B : AuxNs38 g} {lo hi : ℝ} (hD : auxDef_487 A B lo hi) (hφ : ∀ i, A.φ i = 1)
    (m : ℕ) (μ : ℝ) :
    (A.aux_sym_3831 m μ : ℝ) - B.aux_sym_3831 m μ = 0 ∨
      ∃ i < g.K, μ ∈ g.aux_sym_2084 i ∧ A.f i ≠ B.f i ∧ (A.aux_sym_3831 m μ : ℝ) - B.aux_sym_3831 m μ = 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i, h_step_47289, hμ⟩ := h
    obtain ⟨h_step_3547, h2, h3, -⟩ := hD i
    rw [aux_lt_lem_965 A h_step_47289 hμ (hφ i), aux_lt_lem_965 B h_step_47289 hμ (by rw [← h_step_3547]; exact hφ i)]
    by_cases hA : m < A.f i
    · by_cases aux_sym_6184 : m < B.f i
      · left; simp [hA, aux_sym_6184]
      · right; exact ⟨i, h_step_47289, hμ, by omega, by simp [hA, aux_sym_6184]⟩
    · have aux_sym_6184 : ¬ m < B.f i := by omega
      left; simp [hA, aux_sym_6184]
  · push Not at h
    left; simp [aux_eq_zero_lem_1740 A h, aux_eq_zero_lem_1740 B h]

theorem indicator_le_lem_9 {g : aux_sym_6503} {A B : AuxNs38 g} {lo hi aux_sym_998 : ℝ} (hD : auxDef_487 A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (h_step_5902 : 0 ≤ aux_sym_998) (m : ℕ) (μ : ℝ) :
    0 ≤ aux_sym_998 * ((A.aux_sym_3831 m μ : ℝ) - B.aux_sym_3831 m μ) ∧
      aux_sym_998 * ((A.aux_sym_3831 m μ : ℝ) - B.aux_sym_3831 m μ) ≤ (Set.Ioc lo hi).indicator (fun _ => aux_sym_998) μ := by
  rcases aux_sym_5858 hD hφ m μ with h0 | ⟨i, -, hμ, aux_sym_8036, h1⟩
  · rw [h0, mul_zero]
    exact ⟨le_rfl, Set.indicator_nonneg (fun _ _ => h_step_5902) μ⟩
  · have hw := aux_le_lem_202 hD hμ aux_sym_8036
    rw [h1, mul_one, Set.indicator_of_mem (show μ ∈ Set.Ioc lo hi from ⟨hw.1, hw.2⟩)]
    exact ⟨h_step_5902, le_rfl⟩

theorem finset_indicator_le_lem_3 {g : aux_sym_6503} {A B : AuxNs38 g} {lo hi aux_sym_998 : ℝ} (hD : auxDef_487 A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (h_step_5902 : 0 ≤ aux_sym_998) (n : ℕ) (μ : ℝ) :
    ∑ m ∈ Finset.range n, aux_sym_998 * ((A.aux_sym_3831 m μ : ℝ) - B.aux_sym_3831 m μ) ≤
      (Set.Ioc lo hi).indicator (fun _ => aux_sym_998) μ := by
  by_cases hμ : ∃ i < g.K, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i, h_step_47289, h_step_27829⟩ := hμ
    obtain ⟨h_step_3547, h2, h3, -⟩ := hD i
    have hAv := aux_lt_lem_965 A h_step_47289 h_step_27829 (hφ i)
    have h_step_28211 := aux_lt_lem_965 B h_step_47289 h_step_27829 (by rw [← h_step_3547]; exact hφ i)
    by_cases he : A.f i = B.f i
    · have h0 : ∀ m, aux_sym_998 * ((A.aux_sym_3831 m μ : ℝ) - B.aux_sym_3831 m μ) = 0 := fun m => by simp [hAv, h_step_28211, he]
      simp only [h0, Finset.sum_const_zero]
      exact Set.indicator_nonneg (fun _ _ => h_step_5902) μ
    · have hw := aux_le_lem_202 hD h_step_27829 he
      rw [Set.indicator_of_mem (show μ ∈ Set.Ioc lo hi from ⟨hw.1, hw.2⟩)]
      calc ∑ m ∈ Finset.range n, aux_sym_998 * ((A.aux_sym_3831 m μ : ℝ) - B.aux_sym_3831 m μ)
          ≤ ∑ m ∈ Finset.range n, aux_sym_998 * (if m = B.f i then 1 else 0) := by
            refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ h_step_5902
            rw [hAv, h_step_28211]
            split_ifs <;> first | (norm_num; done) | (exfalso; omega)
        _ ≤ aux_sym_998 := by
            rw [← Finset.mul_sum, Finset.sum_ite_eq']
            split_ifs <;> simp [h_step_5902]
  · push Not at hμ
    simp only [aux_eq_zero_lem_1740 A hμ, aux_eq_zero_lem_1740 B hμ, NNReal.coe_zero, sub_self, mul_zero,
      Finset.sum_const_zero]
    exact Set.indicator_nonneg (fun _ _ => h_step_5902) μ

theorem integral_finset_le_lem_7 {g : aux_sym_6503} {A B : AuxNs38 g} {lo hi aux_sym_998 : ℝ} (hD : auxDef_487 A B lo hi)
    (hφ : ∀ i, A.φ i = 1) (h_step_5902 : 0 ≤ aux_sym_998) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (n : ℕ) :
    ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), aux_sym_998 * ((A.aux_sym_3831 m μ : ℝ) - B.aux_sym_3831 m μ) ≤ aux_sym_998 * hi := by
  have h_step_13974 : Integrable ((Set.Ioc lo hi).indicator fun _ => aux_sym_998) := by
    have hc : IntegrableOn (fun _ : ℝ => aux_sym_998) (Set.Ioc lo hi) :=
      (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact hc.integrable_indicator measurableSet_Ioc
  have hI : ∀ m, Integrable (fun μ => aux_sym_998 * ((A.aux_sym_3831 m μ : ℝ) - B.aux_sym_3831 m μ)) (volume.restrict (Set.Ioi 0)) :=
    fun m => Integrable.mono' h_step_13974.restrict
      (measurable_const.mul ((measurable_lem_25 A m).sub (measurable_lem_25 B m))).aestronglyMeasurable
      (ae_of_all _ fun μ => by
        rw [Real.norm_of_nonneg (indicator_le_lem_9 hD hφ h_step_5902 m μ).1]
        exact (indicator_le_lem_9 hD hφ h_step_5902 m μ).2)
  rw [← integral_finsetSum _ fun m _ => hI m]
  calc ∫ μ in Set.Ioi (0 : ℝ), ∑ m ∈ Finset.range n, aux_sym_998 * ((A.aux_sym_3831 m μ : ℝ) - B.aux_sym_3831 m μ)
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc lo hi).indicator (fun _ => aux_sym_998) μ :=
        integral_mono (integrable_finsetSum _ fun m _ => hI m) h_step_13974.restrict
          (fun μ => finset_indicator_le_lem_3 hD hφ h_step_5902 n μ)
    _ ≤ ∫ μ, (Set.Ioc lo hi).indicator (fun _ => aux_sym_998) μ :=
        setIntegral_le_integral h_step_13974 (ae_of_all _ fun μ => Set.indicator_nonneg (fun _ _ => h_step_5902) μ)
    _ ≤ aux_sym_998 * hi := by
        rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul, measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal', mul_comm]
        exact mul_le_mul_of_nonneg_left (max_le (by linarith) hhi) h_step_5902

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {aux_sym_998 : ℝ}
  {aux_sym_7877 : AuxNs4655 w sc g c (aux_sym_1782 x y) Unit (auxDef_5664 w aux_sym_4014 x y) (aux_sym_8728 w.D (aux_sym_4014 y)) (aux_sym_4014 x) (auxDef_7490 aux_sym_4014 x y)}

variable {lo hi : ℝ}

theorem aux_ne_zero_lem_215 (h : auxDef_6478 (g := g) a x y τ lo hi) (hT : 1 ≤ sc.T) (hlo : g.β ≤ lo) (h_step_5902 : g.β ≤ aux_sym_998)
    (h_step_32047 : aux_sym_998 ≤ lo ∨ aux_sym_998 = g.β) :
    ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ aux_sym_998 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ aux_sym_998 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ := by
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  intro m μ aux_sym_8036
  rw [hA τ, hB τ] at aux_sym_8036 ⊢
  rcases aux_sym_5858 hD hφ m μ with h0 | ⟨i, -, hμ, hne', h1⟩
  · exact absurd h0 aux_sym_8036
  · rw [h1, mul_one]
    have hw := aux_le_lem_202 hD hμ hne'
    have h_step_35338 : aux_sym_998 ≤ lo := h_step_32047.elim id fun e => by rw [e]; exact hlo
    exact ⟨(div_le_self g.fld_2271.le (one_le_pow₀ hT)).trans h_step_5902, h_step_35338.trans hw.1.le⟩

theorem aux_lem_14274 (h_step_49945 : algHomNnrealDef_12 x y hxy X a τ aux_sym_998 aux_sym_7877) (h : auxDef_6478 (g := g) a x y τ lo hi) : aux_sym_7877.AuxNs6111 lo hi := by
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := h_step_49945
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  intro m μ aux_sym_8036
  simp only [ha, hτ, aux_eq_lem_1373, aux_eq_lem_14598, hA, hB] at aux_sym_8036
  rcases aux_sym_5858 hD hφ m μ with h0 | ⟨i, -, hμ, hne', -⟩
  · exact absurd h0 aux_sym_8036
  · exact (aux_le_lem_202 hD hμ hne').imp le_of_lt id

theorem aux_sym_7876 (h_step_49945 : algHomNnrealDef_12 x y hxy X a τ aux_sym_998 aux_sym_7877) (h : auxDef_6478 (g := g) a x y τ lo hi)
    (hlo : 0 ≤ lo ∧ 0 ≤ hi) : aux_sym_7877.D₁ ≤ aux_sym_7877.aux_sym_998 * hi := by
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := h_step_49945
  obtain ⟨A, B, hA, hB, -, hφ, hD⟩ := h
  have h_step_47831 : 0 ≤ aux_sym_7877.aux_sym_998 := g.fld_2271.le.trans aux_sym_7877.fld_529
  have hb : ∀ m μ, ((aux_sym_7877.b (none, aux_sym_7877.τ) m μ : ℝ) - aux_sym_7877.b (some (.inr aux_sym_7877.j), aux_sym_7877.τ) m μ) =
      aux_sym_7877.aux_sym_998 * (((A τ).aux_sym_3831 m μ : ℝ) - (B τ).aux_sym_3831 m μ) := by
    intro m μ
    simp only [AuxNs4655.b, ha, hτ, aux_eq_lem_1373, aux_eq_lem_14598, hA, hB, NNReal.coe_mul,
      Real.coe_toNNReal _ h_step_47831]
    ring
  unfold AuxNs4655.D₁ integralNnrealFinsetDef_2
  simp only [hb]
  exact integral_finset_le_lem_7 hD hφ h_step_47831 hlo.1 hlo.2 sc.n

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624.MeasurableMeasureNs117
