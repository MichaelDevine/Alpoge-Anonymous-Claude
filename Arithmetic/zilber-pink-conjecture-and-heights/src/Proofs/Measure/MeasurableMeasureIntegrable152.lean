module
public import Proofs.Measure.MeasurableMeasureZmod67
public import Proofs.Measure.MeasureExpNnreal6
public import Proofs.Measure.MeasurableMeasureIntegrable163

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators
namespace aux_sym_9833
namespace AuxNs589

def finsetIndicatorSumDef_3 (g : aux_sym_6503) (u : ℕ → ℝ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range g.K, u i * (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ) μ

theorem aux_lem_23971 (g : aux_sym_6503) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.aux_sym_2084 i) (g.aux_sym_2084 j) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [Set.disjoint_left]
    intro μ hi hj
    have h1 : g.β * Real.exp ((i + 1 : ℝ) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) := by
      have : ((i : ℝ) + 1) ≤ j := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this g.fld_2681.le)) g.fld_2271.le
    simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hi hj
    linarith [hi.2, hj.1]
  · rw [Set.disjoint_left]
    intro μ hi hj
    have h1 : g.β * Real.exp ((j + 1 : ℝ) * g.η) ≤ g.β * Real.exp ((i : ℝ) * g.η) := by
      have : ((j : ℝ) + 1) ≤ i := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this g.fld_2681.le)) g.fld_2271.le
    simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hi hj
    linarith [hj.2, hi.1]

theorem indicator_eq_lem_9 (g : aux_sym_6503) (i j : ℕ) (μ : ℝ) :
    (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ) μ * (g.aux_sym_2084 j).indicator (1 : ℝ → ℝ) μ =
      if i = j then (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ) μ else 0 := by
  split_ifs with h
  · subst h
    by_cases h1 : μ ∈ g.aux_sym_2084 i <;> simp [h1]
  · have hd := aux_lem_23971 g h
    by_cases h1 : μ ∈ g.aux_sym_2084 i
    · have h2 : μ ∉ g.aux_sym_2084 j := Set.disjoint_left.mp hd h1
      simp [h1, h2]
    · simp [h1]

theorem aux_eq_lem_1431 (g : aux_sym_6503) (u v : ℕ → ℝ) (μ : ℝ) :
    finsetIndicatorSumDef_3 g u μ * finsetIndicatorSumDef_3 g v μ = finsetIndicatorSumDef_3 g (fun i => u i * v i) μ := by
  unfold finsetIndicatorSumDef_3
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : ∀ j ∈ Finset.range g.K, u i * (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ) μ *
      (v j * (g.aux_sym_2084 j).indicator (1 : ℝ → ℝ) μ) =
      if i = j then u i * v i * (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ) μ else 0 := by
    intro j _
    have := indicator_eq_lem_9 g i j μ
    split_ifs with h
    · subst h
      simp only [ite_true] at this
      calc u i * (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ) μ * (v i * (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ) μ)
          = u i * v i * ((g.aux_sym_2084 i).indicator (1 : ℝ → ℝ) μ * (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ) μ) := by ring
        _ = u i * v i * (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ) μ := by rw [this]
    · simp only [h, ite_false] at this
      calc u i * (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ) μ * (v j * (g.aux_sym_2084 j).indicator (1 : ℝ → ℝ) μ)
          = u i * v j * ((g.aux_sym_2084 i).indicator (1 : ℝ → ℝ) μ * (g.aux_sym_2084 j).indicator (1 : ℝ → ℝ) μ) := by ring
        _ = 0 := by rw [this, mul_zero]
  rw [Finset.sum_congr rfl this]
  simp [Finset.sum_ite_eq, hi]


theorem exp_lt_lem_21 (g : aux_sym_6503) (i : ℕ) : 0 < g.β * Real.exp ((i : ℝ) * g.η) :=
  mul_pos g.fld_2271 (Real.exp_pos _)

theorem exp_le_lem_327 (g : aux_sym_6503) (i : ℕ) :
    g.β * Real.exp ((i : ℝ) * g.η) ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [g.fld_2681])) g.fld_2271.le

theorem indicator_eq_lem_4 (g : aux_sym_6503) (i : ℕ) :
    (fun μ : ℝ => (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ) μ / μ) = (g.aux_sym_2084 i).indicator (fun μ => μ⁻¹) := by
  ext μ
  by_cases h : μ ∈ g.aux_sym_2084 i <;> simp [h]

theorem integrable_lem_78 (g : aux_sym_6503) (i : ℕ) : IntegrableOn (fun μ : ℝ => μ⁻¹) (g.aux_sym_2084 i) := by
  have hlo := exp_lt_lem_21 g i
  have hc : ContinuousOn (fun μ : ℝ => μ⁻¹)
      (Set.Icc (g.β * Real.exp ((i : ℝ) * g.η)) (g.β * Real.exp (((i : ℝ) + 1) * g.η))) := by
    apply ContinuousOn.inv₀ continuousOn_id
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le hlo hx.1)
  have := hc.integrableOn_Icc (μ := volume)
  refine this.mono_set ?_
  intro x hx
  simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hx
  exact ⟨hx.1.le, hx.2⟩

theorem integrable_indicator_lem_4 (g : aux_sym_6503) (i : ℕ) :
    IntegrableOn (fun μ : ℝ => (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
  rw [indicator_eq_lem_4]
  exact ((integrable_lem_78 g i).integrable_indicator measurableSet_Ioc).integrableOn

theorem integral_indicator_eq_lem_8 (g : aux_sym_6503) (i : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ) μ / μ = g.η := by
  have hlo := exp_lt_lem_21 g i
  have hle := exp_le_lem_327 g i
  have hsub : Set.Ioi (0 : ℝ) ∩ g.aux_sym_2084 i = g.aux_sym_2084 i := by
    apply Set.inter_eq_right.mpr
    intro x hx
    simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hx
    exact lt_trans hlo hx.1
  have hm : MeasurableSet (g.aux_sym_2084 i) := by unfold aux_sym_6503.aux_sym_2084; exact measurableSet_Ioc
  rw [indicator_eq_lem_4, setIntegral_indicator hm, hsub]
  have ht : g.aux_sym_2084 i = Set.Ioc (g.β * Real.exp ((i : ℝ) * g.η)) (g.β * Real.exp (((i : ℝ) + 1) * g.η)) := by
    simp [aux_sym_6503.aux_sym_2084]
  rw [ht, ← intervalIntegral.integral_of_le hle, integral_inv_of_pos hlo (lt_of_lt_of_le hlo hle)]
  rw [mul_div_mul_left _ _ g.fld_2271.ne', ← Real.exp_sub, Real.log_exp]
  ring

theorem integral_finset_eq_lem_7 (g : aux_sym_6503) (u : ℕ → ℝ) :
    ∫ μ in Set.Ioi (0 : ℝ), finsetIndicatorSumDef_3 g u μ / μ = g.η * ∑ i ∈ Finset.range g.K, u i := by
  have h1 : (fun μ => finsetIndicatorSumDef_3 g u μ / μ) =
      fun μ => ∑ i ∈ Finset.range g.K, u i * ((g.aux_sym_2084 i).indicator (1 : ℝ → ℝ) μ / μ) := by
    ext μ
    simp only [finsetIndicatorSumDef_3, Finset.sum_div, mul_div_assoc]
  rw [h1, integral_finsetSum]
  · simp_rw [integral_const_mul, integral_indicator_eq_lem_8]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i _
    exact (integrable_indicator_lem_4 g i).const_mul _


theorem nnreal_indicator_eq_lem (s : Set ℝ) (μ : ℝ) :
    ((s.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) = s.indicator (1 : ℝ → ℝ) μ := by
  by_cases h : μ ∈ s <;> simp [h]

theorem nnreal_lem_9 {g : aux_sym_6503} (S : AuxNs38 g) (m : ℕ) (μ : ℝ) :
    ((S.aux_sym_3831 m μ : ℝ≥0) : ℝ) = finsetIndicatorSumDef_3 g (fun i => if m < S.f i then (S.φ i : ℝ) else 0) μ := by
  unfold AuxNs38.aux_sym_3831 finsetIndicatorSumDef_3
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · push_cast; congr 1
  · simp

theorem nnreal_lem_2 (g : aux_sym_6503) (S : AuxNs38 g) (hi s : ℝ) (P : ℕ) (aux_sym_998 : ℝ) (k m : ℕ) (μ : ℝ) :
    ((nnrealFinsetIndicatorDef_10 g S hi s P aux_sym_998 k m μ : ℝ≥0) : ℝ) =
      finsetIndicatorSumDef_3 g (fun i => (((((S.f i - (m + k) : ℕ) : ℝ) * aux_decl_854 g S hi s P i / aux_sym_998).toNNReal : ℝ≥0) : ℝ))
        μ := by
  unfold nnrealFinsetIndicatorDef_10 finsetIndicatorSumDef_3
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

theorem aux_lem_5700 {g : aux_sym_6503} (S S' : AuxNs38 g) (hi s : ℝ) (P : ℕ) (aux_sym_998 : ℝ) (k n : ℕ) :
    integralNnrealFinsetDef n S.aux_sym_3831 (nnrealFinsetIndicatorDef_10 g S' hi s P aux_sym_998 k) =
      ∑ m ∈ Finset.range n, g.η * ∑ i ∈ Finset.range g.K, (if m < S.f i then (S.φ i : ℝ) else 0) *
        (((((S'.f i - (m + k) : ℕ) : ℝ) * aux_decl_854 g S' hi s P i / aux_sym_998).toNNReal : ℝ≥0) : ℝ) := by
  unfold integralNnrealFinsetDef
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [nnreal_lem_9, nnreal_lem_2, aux_eq_lem_1431]
  exact integral_finset_eq_lem_7 g _

theorem aux_sym_10508 (g : aux_sym_6503) (S' : AuxNs38 g) (hi s : ℝ) (P : ℕ) (aux_sym_998 : ℝ) (k n : ℕ) :
    integralNnrealFinsetDef_3 n (nnrealFinsetIndicatorDef_10 g S' hi s P aux_sym_998 k) =
      ∑ m ∈ Finset.range n, g.η * ∑ i ∈ Finset.range g.K,
        (((((S'.f i - (m + k) : ℕ) : ℝ) * aux_decl_854 g S' hi s P i / aux_sym_998).toNNReal : ℝ≥0) : ℝ) := by
  unfold integralNnrealFinsetDef_3
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [nnreal_lem_2]
  exact integral_finset_eq_lem_7 g _

theorem finset_sum_lt_lem_13 (φ : ℝ) (f n : ℕ) (hf : f ≤ n) (hφ : 2 ≤ f → φ = 1) :
    ∑ m ∈ Finset.range n, ((if m < f then φ else 0) * ((f - (m + 0) : ℕ) : ℝ) - ((f - (m + 1) : ℕ) : ℝ)) =
      φ * f := by
  rcases Nat.lt_or_ge f 2 with h | h
  · interval_cases f
    · simp
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        have : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
        simp [show ¬ b < 1 by omega, show 1 - b = 0 by omega]
      · intro h0
        exfalso; exact h0 (Finset.mem_range.mpr (by omega))
  · rw [hφ h, one_mul]
    have : ∀ m ∈ Finset.range n, ((if m < f then (1 : ℝ) else 0) * ((f - (m + 0) : ℕ) : ℝ) -
        ((f - (m + 1) : ℕ) : ℝ)) = if m < f then 1 else 0 := by
      intro m _
      split_ifs with hm
      · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      · simp [show f - m = 0 by omega, show f - (m + 1) = 0 by omega]
    rw [Finset.sum_congr rfl this, Finset.sum_boole]
    congr 1
    rw [show (Finset.range n).filter (fun m => m < f) = Finset.range f by
      ext m; simp; omega]
    simp


theorem aux_le_lem_7638 {g : aux_sym_6503} (S : AuxNs38 g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    0 ≤ aux_decl_854 g S hi s P i := by
  unfold aux_decl_854
  split_ifs
  · exact le_min (exp_lt_lem_21 g i).le (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

theorem exp_le_lem_126 {g : aux_sym_6503} (S : AuxNs38 g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    g.η * (aux_decl_854 g S hi s P i * ((S.φ i : ℝ) * S.f i)) =
      if 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η) then
        g.η * S.φ i * min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s else 0 := by
  unfold aux_decl_854
  by_cases hφ : S.φ i = 0
  · simp [hφ]
  by_cases hf : S.f i = 0
  · simp [hf, min_eq_left hs]
  by_cases hl : 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η)
  · rw [if_pos ⟨hφ, hf, hl⟩, if_pos hl]
    have h_step_34814 : (0 : ℝ) < S.f i := by exact_mod_cast Nat.pos_of_ne_zero hf
    have : (S.f i : ℝ) * min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i) =
        min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s := by
      rw [mul_min_of_nonneg _ _ h_step_34814.le, mul_div_cancel₀ _ h_step_34814.ne']
    calc g.η * (min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i) * ((S.φ i : ℝ) * S.f i))
        = g.η * S.φ i * ((S.f i : ℝ) * min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i)) := by ring
      _ = _ := by rw [this]
  · rw [if_neg (fun h => hl h.2.2), if_neg hl]
    simp

theorem aux_lem_23968 {g : aux_sym_6503} (S : AuxNs38 g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P : ℕ) {aux_sym_998 : ℝ} (h_step_5902 : 0 < aux_sym_998) (n : ℕ)
    (hf : ∀ i, S.f i ≤ n) :
    S.aux_sym_5421 hi s P = aux_sym_998 * (integralNnrealFinsetDef n S.aux_sym_3831 (nnrealFinsetIndicatorDef_10 g S hi s P aux_sym_998 0) -
      integralNnrealFinsetDef_3 n (nnrealFinsetIndicatorDef_10 g S hi s P aux_sym_998 1)) := by
  rw [aux_lem_5700, aux_sym_10508]
  have hnn : ∀ (k m i : ℕ), (((((S.f i - (m + k) : ℕ) : ℝ) * aux_decl_854 g S hi s P i / aux_sym_998).toNNReal : ℝ≥0) : ℝ) =
      ((S.f i - (m + k) : ℕ) : ℝ) * aux_decl_854 g S hi s P i / aux_sym_998 := by
    intro k m i
    exact Real.coe_toNNReal _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (aux_le_lem_7638 S hi hs P i))
      h_step_5902.le)
  simp_rw [hnn]
  simp only [← mul_sub, ← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold AuxNs38.aux_sym_5421
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← exp_le_lem_126 S hi hs P i, ← finset_sum_lt_lem_13 (S.φ i : ℝ) (S.f i) n (hf i)
    (fun h => by rw [S.φ_one i h]; simp)]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp

end AuxNs589
end aux_sym_9833
