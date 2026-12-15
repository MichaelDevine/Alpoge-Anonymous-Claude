module

public import Proofs.ConvexMeasure.ConvexMeasureNs1828ConvexMeasureEq

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1828

open PlacedTensorLiouville PlacedTensorLiouville.CombinatoricsGraphNs280 CoreArithmeticNs3666

variable {K : Type} [Field K] (A : ConvexMeasureNs210 K) {I : Finset CombinatoricsGraphNs16} (Y : ℕ → ConvexMeasureNs106 CombinatoricsGraphNs16) (n : ℕ)

def IsConvexMeasureLePred138 (w : Fin (n + 1) → ℝ) : List (ConvexMeasureNs106 CombinatoricsGraphNs16 × ℝ) :=
  List.ofFn fun k => (Y (Fin.rev k : ℕ), w k)

variable {Y n}

theorem abs_le_lem_2 (anti : Antitone Y) : IsChain (· ≤ ·) (Set.range Y) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  rcases le_total i j with h | h
  · exact Or.inr (anti h)
  · exact Or.inl (anti h)

theorem convex_measure_mem_lem_418 (w : Fin (n + 1) → ℝ) : ∀ p ∈ IsConvexMeasureLePred138 Y n w, p.1 ∈ Set.range Y := by
  intro p hp
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
  exact ⟨_, rfl⟩

theorem convex_measure_prop_lem_1670 (hon : ∀ i, (Y i).ArtinGaloisNs2186 I) (anti : Antitone Y) {w : Fin (n + 1) → ℝ}
    (hw : ∀ k, 0 ≤ w k) : CoreArithmeticNs3170 I (IsConvexMeasureLePred138 Y n w) := by
  refine ⟨List.pairwise_ofFn.2 fun i j hij => anti ?_, fun p hp => ?_⟩
  · exact Fin.le_def.1 (Fin.rev_lt_rev.2 hij).le
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
    exact ⟨hon _, hw k⟩

theorem sum_le_lem_138 (w : Fin (n + 1) → ℝ) (r : ℝ) :
    IsConvexMeasureLePred146 I (IsConvexMeasureLePred138 Y n w) r = ∑ k, if r ≤ artinGaloisDef_934 I (Y (Fin.rev k : ℕ)) then w k else 0 := by
  rw [IsConvexMeasureLePred146, IsConvexMeasureLePred138, List.map_ofFn, List.sum_ofFn]
  rfl

theorem convex_measure_eq_lem_338 (w v : Fin (n + 1) → ℝ) (r : ℝ) :
    IsConvexMeasureLePred146 I (IsConvexMeasureLePred138 Y n (w + v)) r = IsConvexMeasureLePred146 I (IsConvexMeasureLePred138 Y n w) r + IsConvexMeasureLePred146 I (IsConvexMeasureLePred138 Y n v) r := by
  rw [sum_le_lem_138, sum_le_lem_138, sum_le_lem_138, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem convex_measure_eq_lem_1850 (c : ℝ) (w : Fin (n + 1) → ℝ) (r : ℝ) :
    IsConvexMeasureLePred146 I (IsConvexMeasureLePred138 Y n fun k => c * w k) r = c * IsConvexMeasureLePred146 I (IsConvexMeasureLePred138 Y n w) r := by
  rw [sum_le_lem_138, sum_le_lem_138, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem convex_measure_le_lem_3254 {w : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (r : ℝ) :
    0 ≤ IsConvexMeasureLePred146 I (IsConvexMeasureLePred138 Y n w) r := by
  rw [sum_le_lem_138]
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> simp [hw k]

theorem sum_le_lem_1314 {w : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (r : ℝ) :
    IsConvexMeasureLePred146 I (IsConvexMeasureLePred138 Y n w) r ≤ ∑ k, w k := by
  rw [sum_le_lem_138]
  exact Finset.sum_le_sum fun k _ => by split_ifs <;> simp [hw k]

theorem measurable_eq_lem_118 (w : Fin (n + 1) → ℝ) :
    Measurable fun r => IsConvexMeasureLePred146 I (IsConvexMeasureLePred138 Y n w) r := by
  simp_rw [sum_le_lem_138]
  exact Finset.measurable_sum _ fun k _ => Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem integrable_eq_lem_166 {w v : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (core_arithmetic_eq_lem_15176 : ∀ k, 0 ≤ v k) (L : ℝ) :
    IntegrableOn (fun r => IsConvexMeasureLePred146 I (IsConvexMeasureLePred138 Y n w) r * IsConvexMeasureLePred146 I (IsConvexMeasureLePred138 Y n v) r) (Ioc 0 L) := by
  refine Measure.integrableOn_of_bounded (M := (∑ k, w k) * ∑ k, v k) measure_Ioc_lt_top.ne
    ((measurable_eq_lem_118 w).mul (measurable_eq_lem_118 v)).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (convex_measure_le_lem_3254 hw r) (convex_measure_le_lem_3254 core_arithmetic_eq_lem_15176 r))]
  exact mul_le_mul (sum_le_lem_1314 hw r) (sum_le_lem_1314 core_arithmetic_eq_lem_15176 r) (convex_measure_le_lem_3254 core_arithmetic_eq_lem_15176 r)
    (Finset.sum_nonneg fun k _ => hw k)

variable (Y n)

def IsIntegralLePred (w : Fin (n + 1) → ℝ) : A.M.F := A.F (convex_measure_eq_lem_2594 (IsConvexMeasureLePred138 Y n w))

variable {Y n}

theorem integral_eq_lem_78 (hon : ∀ i, (Y i).ArtinGaloisNs2186 I) (anti : Antitone Y) {w v : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k)
    (core_arithmetic_eq_lem_15176 : ∀ k, 0 ≤ v k) : tensorLiouvilleDef_126 (IsIntegralLePred A Y n w) (IsIntegralLePred A Y n v) =
      ∫ r in Ioc 0 (artinGaloisDef_934 I (coreArithmeticDef_826 I)), IsConvexMeasureLePred146 I (IsConvexMeasureLePred138 Y n w) r * IsConvexMeasureLePred146 I (IsConvexMeasureLePred138 Y n v) r :=
  integral_eq_lem_124 A (abs_le_lem_2 anti) (convex_measure_prop_lem_1670 hon anti hw) (convex_measure_prop_lem_1670 hon anti core_arithmetic_eq_lem_15176) (convex_measure_mem_lem_418 w)
    (convex_measure_mem_lem_418 v)

theorem convex_measure_eq_lem_404 (hon : ∀ i, (Y i).ArtinGaloisNs2186 I) (anti : Antitone Y) {u w v : Fin (n + 1) → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hw : ∀ k, 0 ≤ w k) (core_arithmetic_eq_lem_15176 : ∀ k, 0 ≤ v k) :
    tensorLiouvilleDef_126 (IsIntegralLePred A Y n u) (IsIntegralLePred A Y n (w + v)) = tensorLiouvilleDef_126 (IsIntegralLePred A Y n u) (IsIntegralLePred A Y n w) + tensorLiouvilleDef_126 (IsIntegralLePred A Y n u) (IsIntegralLePred A Y n v) := by
  have hwv : ∀ k, 0 ≤ (w + v) k := fun k => add_nonneg (hw k) (core_arithmetic_eq_lem_15176 k)
  rw [integral_eq_lem_78 A hon anti hu hwv, integral_eq_lem_78 A hon anti hu hw, integral_eq_lem_78 A hon anti hu core_arithmetic_eq_lem_15176,
    ← integral_add (integrable_eq_lem_166 hu hw _) (integrable_eq_lem_166 hu core_arithmetic_eq_lem_15176 _)]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  simp only [convex_measure_eq_lem_338, mul_add]

theorem convex_measure_eq_lem_5978 (hon : ∀ i, (Y i).ArtinGaloisNs2186 I) (anti : Antitone Y) {u w : Fin (n + 1) → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hw : ∀ k, 0 ≤ w k) (c : ℝ≥0) :
    tensorLiouvilleDef_126 (IsIntegralLePred A Y n u) (IsIntegralLePred A Y n fun k => c * w k) = c * tensorLiouvilleDef_126 (IsIntegralLePred A Y n u) (IsIntegralLePred A Y n w) := by
  have h_step_hyp_22396 : ∀ k, 0 ≤ c * w k := fun k => mul_nonneg c.2 (hw k)
  rw [integral_eq_lem_78 A hon anti hu h_step_hyp_22396, integral_eq_lem_78 A hon anti hu hw, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  simp only [convex_measure_eq_lem_1850]
  ring

theorem convex_measure_eq_zero_lem_52 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (x : X) : 0 ≤ norm_integral_eq_of_measurable_lem x := by
  unfold norm_integral_eq_of_measurable_lem; exact dist_nonneg

theorem convex_measure_exists_lem_490 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (p : X) : tensorLiouvilleDef_126 0 p = 0 := by
  rw [convex_measure_eq_lem_500, convex_measure_eq_zero_lem_1086]

theorem convex_measure_mem_lem_252 (hon : ∀ i, (Y i).ArtinGaloisNs2186 I) (anti : Antitone Y) (artin_galois_exists_of_submodule_lem : ∀ i, n ≤ i → Y i = Y n) :
    ∃ 𝒦 : Set A.M.F, CoreArithmeticNs488 𝒦 ∧ ∀ i, A.F (ConvexMeasureNs406.F (Y i)) ∈ 𝒦 := by
  have convex_measure_eq_lem_2764 : ∀ {w v : Fin (n + 1) → ℝ}, (∀ k, 0 ≤ w k) → (∀ k, 0 ≤ v k) →
      IsIntegralLePred A Y n w ⊞₂ IsIntegralLePred A Y n v = IsIntegralLePred A Y n (w + v) := by
    intro w v hw core_arithmetic_eq_lem_15176
    have hwv : ∀ k, 0 ≤ (w + v) k := fun k => add_nonneg (hw k) (core_arithmetic_eq_lem_15176 k)
    have h_step_hyp_36498 := convex_measure_eq_lem_404 A hon anti hwv hw core_arithmetic_eq_lem_15176
    have h_eq_hyp_6956 := convex_measure_eq_lem_404 A hon anti hw hw core_arithmetic_eq_lem_15176
    have h_eq_hyp_6552 := convex_measure_eq_lem_404 A hon anti core_arithmetic_eq_lem_15176 hw core_arithmetic_eq_lem_15176
    have c₁ := convex_measure_eq_lem_500 (IsIntegralLePred A Y n (w + v)) (IsIntegralLePred A Y n w)
    have c₂ := convex_measure_eq_lem_500 (IsIntegralLePred A Y n (w + v)) (IsIntegralLePred A Y n v)
    have c₃ := convex_measure_eq_lem_500 (IsIntegralLePred A Y n v) (IsIntegralLePred A Y n w)
    have hsq : norm_integral_eq_of_measurable_lem (IsIntegralLePred A Y n w ⊞₂ IsIntegralLePred A Y n v) ^ 2 =
        tensorLiouvilleDef_126 (IsIntegralLePred A Y n (w + v)) (IsIntegralLePred A Y n w) + tensorLiouvilleDef_126 (IsIntegralLePred A Y n (w + v)) (IsIntegralLePred A Y n v) := by
      rw [convex_measure_le_lem_3988, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266]
      linarith
    have hn : norm_integral_eq_of_measurable_lem (IsIntegralLePred A Y n (w + v)) ^ 2 = norm_integral_eq_of_measurable_lem (IsIntegralLePred A Y n w ⊞₂ IsIntegralLePred A Y n v) ^ 2 := by
      rw [← convex_measure_eq_zero_lem_266, h_step_hyp_36498, hsq]
    exact (convex_measure_eq_lem_7478 ((sq_eq_sq₀ (convex_measure_eq_zero_lem_52 _) (convex_measure_eq_zero_lem_52 _)).1 hn).le hsq.le).symm
  refine ⟨{y | ∃ w : Fin (n + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ y = IsIntegralLePred A Y n w}, ⟨?_, ?_, ?_, ?_⟩, fun i => ?_⟩
  · refine ⟨0, fun _ => le_rfl, convex_measure_eq_lem_4748 ?_ ?_⟩
    · rw [convex_measure_exists_lem_490, convex_measure_exists_lem_490]
    · rw [convex_measure_exists_lem_490, integral_eq_lem_78 A hon anti (w := 0) (v := 0) (fun _ => le_rfl) (fun _ => le_rfl)]
      simp [sum_le_lem_138]
  · rintro a _ ⟨w, hw, rfl⟩
    have haw : ∀ k, 0 ≤ (a : ℝ) * w k := fun k => mul_nonneg a.2 (hw k)
    refine ⟨fun k => a * w k, haw, convex_measure_eq_lem_4748 ?_ ?_⟩
    · rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_500, convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, convex_measure_eq_lem_5978 A hon anti hw hw a]
    · rw [convex_measure_eq_lem_5978 A hon anti haw hw a, convex_measure_eq_lem_500, convex_measure_eq_lem_5978 A hon anti hw hw a, convex_measure_eq_lem_1146,
        convex_measure_eq_lem_5978 A hon anti hw hw a]
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    exact ⟨w + v, fun k => add_nonneg (hw k) (core_arithmetic_eq_lem_15176 k), convex_measure_eq_lem_2764 hw core_arithmetic_eq_lem_15176⟩
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ _ ⟨u, hu, rfl⟩
    rw [convex_measure_eq_lem_2764 hw core_arithmetic_eq_lem_15176]
    exact convex_measure_eq_lem_404 A hon anti hu hw core_arithmetic_eq_lem_15176
  · have hj : min i n < n + 1 := Nat.lt_succ_of_le (min_le_right i n)
    set k : Fin (n + 1) := Fin.rev ⟨min i n, hj⟩ with hk
    have h_step_hyp_15586 : Y (Fin.rev k : ℕ) = Y i := by
      rw [hk, Fin.rev_rev]
      rcases le_total i n with h | h
      · simp [min_eq_left h]
      · simp only [min_eq_right h]
        exact (artin_galois_exists_of_submodule_lem i h).symm
    have he : ∀ k', 0 ≤ (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) k' := fun k' => by
      rw [Pi.single_apply]; split_ifs <;> norm_num
    refine ⟨Pi.single k 1, he, ?_⟩
    have hl : ∀ r, IsConvexMeasureLePred146 I [(Y i, 1)] r = IsConvexMeasureLePred146 I (IsConvexMeasureLePred138 Y n (Pi.single k 1)) r := by
      intro r
      rw [sum_le_lem_138, Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp), h_step_hyp_15586]
      simp [IsConvexMeasureLePred146]
    have hg : CoreArithmeticNs3170 I [(Y i, 1)] := ⟨List.pairwise_singleton _ _, by simp [hon i]⟩
    have hm : ∀ p ∈ [(Y i, (1 : ℝ))], p.1 ∈ Set.range Y := by simp
    have hS := abs_le_lem_2 anti
    have hg' := convex_measure_prop_lem_1670 hon anti he
    rw [convex_measure_le_lem_1728]
    unfold IsIntegralLePred
    apply convex_measure_eq_lem_4748
    · rw [integral_eq_lem_124 A hS hg hg hm hm, integral_eq_lem_124 A hS hg hg' hm (convex_measure_mem_lem_418 _)]
      simp_rw [hl]
    · rw [integral_eq_lem_124 A hS hg' hg' (convex_measure_mem_lem_418 _) (convex_measure_mem_lem_418 _), integral_eq_lem_124 A hS hg hg' hm (convex_measure_mem_lem_418 _)]
      simp_rw [hl]

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1828
