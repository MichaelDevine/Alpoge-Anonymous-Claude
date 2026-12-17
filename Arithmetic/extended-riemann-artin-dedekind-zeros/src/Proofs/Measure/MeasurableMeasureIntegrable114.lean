module

public import Proofs.Measure.MeasureIntegralDistLe5

@[expose] public section

open MeasureTheory Set
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.AuxNs5632

open aux_sym_4249 aux_sym_4249.AuxNs1997 aux_sym_10020

variable {K : Type} [Field K] (A : AuxStruct53 K) {I : Finset aux_sym_247} (Y : ℕ → aux_sym_384 aux_sym_247) (n : ℕ)

def listDef_87 (w : Fin (n + 1) → ℝ) : List (aux_sym_384 aux_sym_247 × ℝ) :=
  List.ofFn fun k => (Y (Fin.rev k : ℕ), w k)

variable {Y n}

theorem aux_le_lem_8 (anti : Antitone Y) : IsChain (· ≤ ·) (Set.range Y) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  rcases le_total i j with h | h
  · exact Or.inr (anti h)
  · exact Or.inl (anti h)

theorem aux_mem_lem_2188 (w : Fin (n + 1) → ℝ) : ∀ p ∈ listDef_87 Y n w, p.1 ∈ Set.range Y := by
  intro p hp
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
  exact ⟨_, rfl⟩

theorem aux_lem_30268 (hon : ∀ i, (Y i).aux_sym_7508 I) (anti : Antitone Y) {w : Fin (n + 1) → ℝ}
    (hw : ∀ k, 0 ≤ w k) : aux_sym_8606 I (listDef_87 Y n w) := by
  refine ⟨List.pairwise_ofFn.2 fun i j hij => anti ?_, fun p hp => ?_⟩
  · exact Fin.le_def.1 (Fin.rev_lt_rev.2 hij).le
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hp
    exact ⟨hon _, hw k⟩

theorem sum_le_lem_37 (w : Fin (n + 1) → ℝ) (r : ℝ) :
    finsetListSumDef I (listDef_87 Y n w) r = ∑ k, if r ≤ aux_sym_6188 I (Y (Fin.rev k : ℕ)) then w k else 0 := by
  rw [finsetListSumDef, listDef_87, List.map_ofFn, List.sum_ofFn]
  rfl

theorem aux_eq_lem_702 (w v : Fin (n + 1) → ℝ) (r : ℝ) :
    finsetListSumDef I (listDef_87 Y n (w + v)) r = finsetListSumDef I (listDef_87 Y n w) r + finsetListSumDef I (listDef_87 Y n v) r := by
  rw [sum_le_lem_37, sum_le_lem_37, sum_le_lem_37, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem aux_eq_lem_3952 (c : ℝ) (w : Fin (n + 1) → ℝ) (r : ℝ) :
    finsetListSumDef I (listDef_87 Y n fun k => c * w k) r = c * finsetListSumDef I (listDef_87 Y n w) r := by
  rw [sum_le_lem_37, sum_le_lem_37, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem aux_le_lem_8008 {w : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (r : ℝ) :
    0 ≤ finsetListSumDef I (listDef_87 Y n w) r := by
  rw [sum_le_lem_37]
  exact Finset.sum_nonneg fun k _ => by split_ifs <;> simp [hw k]

theorem sum_le_lem_389 {w : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (r : ℝ) :
    finsetListSumDef I (listDef_87 Y n w) r ≤ ∑ k, w k := by
  rw [sum_le_lem_37]
  exact Finset.sum_le_sum fun k _ => by split_ifs <;> simp [hw k]

theorem measurable_lem_79 (w : Fin (n + 1) → ℝ) :
    Measurable fun r => finsetListSumDef I (listDef_87 Y n w) r := by
  simp_rw [sum_le_lem_37]
  exact Finset.measurable_sum _ fun k _ => Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem integrable_lem_67 {w v : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k) (aux_sym_6589 : ∀ k, 0 ≤ v k) (L : ℝ) :
    IntegrableOn (fun r => finsetListSumDef I (listDef_87 Y n w) r * finsetListSumDef I (listDef_87 Y n v) r) (Ioc 0 L) := by
  refine Measure.integrableOn_of_bounded (M := (∑ k, w k) * ∑ k, v k) measure_Ioc_lt_top.ne
    ((measurable_lem_79 w).mul (measurable_lem_79 v)).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (aux_le_lem_8008 hw r) (aux_le_lem_8008 aux_sym_6589 r))]
  exact mul_le_mul (sum_le_lem_389 hw r) (sum_le_lem_389 aux_sym_6589 r) (aux_le_lem_8008 aux_sym_6589 r)
    (Finset.sum_nonneg fun k _ => hw k)

variable (Y n)

def auxDef_5610 (w : Fin (n + 1) → ℝ) : A.M.F := A.F (aux_sym_3831 (listDef_87 Y n w))

variable {Y n}

theorem integral_lem_5 (hon : ∀ i, (Y i).aux_sym_7508 I) (anti : Antitone Y) {w v : Fin (n + 1) → ℝ} (hw : ∀ k, 0 ≤ w k)
    (aux_sym_6589 : ∀ k, 0 ≤ v k) : aux_sym_6129 (auxDef_5610 A Y n w) (auxDef_5610 A Y n v) =
      ∫ r in Ioc 0 (aux_sym_6188 I (aux_sym_3124 I)), finsetListSumDef I (listDef_87 Y n w) r * finsetListSumDef I (listDef_87 Y n v) r :=
  integral_eq_of_finset_list_lem A (aux_le_lem_8 anti) (aux_lem_30268 hon anti hw) (aux_lem_30268 hon anti aux_sym_6589) (aux_mem_lem_2188 w)
    (aux_mem_lem_2188 v)

theorem aux_eq_lem_859 (hon : ∀ i, (Y i).aux_sym_7508 I) (anti : Antitone Y) {u w v : Fin (n + 1) → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hw : ∀ k, 0 ≤ w k) (aux_sym_6589 : ∀ k, 0 ≤ v k) :
    aux_sym_6129 (auxDef_5610 A Y n u) (auxDef_5610 A Y n (w + v)) = aux_sym_6129 (auxDef_5610 A Y n u) (auxDef_5610 A Y n w) + aux_sym_6129 (auxDef_5610 A Y n u) (auxDef_5610 A Y n v) := by
  have hwv : ∀ k, 0 ≤ (w + v) k := fun k => add_nonneg (hw k) (aux_sym_6589 k)
  rw [integral_lem_5 A hon anti hu hwv, integral_lem_5 A hon anti hu hw, integral_lem_5 A hon anti hu aux_sym_6589,
    ← integral_add (integrable_lem_67 hu hw _) (integrable_lem_67 hu aux_sym_6589 _)]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  simp only [aux_eq_lem_702, mul_add]

theorem eq_of_nnreal_lem_424 (hon : ∀ i, (Y i).aux_sym_7508 I) (anti : Antitone Y) {u w : Fin (n + 1) → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hw : ∀ k, 0 ≤ w k) (c : ℝ≥0) :
    aux_sym_6129 (auxDef_5610 A Y n u) (auxDef_5610 A Y n fun k => c * w k) = c * aux_sym_6129 (auxDef_5610 A Y n u) (auxDef_5610 A Y n w) := by
  have h_step_19795 : ∀ k, 0 ≤ c * w k := fun k => mul_nonneg c.2 (hw k)
  rw [integral_lem_5 A hon anti hu h_step_19795, integral_lem_5 A hon anti hu hw, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  simp only [aux_eq_lem_3952]
  ring

theorem aux_le_lem_504 {X : Type*} [MetricSpace X] [aux_sym_10020 X] (x : X) : 0 ≤ aux_sym_2804 x := by
  unfold aux_sym_2804; exact dist_nonneg

theorem aux_eq_zero_lem_1878 {X : Type*} [MetricSpace X] [aux_sym_10020 X] (p : X) : aux_sym_6129 0 p = 0 := by
  rw [aux_sym_876, aux_eq_zero_lem_2069]

theorem aux_mem_lem_1257 (hon : ∀ i, (Y i).aux_sym_7508 I) (anti : Antitone Y) (aux_sym_472 : ∀ i, n ≤ i → Y i = Y n) :
    ∃ 𝒦 : Set A.M.F, AuxNs938 𝒦 ∧ ∀ i, A.F (aux_sym_1917.F (Y i)) ∈ 𝒦 := by
  have aux_sym_4110 : ∀ {w v : Fin (n + 1) → ℝ}, (∀ k, 0 ≤ w k) → (∀ k, 0 ≤ v k) →
      auxDef_5610 A Y n w ⊞₂ auxDef_5610 A Y n v = auxDef_5610 A Y n (w + v) := by
    intro w v hw aux_sym_6589
    have hwv : ∀ k, 0 ≤ (w + v) k := fun k => add_nonneg (hw k) (aux_sym_6589 k)
    have h_step_32207 := aux_eq_lem_859 A hon anti hwv hw aux_sym_6589
    have h_step_39876 := aux_eq_lem_859 A hon anti hw hw aux_sym_6589
    have h_step_37658 := aux_eq_lem_859 A hon anti aux_sym_6589 hw aux_sym_6589
    have c₁ := aux_sym_876 (auxDef_5610 A Y n (w + v)) (auxDef_5610 A Y n w)
    have c₂ := aux_sym_876 (auxDef_5610 A Y n (w + v)) (auxDef_5610 A Y n v)
    have c₃ := aux_sym_876 (auxDef_5610 A Y n v) (auxDef_5610 A Y n w)
    have hsq : aux_sym_2804 (auxDef_5610 A Y n w ⊞₂ auxDef_5610 A Y n v) ^ 2 =
        aux_sym_6129 (auxDef_5610 A Y n (w + v)) (auxDef_5610 A Y n w) + aux_sym_6129 (auxDef_5610 A Y n (w + v)) (auxDef_5610 A Y n v) := by
      rw [aux_eq_lem_15214, ← aux_sym_2604, ← aux_sym_2604]
      linarith
    have hn : aux_sym_2804 (auxDef_5610 A Y n (w + v)) ^ 2 = aux_sym_2804 (auxDef_5610 A Y n w ⊞₂ auxDef_5610 A Y n v) ^ 2 := by
      rw [← aux_sym_2604, h_step_32207, hsq]
    exact (aux_eq_lem_16131 ((sq_eq_sq₀ (aux_le_lem_504 _) (aux_le_lem_504 _)).1 hn).le hsq.le).symm
  refine ⟨{y | ∃ w : Fin (n + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ y = auxDef_5610 A Y n w}, ⟨?_, ?_, ?_, ?_⟩, fun i => ?_⟩
  · refine ⟨0, fun _ => le_rfl, aux_eq_lem_10541 ?_ ?_⟩
    · rw [aux_eq_zero_lem_1878, aux_eq_zero_lem_1878]
    · rw [aux_eq_zero_lem_1878, integral_lem_5 A hon anti (w := 0) (v := 0) (fun _ => le_rfl) (fun _ => le_rfl)]
      simp [sum_le_lem_37]
  · rintro a _ ⟨w, hw, rfl⟩
    have haw : ∀ k, 0 ≤ (a : ℝ) * w k := fun k => mul_nonneg a.2 (hw k)
    refine ⟨fun k => a * w k, haw, aux_eq_lem_10541 ?_ ?_⟩
    · rw [aux_sym_1725, aux_sym_876, aux_sym_1725, aux_sym_1725, eq_of_nnreal_lem_424 A hon anti hw hw a]
    · rw [eq_of_nnreal_lem_424 A hon anti haw hw a, aux_sym_876, eq_of_nnreal_lem_424 A hon anti hw hw a, aux_sym_1725,
        eq_of_nnreal_lem_424 A hon anti hw hw a]
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨v, aux_sym_6589, rfl⟩
    exact ⟨w + v, fun k => add_nonneg (hw k) (aux_sym_6589 k), aux_sym_4110 hw aux_sym_6589⟩
  · rintro _ ⟨w, hw, rfl⟩ _ ⟨v, aux_sym_6589, rfl⟩ _ ⟨u, hu, rfl⟩
    rw [aux_sym_4110 hw aux_sym_6589]
    exact aux_eq_lem_859 A hon anti hu hw aux_sym_6589
  · have hj : min i n < n + 1 := Nat.lt_succ_of_le (min_le_right i n)
    set k : Fin (n + 1) := Fin.rev ⟨min i n, hj⟩ with hk
    have h_step_13760 : Y (Fin.rev k : ℕ) = Y i := by
      rw [hk, Fin.rev_rev]
      rcases le_total i n with h | h
      · simp [min_eq_left h]
      · simp only [min_eq_right h]
        exact (aux_sym_472 i h).symm
    have he : ∀ k', 0 ≤ (Pi.single k (1 : ℝ) : Fin (n + 1) → ℝ) k' := fun k' => by
      rw [Pi.single_apply]; split_ifs <;> norm_num
    refine ⟨Pi.single k 1, he, ?_⟩
    have hl : ∀ r, finsetListSumDef I [(Y i, 1)] r = finsetListSumDef I (listDef_87 Y n (Pi.single k 1)) r := by
      intro r
      rw [sum_le_lem_37, Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp), h_step_13760]
      simp [finsetListSumDef]
    have hg : aux_sym_8606 I [(Y i, 1)] := ⟨List.pairwise_singleton _ _, by simp [hon i]⟩
    have hm : ∀ p ∈ [(Y i, (1 : ℝ))], p.1 ∈ Set.range Y := by simp
    have hS := aux_le_lem_8 anti
    have hg' := aux_lem_30268 hon anti he
    rw [aux_eq_lem_6736]
    unfold auxDef_5610
    apply aux_eq_lem_10541
    · rw [integral_eq_of_finset_list_lem A hS hg hg hm hm, integral_eq_of_finset_list_lem A hS hg hg' hm (aux_mem_lem_2188 _)]
      simp_rw [hl]
    · rw [integral_eq_of_finset_list_lem A hS hg' hg' (aux_mem_lem_2188 _) (aux_mem_lem_2188 _), integral_eq_of_finset_list_lem A hS hg hg' hm (aux_mem_lem_2188 _)]
      simp_rw [hl]

end aux_sym_10207.aux_sym_86.AuxNs5632
