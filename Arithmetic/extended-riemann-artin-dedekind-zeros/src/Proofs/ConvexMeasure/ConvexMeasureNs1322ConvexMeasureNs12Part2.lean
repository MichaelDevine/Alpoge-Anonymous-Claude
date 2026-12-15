module

public import Proofs.ConvexMeasure.ConvexMeasureNs1322WeightedCoreArithmetic2Part2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs1322
variable {ι : Type*} [DecidableEq ι]

def ConvexMeasureNs12 (g : Finset ι → ℝ) (f : ι → ℝ) (P : Finset ι) (m : ι → ℝ) : Prop :=
  ∀ c, g (P.filter fun i => c ≤ f i) = ∑ i ∈ P.filter fun i => c ≤ f i, m i

omit [DecidableEq ι] in
theorem ConvexMeasureNs12.matrix_linear_eq_lem_60 {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ}
    (h : ConvexMeasureNs12 g f P m) :
    g P = ∑ i ∈ P, m i := by
  obtain ⟨c, hc⟩ := (P.image f).bddBelow
  simpa [Finset.filter_true_of_mem fun i hi => hc (Finset.mem_image_of_mem f hi)] using h c

theorem ConvexMeasureNs12.matrix_linear_prop_lem_14 {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ}
    (h : ConvexMeasureNs12 g f P m) {a : ι}
    (ha : a ∉ P) (least : ∀ i ∈ P, f a ≤ f i) :
    ConvexMeasureNs12 g f (insert a P) (Function.update m a (g (insert a P) - g P)) := by
  intro c
  by_cases hc : c ≤ f a
  · rw [Finset.filter_true_of_mem fun i hi =>
      (Finset.mem_insert.1 hi).elim (· ▸ hc) fun hi => hc.trans (least i hi),
      Finset.sum_insert ha, Function.update_self, Finset.sum_update_of_notMem ha, h.matrix_linear_eq_lem_60]
    ring
  · simp only [Finset.filter_insert, hc, ↓reduceIte]
    rw [h c, Finset.sum_update_of_notMem fun hi => ha (Finset.mem_filter.1 hi).1]

theorem abs_exists_lem_238 {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) (P : Finset ι) :
    ∃ m, ConvexMeasureNs12 g f P m := by
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
    · exact ⟨0, fun c => by simp [h0]⟩
    obtain ⟨a, ha, artin_galois_exists_of_submodule_matrix_lem⟩ := P.exists_min_image f coeff_ne_zero_of_val_lem
    obtain ⟨m, hm⟩ := ih (P.erase a) (Finset.erase_ssubset ha)
    have hw := hm.matrix_linear_prop_lem_14 (Finset.notMem_erase a P) fun i hi => artin_galois_exists_of_submodule_matrix_lem i (Finset.mem_of_mem_erase hi)
    rw [Finset.insert_erase ha] at hw
    exact ⟨_, hw⟩

private theorem convex_measure_prop_lem_958 [PartialOrder ι] {f : ι → ℝ} (hf : StrictMono f)
    {P D : Finset ι} (hD : IsUpperSet (D : Set ι)) (h_eq_hyp_7458 : D ⊆ P) {a : ι}
    (artin_galois_exists_of_submodule_matrix_lem : ∀ i ∈ P, f a ≤ f i) : IsUpperSet ((D.erase a : Finset ι) : Set ι) := by
  intro x y hxy hx
  rw [Finset.mem_coe, Finset.mem_erase] at hx ⊢
  refine ⟨?_, hD hxy hx.2⟩
  rintro rfl
  exact lt_irrefl _ ((hf (lt_of_le_of_ne hxy hx.1)).trans_le (artin_galois_exists_of_submodule_matrix_lem x (h_eq_hyp_7458 hx.2)))

theorem sum_exists_lem_264 [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) →
      g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f : ι → ℝ} (hf : StrictMono f) (P : Finset ι) (hP : IsUpperSet (P : Set ι)) :
    ∃ m, ConvexMeasureNs12 g f P m ∧ ∀ D ⊆ P, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i := by
  induction P using Finset.strongInduction with
  | H P ih =>
    rcases P.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
    · refine ⟨0, fun c => by simp [h0], fun D hD _ => ?_⟩
      simp [Finset.subset_empty.1 hD, h0]
    obtain ⟨a, ha, artin_galois_exists_of_submodule_matrix_lem⟩ := P.exists_min_image f coeff_ne_zero_of_val_lem
    have hPa := convex_measure_prop_lem_958 hf hP subset_rfl artin_galois_exists_of_submodule_matrix_lem
    obtain ⟨m, hm, hle⟩ := ih (P.erase a) (Finset.erase_ssubset ha) hPa
    have hw := hm.matrix_linear_prop_lem_14 (Finset.notMem_erase a P) fun i hi => artin_galois_exists_of_submodule_matrix_lem i (Finset.mem_of_mem_erase hi)
    rw [Finset.insert_erase ha] at hw
    refine ⟨_, hw, fun D h_eq_hyp_7458 hD => ?_⟩
    by_cases h_le_hyp_3044 : a ∈ D
    · have key := sup D (P.erase a) hD hPa
      rw [Finset.union_erase_of_mem h_le_hyp_3044, Finset.union_eq_right.2 h_eq_hyp_7458, Finset.inter_erase,
        Finset.inter_eq_left.2 h_eq_hyp_7458] at key
      have h1 := hle (D.erase a) (Finset.erase_subset_erase a h_eq_hyp_7458)
        (convex_measure_prop_lem_958 hf hD h_eq_hyp_7458 artin_galois_exists_of_submodule_matrix_lem)
      rw [← Finset.add_sum_erase D _ h_le_hyp_3044, Function.update_self,
        Finset.sum_update_of_notMem (Finset.notMem_erase a D)]
      linarith
    · rw [Finset.sum_update_of_notMem h_le_hyp_3044]
      exact hle D (Finset.subset_erase.2 ⟨h_eq_hyp_7458, h_le_hyp_3044⟩) hD

variable [Fintype ι]

def IsSumLePred38 (g : Finset ι → ℝ) (f : ι → ℝ) (a : ℝ) : ℝ :=
  g (Finset.univ.filter fun i => a ≤ f i) - if a ≤ 0 then g Finset.univ else 0

omit [DecidableEq ι] in
theorem integrable_sum_lt_lem (m f : ι → ℝ) :
    IsSumLePred38 (fun D => ∑ i ∈ D, m i) f = fun a => ∑ i, m i * core_arithmetic_prop_lem_2 (f i) a := by
  funext a
  by_cases h : a ≤ 0 <;>
    simp [IsSumLePred38, core_arithmetic_prop_lem_2, h, mul_sub, Finset.sum_sub_distrib, Finset.sum_filter, mul_ite]

omit [DecidableEq ι] in
theorem integrable_sum_integral_mem_lem (m f : ι → ℝ) : Integrable (IsSumLePred38 (fun D => ∑ i ∈ D, m i) f) := by
  rw [integrable_sum_lt_lem]
  exact integrable_finsetSum _ fun i _ => (integrable_measurable_integral_eq_lem (f i)).const_mul (m i)

omit [DecidableEq ι] in
theorem sum_integral_mem_lem_18 (m f : ι → ℝ) :
    ∫ a, IsSumLePred38 (fun D => ∑ i ∈ D, m i) f a = ∑ i, m i * f i := by
  simp only [integrable_sum_lt_lem]
  rw [integral_finsetSum _ fun i _ => (integrable_measurable_integral_eq_lem (f i)).const_mul (m i)]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, abs_integral_eq_lem_2]

omit [DecidableEq ι] in
theorem ConvexMeasureNs12.sum_mem_lem_2142 {g : Finset ι → ℝ} {f m : ι → ℝ} (h : ConvexMeasureNs12 g f Finset.univ m) :
    IsSumLePred38 g f = IsSumLePred38 (fun D => ∑ i ∈ D, m i) f := by
  funext a
  simp only [IsSumLePred38, h a, h.matrix_linear_eq_lem_60]

theorem integrable_eq_lem_200 {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) : Integrable (IsSumLePred38 g f) := by
  obtain ⟨m, hm⟩ := abs_exists_lem_238 h0 f Finset.univ
  rw [hm.sum_mem_lem_2142]
  exact integrable_sum_integral_mem_lem m f

private theorem sum_le_of_mono_lem_2 [PartialOrder ι] {g : Finset ι → ℝ} {f F m : ι → ℝ} (hf : Monotone f)
    (hw : ConvexMeasureNs12 g F Finset.univ m)
    (hle : ∀ D ⊆ Finset.univ, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i) (a : ℝ) :
    IsSumLePred38 g f a ≤ IsSumLePred38 (fun D => ∑ i ∈ D, m i) f a := by
  have := hle (Finset.univ.filter fun i => a ≤ f i) (Finset.subset_univ _)
    fun x y hxy hx => by simp_all; exact hx.trans (hf hxy)
  simp only [IsSumLePred38, hw.matrix_linear_eq_lem_60]
  split_ifs <;> linarith

theorem integral_le_of_mono_lem [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) →
      g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f f' : ι → ℝ} (hf : Monotone f) (hf' : Monotone f')
    (strict : StrictMono fun i => f i + f' i) :
    (∫ a, IsSumLePred38 g f a) + ∫ a, IsSumLePred38 g f' a ≤ ∫ a, IsSumLePred38 g (fun i => f i + f' i) a := by
  obtain ⟨m, hw, hle⟩ := sum_exists_lem_264 h0 sup strict Finset.univ (by simp [isUpperSet_univ])
  have core_arithmetic_le_lem_4728 := integral_mono (integrable_eq_lem_200 h0 f) (integrable_sum_integral_mem_lem m f) (sum_le_of_mono_lem_2 hf hw hle)
  have core_arithmetic_le_lem_2850 := integral_mono (integrable_eq_lem_200 h0 f') (integrable_sum_integral_mem_lem m f') (sum_le_of_mono_lem_2 hf' hw hle)
  rw [sum_integral_mem_lem_18] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
  rw [hw.sum_mem_lem_2142, sum_integral_mem_lem_18]
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs1322
