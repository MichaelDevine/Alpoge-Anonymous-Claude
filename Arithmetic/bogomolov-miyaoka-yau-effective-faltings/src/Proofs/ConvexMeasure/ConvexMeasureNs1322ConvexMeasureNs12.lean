module

public import Proofs.ConvexMeasure.ConvexMeasureNs1322WeightedCoreArithmetic2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs1322
variable {ι : Type*} [DecidableEq ι]

def ConvexMeasureNs12 (g : Finset ι → ℝ) (f : ι → ℝ) (P : Finset ι) (m : ι → ℝ) : Prop :=
  ∀ c, g (P.filter fun i => c ≤ f i) = ∑ i ∈ P.filter fun i => c ≤ f i, m i

omit [DecidableEq ι] in
theorem ConvexMeasureNs12.matrix_linear_eq_lem_60 {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ} (h : ConvexMeasureNs12 g f P m) :
    g P = ∑ i ∈ P, m i := by
  obtain ⟨c, hc⟩ := (P.finite_toSet.image f).bddBelow
  have e : (P.filter fun i => c ≤ f i) = P := Finset.filter_true_of_mem fun i hi => hc (mem_image_of_mem f hi)
  simpa only [e] using h c

theorem ConvexMeasureNs12.matrix_linear_prop_lem_14 {g : Finset ι → ℝ} {f : ι → ℝ} {P : Finset ι} {m : ι → ℝ} (h : ConvexMeasureNs12 g f P m) {a : ι}
    (ha : a ∉ P) (least : ∀ i ∈ P, f a ≤ f i) :
    ConvexMeasureNs12 g f (insert a P) (Function.update m a (g (insert a P) - g P)) := fun c => by
  have core_arithmetic_eq_lem_15082 : ∀ D ⊆ P, ∑ i ∈ D, Function.update m a (g (Insert.insert a P) - g P) i = ∑ i ∈ D, m i :=
    fun D hD => Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem (hD hi) ha) _ _
  rw [Finset.filter_insert]
  split_ifs with hc
  · rw [Finset.filter_true_of_mem fun i hi => hc.trans (least i hi), Finset.sum_insert ha, core_arithmetic_eq_lem_15082 P subset_rfl,
      Function.update_self, ← h.matrix_linear_eq_lem_60, sub_add_cancel]
  · rw [core_arithmetic_eq_lem_15082 _ (Finset.filter_subset _ _), h c]

theorem abs_exists_lem_238 {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) (P : Finset ι) : ∃ m, ConvexMeasureNs12 g f P m := by
  induction P using Finset.induction_on_min_value f with
  | empty => exact ⟨0, fun c => by simpa using h0⟩
  | insert a P ha least ih => exact ih.elim fun m hm => ⟨_, hm.matrix_linear_prop_lem_14 ha least⟩

theorem sum_exists_lem_264 [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) → g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f : ι → ℝ} (hf : StrictMono f) (P : Finset ι) (hP : IsUpperSet (P : Set ι)) :
    ∃ m, ConvexMeasureNs12 g f P m ∧ ∀ D ⊆ P, IsUpperSet (D : Set ι) → g D ≤ ∑ i ∈ D, m i := by
  induction P using Finset.induction_on_min_value f with
  | empty => exact ⟨0, fun c => by simpa using h0, fun D hD _ => by simp [Finset.subset_empty.1 hD, h0]⟩
  | insert a P ha least ih =>
    have up : IsUpperSet (P : Set ι) := fun i j hij hi => by
      refine (Finset.mem_insert.1 (hP hij (Finset.mem_insert_of_mem hi))).resolve_left fun e => ?_
      subst e
      exact (hf (hij.lt_of_ne fun e => ha (e ▸ hi))).not_ge (least i hi)
    obtain ⟨m, hm, le⟩ := ih up
    refine ⟨_, hm.matrix_linear_prop_lem_14 ha least, fun D hD hD' => ?_⟩
    have core_arithmetic_eq_lem_15082 : ∑ i ∈ D ∩ P, Function.update m a (g (insert a P) - g P) i = ∑ i ∈ D ∩ P, m i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem (Finset.mem_inter.1 hi).2 ha) _ _
    have low := le (D ∩ P) Finset.inter_subset_right (Finset.coe_inter D P ▸ hD'.inter up)
    by_cases h_le_hyp_3044 : a ∈ D
    · have union : D ∪ P = insert a P := (Finset.union_subset hD (Finset.subset_insert a P)).antisymm
        (Finset.insert_subset (Finset.mem_union_left P h_le_hyp_3044) Finset.subset_union_right)
      have inter : insert a (D ∩ P) = D := by rw [← Finset.inter_insert_of_mem h_le_hyp_3044, Finset.inter_eq_left.2 hD]
      have step := sup D P hD' up
      have sum := Finset.sum_insert (s := D ∩ P) (a := a) (f := Function.update m a (g (insert a P) - g P))
        (by simp [ha])
      rw [union] at step
      rw [inter, core_arithmetic_eq_lem_15082, Function.update_self] at sum
      linarith
    · have inter : D ∩ P = D := Finset.inter_eq_left.2 ((Finset.subset_insert_iff_of_notMem h_le_hyp_3044).1 hD)
      rwa [← core_arithmetic_eq_lem_15082, inter] at low

variable [Fintype ι]

def IsSumLePred38 (g : Finset ι → ℝ) (f : ι → ℝ) (a : ℝ) : ℝ :=
  g (Finset.univ.filter fun i => a ≤ f i) - if a ≤ 0 then g Finset.univ else 0

omit [DecidableEq ι] in
theorem integrable_sum_lt_lem (m f : ι → ℝ) : IsSumLePred38 (fun D => ∑ i ∈ D, m i) f = fun a => ∑ i, m i * core_arithmetic_prop_lem_2 (f i) a := by
  funext a
  simp only [IsSumLePred38, core_arithmetic_prop_lem_2, mul_sub, Finset.sum_sub_distrib, Finset.sum_filter, mul_ite, mul_one, mul_zero]
  split_ifs <;> simp

omit [DecidableEq ι] in
theorem integrable_sum_integral_mem_lem (m f : ι → ℝ) : Integrable (IsSumLePred38 (fun D => ∑ i ∈ D, m i) f) := by
  rw [integrable_sum_lt_lem]
  exact integrable_finsetSum _ fun i _ => (integrable_measurable_integral_eq_lem _).const_mul _

omit [DecidableEq ι] in
theorem sum_integral_mem_lem_18 (m f : ι → ℝ) : ∫ a, IsSumLePred38 (fun D => ∑ i ∈ D, m i) f a = ∑ i, m i * f i := by
  rw [integrable_sum_lt_lem, integral_finsetSum _ fun i _ => (integrable_measurable_integral_eq_lem _).const_mul _]
  simp only [integral_const_mul, abs_integral_eq_lem_2]

omit [DecidableEq ι] in
theorem ConvexMeasureNs12.sum_mem_lem_2142 {g : Finset ι → ℝ} {f m : ι → ℝ} (h : ConvexMeasureNs12 g f Finset.univ m) :
    IsSumLePred38 g f = IsSumLePred38 (fun D => ∑ i ∈ D, m i) f := by
  funext a
  rw [IsSumLePred38, IsSumLePred38, h a, h.matrix_linear_eq_lem_60]

theorem integrable_eq_lem_200 {g : Finset ι → ℝ} (h0 : g ∅ = 0) (f : ι → ℝ) : Integrable (IsSumLePred38 g f) := by
  obtain ⟨m, hm⟩ := abs_exists_lem_238 h0 f Finset.univ
  rw [hm.sum_mem_lem_2142]
  exact integrable_sum_integral_mem_lem m f

theorem integral_le_of_mono_lem [PartialOrder ι] {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (sup : ∀ D E : Finset ι, IsUpperSet (D : Set ι) → IsUpperSet (E : Set ι) → g D + g E ≤ g (D ∪ E) + g (D ∩ E))
    {f f' : ι → ℝ} (hf : Monotone f) (hf' : Monotone f') (strict : StrictMono fun i => f i + f' i) :
    (∫ a, IsSumLePred38 g f a) + ∫ a, IsSumLePred38 g f' a ≤ ∫ a, IsSumLePred38 g (fun i => f i + f' i) a := by
  obtain ⟨m, hm, le⟩ := sum_exists_lem_264 h0 sup strict Finset.univ (by simpa using isUpperSet_univ)
  have bound : ∀ u : ι → ℝ, Monotone u → ∫ a, IsSumLePred38 g u a ≤ ∑ i, m i * u i := fun u hu => by
    rw [← sum_integral_mem_lem_18]
    refine integral_mono (integrable_eq_lem_200 h0 u) (integrable_sum_integral_mem_lem m u) fun a => ?_
    rw [IsSumLePred38, IsSumLePred38, hm.matrix_linear_eq_lem_60]
    refine sub_le_sub_right (le _ (Finset.subset_univ _) fun i j hij hi => ?_) _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hi ⊢
    exact hi.trans (hu hij)
  rw [hm.sum_mem_lem_2142, sum_integral_mem_lem_18]
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (bound f hf) (bound f' hf')

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs1322
