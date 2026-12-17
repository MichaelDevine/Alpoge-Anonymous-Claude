module
public import Proofs.IntermediateField.IntermediateFieldPolySubmoduleIff

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}

theorem alg_hom_sum_le_of_finset_lem_2 {M ι : Type} [Field M] [Algebra M L] {u : ι → L} (hu : ∀ i, u i ∈ R.W)
    (h : ∀ (s : Finset ι) (c : ι → M), ∑ i ∈ s, R.aux_sym_269 (algebraMap M L (c i)) * R.aux_sym_269 (u i) = 0 →
      ∀ i ∈ s, R.aux_sym_269 (algebraMap M L (c i)) = 0)
    (s : Finset ι) (c : ι → M) {i : ι} (hi : i ∈ s) :
    R.valuationDef (algebraMap M L (c i)) ≤ R.valuationDef (∑ j ∈ s, c j • u j) := by
  classical
  obtain ⟨i0, aux_sym_8999, hmax⟩ := s.exists_max_image (fun j => R.valuationDef (algebraMap M L (c j))) ⟨i, hi⟩
  refine (hmax i hi).trans ?_
  by_cases h0 : c i0 = 0
  · simp [h0]
  have aux_sym_10642 : 0 < R.valuationDef (algebraMap M L (c i0)) := by
    rw [zero_lt_iff, Ne, Valuation.zero_iff, map_eq_zero]
    exact h0
  by_contra hlt
  rw [not_le] at hlt
  set a : ι → M := fun j => c j / c i0 with h_step_6211
  have hva : ∀ j, R.valuationDef (algebraMap M L (a j)) =
      R.valuationDef (algebraMap M L (c j)) / R.valuationDef (algebraMap M L (c i0)) := by
    intro j
    simp only [h_step_6211, map_div₀]
  have h_step_24638 : ∀ j ∈ s, algebraMap M L (a j) ∈ R.W := by
    intro j hj
    rw [aux_iff_lem_1694, hva j, div_le_one₀ aux_sym_10642]
    exact hmax j hj
  have hS : ∑ j ∈ s, c j • u j = c i0 • ∑ j ∈ s, a j • u j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, h_step_6211, mul_div_cancel₀ _ h0]
  have hlt' : R.valuationDef (∑ j ∈ s, a j • u j) < 1 := by
    rw [hS, Algebra.smul_def, map_mul] at hlt
    have := hlt
    rw [← mul_one (R.valuationDef (algebraMap M L (c i0))), mul_assoc, one_mul] at this
    exact (mul_lt_mul_iff_right₀ aux_sym_10642).mp this
  have hmem : ∀ j ∈ s, a j • u j ∈ R.W := fun j hj => by
    rw [Algebra.smul_def]
    exact mul_mem (h_step_24638 j hj) (hu j)
  have h_step_17368 : ∑ j ∈ s, a j • u j ∈ R.W := R.W.sum_mem hmem
  have hres : ∑ j ∈ s, R.aux_sym_269 (algebraMap M L (a j)) * R.aux_sym_269 (u j) = 0 := by
    rw [← (aux_iff_lem_54 h_step_17368).mpr hlt', sum_eq_of_finset_lem_95 hmem]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Algebra.smul_def, aux_eq_lem_5377 (h_step_24638 j hj) (hu j)]
  have := h s a hres i0 aux_sym_8999
  simp [h_step_6211, div_self h0] at this

variable {ι : Type} {u : ι → L}

theorem AuxNs5679.aux_eq_lem_15137 (hu : R.AuxNs5679 u) (i : ι) : R.valuationDef (u i) = 1 :=
  aux_iff_lem_649.mp (hu.linearIndependent.ne_zero i)

theorem AuxNs5679.alg_hom_sum_le_lem (hu : R.AuxNs5679 u) (s : Finset ι) (c : ι → k) {i : ι}
    (hi : i ∈ s) : R.valuationDef (algebraMap k L (c i)) ≤ R.valuationDef (∑ j ∈ s, c j • u j) := by
  refine alg_hom_sum_le_of_finset_lem_2 hu.mem (fun t d hd j hj => ?_) s c hi
  simp only [alg_hom_eq_lem_411, ← Algebra.smul_def] at hd ⊢
  rw [linearIndependent_iff'.mp hu.linearIndependent t (fun j => R.auxDef_8635 (d j)) hd j hj, map_zero]

theorem AuxNs5679.sum_iff_lem_15 (hu : R.AuxNs5679 u) (s : Finset ι) (c : ι → k) :
    ∑ j ∈ s, c j • u j ∈ R.W ↔ ∀ i ∈ s, c i ∈ R.algHomComapDef_15 := by
  constructor
  · intro h i hi
    rw [ValuationSubring.mem_comap, aux_iff_lem_1694]
    exact (hu.alg_hom_sum_le_lem s c hi).trans (aux_iff_lem_1694.mp h)
  · intro h
    exact R.W.sum_mem fun j hj => (aux_eq_lem_9274 (h j hj) (hu.mem j)).1

theorem AuxNs5679.alg_hom_sum_eq_of_finset_lem_3 (hu : R.AuxNs5679 u) {s : Finset ι} (hs : s.Nonempty)
    (c : ι → k) : ∃ i ∈ s, R.valuationDef (∑ j ∈ s, c j • u j) = R.valuationDef (algebraMap k L (c i)) := by
  obtain ⟨i0, aux_sym_8999, hmax⟩ := s.exists_max_image (fun j => R.valuationDef (algebraMap k L (c j))) hs
  refine ⟨i0, aux_sym_8999, le_antisymm ?_ (hu.alg_hom_sum_le_lem s c aux_sym_8999)⟩
  refine Valuation.map_sum_le _ fun j hj => ?_
  rw [Algebra.smul_def, map_mul, hu.aux_eq_lem_15137, mul_one]
  exact hmax j hj

theorem AuxNs5679.lin_indep_lem_70 (hu : R.AuxNs5679 u) : LinearIndependent k u := by
  refine linearIndependent_iff'.mpr fun s g hg i hi => ?_
  have := hu.alg_hom_sum_le_lem s g hi
  rw [hg, map_zero, le_zero_iff, Valuation.zero_iff] at this
  exact (FaithfulSMul.algebraMap_injective k L) (by rw [this, map_zero])

theorem AuxNs5679.comp {κ : Type} (hu : R.AuxNs5679 u) {e : κ → ι} (he : Function.Injective e) :
    R.AuxNs5679 (u ∘ e) :=
  ⟨fun i => hu.mem (e i), hu.linearIndependent.comp e he⟩

theorem AuxNs5679.submodule_lem_28 (hu : R.AuxNs5679 u) :
    R.submoduleDef_56 (Submodule.span k (Set.range u)) =
      Submodule.span aux_sym_1352 (Set.range fun i => R.aux_sym_269 (u i)) := by
  classical
  apply le_antisymm
  · rw [iff_of_submodule_lem_4]
    intro f hf
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
    by_cases hW : (c.sum fun i a => a • u i) ∈ R.W
    · have hc := (hu.sum_iff_lem_15 c.support c).mp hW
      have hmem : ∀ j ∈ c.support, c j • u j ∈ R.W := fun j hj => (aux_eq_lem_9274 (hc j hj) (hu.mem j)).1
      rw [Finsupp.sum, sum_eq_of_finset_lem_95 hmem]
      refine Submodule.sum_mem _ fun j hj => ?_
      rw [(aux_eq_lem_9274 (hc j hj) (hu.mem j)).2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [aux_eq_zero_lem_384 hW]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact iff_of_submodule_lem_20.mpr ⟨u i, Submodule.subset_span ⟨i, rfl⟩, hu.mem i, rfl⟩

theorem aux_lem_4973 {x : L} (hx : Transcendental aux_sym_1352 (R.aux_sym_269 x)) :
    R.AuxNs5679 fun i : ℕ => x ^ i := by
  have hxW : x ∈ R.W := aux_iff_lem_1694.mpr (aux_eq_lem_1877 hx).le
  refine ⟨fun i => pow_mem hxW i, ?_⟩
  simp only [aux_eq_lem_15916]
  have hinj : LinearMap.ker (aeval (R := aux_sym_1352) (R.aux_sym_269 x)).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx)
  have := (Polynomial.basisMonomials aux_sym_1352).linearIndependent.map' _ hinj
  convert this using 1
  ext i
  simp

theorem aux_lem_4948 {x : L} (hx : Transcendental aux_sym_1352 (R.aux_sym_269 x)) : Transcendental k x := by
  have hli := (aux_lem_4973 (R := R) hx).lin_indep_lem_70
  refine transcendental_iff.mpr fun p hp => ?_
  rw [aeval_eq_sum_range] at hp
  have h0 := linearIndependent_iff'.mp hli _ (fun i => p.coeff i) hp
  ext n
  rw [coeff_zero]
  by_cases hn : n ≤ p.natDegree
  · exact h0 n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  · exact coeff_eq_zero_of_natDegree_lt (not_le.mp hn)

end AuxNs353

end aux_sym_5167.aux_sym_3096
