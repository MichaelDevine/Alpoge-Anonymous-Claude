module
public import Proofs.ArtinGalois.CurveReductionIff396

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}

theorem sum_le_lem_1332 {M ι : Type} [Field M] [Algebra M L] {u : ι → L} (hu : ∀ i, u i ∈ R.W)
    (h : ∀ (s : Finset ι) (c : ι → M), ∑ i ∈ s, R.combinatoricsGraphDef_30 (algebraMap M L (c i)) * R.combinatoricsGraphDef_30 (u i) = 0 →
      ∀ i ∈ s, R.combinatoricsGraphDef_30 (algebraMap M L (c i)) = 0)
    (s : Finset ι) (c : ι → M) {i : ι} (hi : i ∈ s) :
    R.artinGaloisDef_2 (algebraMap M L (c i)) ≤ R.artinGaloisDef_2 (∑ j ∈ s, c j • u j) := by
  classical
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390, hmax⟩ := s.exists_max_image (fun j => R.artinGaloisDef_2 (algebraMap M L (c j))) ⟨i, hi⟩
  refine (hmax i hi).trans ?_
  by_cases h0 : c i0 = 0
  · simp [h0]
  have abs_sum_le_lem_246 : 0 < R.artinGaloisDef_2 (algebraMap M L (c i0)) := by
    rw [zero_lt_iff, Ne, Valuation.zero_iff, map_eq_zero]
    exact h0
  by_contra hlt
  rw [not_le] at hlt
  set a : ι → M := fun j => c j / c i0 with h_step_hyp_7092
  have hva : ∀ j, R.artinGaloisDef_2 (algebraMap M L (a j)) =
      R.artinGaloisDef_2 (algebraMap M L (c j)) / R.artinGaloisDef_2 (algebraMap M L (c i0)) := by
    intro j
    simp only [h_step_hyp_7092, map_div₀]
  have h_step_hyp_27878 : ∀ j ∈ s, algebraMap M L (a j) ∈ R.W := by
    intro j hj
    rw [val_iff_lem_396, hva j, div_le_one₀ abs_sum_le_lem_246]
    exact hmax j hj
  have hS : ∑ j ∈ s, c j • u j = c i0 • ∑ j ∈ s, a j • u j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, h_step_hyp_7092, mul_div_cancel₀ _ h0]
  have hlt' : R.artinGaloisDef_2 (∑ j ∈ s, a j • u j) < 1 := by
    rw [hS, Algebra.smul_def, map_mul] at hlt
    have := hlt
    rw [← mul_one (R.artinGaloisDef_2 (algebraMap M L (c i0))), mul_assoc, one_mul] at this
    exact (mul_lt_mul_iff_right₀ abs_sum_le_lem_246).mp this
  have hmem : ∀ j ∈ s, a j • u j ∈ R.W := fun j hj => by
    rw [Algebra.smul_def]
    exact mul_mem (h_step_hyp_27878 j hj) (hu j)
  have h_step_hyp_19612 : ∑ j ∈ s, a j • u j ∈ R.W := R.W.sum_mem hmem
  have hres : ∑ j ∈ s, R.combinatoricsGraphDef_30 (algebraMap M L (a j)) * R.combinatoricsGraphDef_30 (u j) = 0 := by
    rw [← (val_iff_lem_16 h_step_hyp_19612).mpr hlt', sum_mem_lem_1140 hmem]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Algebra.smul_def, polynomial_rings_eq_lem_2366 (h_step_hyp_27878 j hj) (hu j)]
  have := h s a hres i0 matrix_linear_eq_zero_lem_1390
  simp [h_step_hyp_7092, div_self h0] at this

variable {ι : Type} {u : ι → L}

theorem MatrixLinearNs2368.val_eq_lem_416 (hu : R.MatrixLinearNs2368 u) (i : ι) : R.artinGaloisDef_2 (u i) = 1 :=
  polynomial_rings_iff_of_val_lem_4.mp (hu.linearIndependent.ne_zero i)

theorem MatrixLinearNs2368.sum_le_lem_1324 (hu : R.MatrixLinearNs2368 u) (s : Finset ι) (c : ι → k) {i : ι}
    (hi : i ∈ s) : R.artinGaloisDef_2 (algebraMap k L (c i)) ≤ R.artinGaloisDef_2 (∑ j ∈ s, c j • u j) := by
  refine sum_le_lem_1332 hu.mem (fun t d hd j hj => ?_) s c hi
  simp only [artin_galois_eq_lem_10354, ← Algebra.smul_def] at hd ⊢
  rw [linearIndependent_iff'.mp hu.linearIndependent t (fun j => R.submoduleDef_212 (d j)) hd j hj, map_zero]

theorem MatrixLinearNs2368.sum_iff_lem_46 (hu : R.MatrixLinearNs2368 u) (s : Finset ι) (c : ι → k) :
    ∑ j ∈ s, c j • u j ∈ R.W ↔ ∀ i ∈ s, c i ∈ R.matrixLinearDef_1540 := by
  constructor
  · intro h i hi
    rw [ValuationSubring.mem_comap, val_iff_lem_396]
    exact (hu.sum_le_lem_1324 s c hi).trans (val_iff_lem_396.mp h)
  · intro h
    exact R.W.sum_mem fun j hj => (artin_galois_mem_lem_782 (h j hj) (hu.mem j)).1

theorem MatrixLinearNs2368.sum_exists_lem_220 (hu : R.MatrixLinearNs2368 u) {s : Finset ι} (hs : s.Nonempty)
    (c : ι → k) : ∃ i ∈ s, R.artinGaloisDef_2 (∑ j ∈ s, c j • u j) = R.artinGaloisDef_2 (algebraMap k L (c i)) := by
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390, hmax⟩ := s.exists_max_image (fun j => R.artinGaloisDef_2 (algebraMap k L (c j))) hs
  refine ⟨i0, matrix_linear_eq_zero_lem_1390, le_antisymm ?_ (hu.sum_le_lem_1324 s c matrix_linear_eq_zero_lem_1390)⟩
  refine Valuation.map_sum_le _ fun j hj => ?_
  rw [Algebra.smul_def, map_mul, hu.val_eq_lem_416, mul_one]
  exact hmax j hj

theorem MatrixLinearNs2368.lin_indep_eq_lem_90 (hu : R.MatrixLinearNs2368 u) : LinearIndependent k u := by
  refine linearIndependent_iff'.mpr fun s g hg i hi => ?_
  have := hu.sum_le_lem_1324 s g hi
  rw [hg, map_zero, le_zero_iff, Valuation.zero_iff] at this
  exact (FaithfulSMul.algebraMap_injective k L) (by rw [this, map_zero])

theorem MatrixLinearNs2368.comp {κ : Type} (hu : R.MatrixLinearNs2368 u) {e : κ → ι} (he : Function.Injective e) :
    R.MatrixLinearNs2368 (u ∘ e) :=
  ⟨fun i => hu.mem (e i), hu.linearIndependent.comp e he⟩

theorem MatrixLinearNs2368.submodule_eq_lem_462 (hu : R.MatrixLinearNs2368 u) :
    R.submoduleSubmoduleDef_6 (Submodule.span k (Set.range u)) =
      Submodule.span coreArithmeticDef_352 (Set.range fun i => R.combinatoricsGraphDef_30 (u i)) := by
  classical
  apply le_antisymm
  · rw [artin_galois_iff_of_submodule_lem]
    intro f hf
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
    by_cases hW : (c.sum fun i a => a • u i) ∈ R.W
    · have hc := (hu.sum_iff_lem_46 c.support c).mp hW
      have hmem : ∀ j ∈ c.support, c j • u j ∈ R.W := fun j hj => (artin_galois_mem_lem_782 (hc j hj) (hu.mem j)).1
      rw [Finsupp.sum, sum_mem_lem_1140 hmem]
      refine Submodule.sum_mem _ fun j hj => ?_
      rw [(artin_galois_mem_lem_782 (hc j hj) (hu.mem j)).2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [artin_galois_eq_zero_lem_152 hW]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact artin_galois_iff_of_submodule_lem_6.mpr ⟨u i, Submodule.subset_span ⟨i, rfl⟩, hu.mem i, rfl⟩

theorem matrix_linear_eq_lem_2108 {x : L} (hx : Transcendental coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)) :
    R.MatrixLinearNs2368 fun i : ℕ => x ^ i := by
  have hxW : x ∈ R.W := val_iff_lem_396.mpr (artin_galois_eq_lem_1108 hx).le
  refine ⟨fun i => pow_mem hxW i, ?_⟩
  simp only [abs_ne_zero_lem_310]
  have hinj : LinearMap.ker (aeval (R := coreArithmeticDef_352) (R.combinatoricsGraphDef_30 x)).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx)
  have := (Polynomial.basisMonomials coreArithmeticDef_352).linearIndependent.map' _ hinj
  convert this using 1
  ext i
  simp

theorem matrix_linear_eq_lem_2086 {x : L} (hx : Transcendental coreArithmeticDef_352 (R.combinatoricsGraphDef_30 x)) : Transcendental k x := by
  have hli := (matrix_linear_eq_lem_2108 (R := R) hx).lin_indep_eq_lem_90
  refine transcendental_iff.mpr fun p hp => ?_
  rw [aeval_eq_sum_range] at hp
  have h0 := linearIndependent_iff'.mp hli _ (fun i => p.coeff i) hp
  ext n
  rw [coeff_zero]
  by_cases hn : n ≤ p.natDegree
  · exact h0 n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  · exact coeff_eq_zero_of_natDegree_lt (not_le.mp hn)

end MatrixLinearNs112

end Arithmetic2.CurveReduction
