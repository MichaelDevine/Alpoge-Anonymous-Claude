import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)

namespace ConvexMeasureNs590

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Manifold
open Hyperbolic (Space2)

theorem ideal_exists_of_prime_lem (n : ℕ) (B : Set (Space2 n)) (τ : Space2 n → ℝ) (hB : IsOpen B)
    (hτ : IsCombinatoricsGraphEqPred20 B τ) : ∃ (k : ℕ) (O : Fin k → Set (Space2 n)) (t : Fin k → Space2 n → ℝ),
    (∀ i, IsOpen (O i) ∧ Convex ℝ (O i) ∧ O i ⊆ B ∧ IsCombinatoricsGraphEqPred20 (O i) (t i)) ∧ τ = ∑ i, t i := by
  obtain ⟨hs, hc, hsub, hnn⟩ := hτ
  have hr : ∀ x ∈ tsupport τ, ∃ r > 0, ball x r ⊆ B :=
    fun x hx => Metric.isOpen_iff.1 hB x (hsub hx)
  choose! r hr0 h_step_hyp_18696 using hr
  obtain ⟨s, hsK, hcov⟩ := (hc : IsCompact (tsupport τ)).elim_nhds_subcover
    (fun x => ball x (r x)) (fun x hx => ball_mem_nhds x (hr0 x hx))
  let e := s.equivFin
  let c : Fin s.card → Space2 n := fun i => (e.symm i : Space2 n)
  have h_le_hyp_15204 : ∀ i, c i ∈ tsupport τ := fun i => hsK _ (e.symm i).2
  let O : Fin s.card → Set (Space2 n) := fun i => ball (c i) (r (c i))
  have hcover : tsupport τ ⊆ ⋃ i, O i := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
    refine mem_iUnion.2 ⟨e ⟨y, hy⟩, ?_⟩
    simpa [O, c] using hxy
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Space2 n)
    (isClosed_tsupport τ) O (fun i => isOpen_ball) hcover
  refine ⟨s.card, O, fun i x => f i x * τ x, fun i => ⟨isOpen_ball, convex_ball _ _,
    h_step_hyp_18696 _ (h_le_hyp_15204 i), ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (contMDiff_iff_contDiff.1 (f i).contMDiff).mul hs
  · exact hc.mul_left
  · exact tsupport_mul_subset_left.trans (hf i)
  · exact fun x => mul_nonneg (f.nonneg i x) (hnn x)
  · funext x
    rw [Finset.sum_apply]
    by_cases hx : x ∈ tsupport τ
    · have h1 := f.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h1
      rw [← Finset.sum_mul, h1, one_mul]
    · have h0 : τ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [h0]

end ConvexMeasureNs590

theorem ConvexMeasureNs590 : IsSumExistsPred6 := by
  intro n B τ hB hτ
  exact Arithmetic2.MilnorWood.CoreArithmeticNs144.ConvexMeasureNs590.ideal_exists_of_prime_lem n B τ hB hτ

end Arithmetic2.MilnorWood.CoreArithmeticNs144
