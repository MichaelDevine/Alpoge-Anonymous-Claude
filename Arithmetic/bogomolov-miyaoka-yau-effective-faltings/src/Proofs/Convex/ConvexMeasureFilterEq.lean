import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)

namespace AuxNs1928

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Manifold
open AuxNs5459 (AuxStruct22)

theorem aux_decl_21 (n : ℕ) (B : Set (AuxStruct22 n)) (τ : AuxStruct22 n → ℝ) (hB : IsOpen B)
    (hτ : auxDef_9720 B τ) : ∃ (k : ℕ) (O : Fin k → Set (AuxStruct22 n)) (t : Fin k → AuxStruct22 n → ℝ),
    (∀ i, IsOpen (O i) ∧ Convex ℝ (O i) ∧ O i ⊆ B ∧ auxDef_9720 (O i) (t i)) ∧ τ = ∑ i, t i := by
  obtain ⟨hs, hc, hsub, hnn⟩ := hτ
  have hr : ∀ x ∈ tsupport τ, ∃ r > 0, ball x r ⊆ B :=
    fun x hx => Metric.isOpen_iff.1 hB x (hsub hx)
  choose! r hr0 h_step_16523 using hr
  obtain ⟨s, hsK, hcov⟩ := (hc : IsCompact (tsupport τ)).elim_nhds_subcover
    (fun x => ball x (r x)) (fun x hx => ball_mem_nhds x (hr0 x hx))
  let e := s.equivFin
  let c : Fin s.card → AuxStruct22 n := fun i => (e.symm i : AuxStruct22 n)
  have h_step_55273 : ∀ i, c i ∈ tsupport τ := fun i => hsK _ (e.symm i).2
  let O : Fin s.card → Set (AuxStruct22 n) := fun i => ball (c i) (r (c i))
  have hcover : tsupport τ ⊆ ⋃ i, O i := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
    refine mem_iUnion.2 ⟨e ⟨y, hy⟩, ?_⟩
    simpa [O, c] using hxy
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, AuxStruct22 n)
    (isClosed_tsupport τ) O (fun i => isOpen_ball) hcover
  refine ⟨s.card, O, fun i x => f i x * τ x, fun i => ⟨isOpen_ball, convex_ball _ _,
    h_step_16523 _ (h_step_55273 i), ?_, ?_, ?_, ?_⟩, ?_⟩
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

end AuxNs1928

theorem AuxNs1928 : sumDef_8 := by
  intro n B τ hB hτ
  exact aux_sym_5167.aux_sym_7962.AuxNs289.AuxNs1928.aux_decl_21 n B τ hB hτ

end aux_sym_5167.aux_sym_7962.AuxNs289
