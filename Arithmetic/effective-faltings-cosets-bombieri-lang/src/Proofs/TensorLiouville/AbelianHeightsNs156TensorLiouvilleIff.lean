module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoreArithmeticNs3112

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open Complex MatrixLinearNs1572

private theorem tensor_liouville_iff_lem_8 {α β : Type} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (e : α ≃ᵢ β) {g : ℕ} {p q : α} : AbelianHeightsFieldNs g (e p) (e q) ↔ AbelianHeightsFieldNs g p q := by
  simp only [AbelianHeightsFieldNs, e.dist_eq]

private theorem tensor_liouville_prop_lem_78 {α β : Type} [PseudoMetricSpace α]
    [PseudoMetricSpace β] (e : α ≃ᵢ β) {n g b : ℕ} {S Γ : Set β}
    (h : IsEuclidInjMemPred n g b (e ⁻¹' S) (e ⁻¹' Γ)) : IsEuclidInjMemPred n g b S Γ := by
  rintro u w ⟨hu, h_step_hyp_39884, h_step_hyp_2964⟩ hw h_step_hyp_60128 hwu z hz i
  have hbase : CombinatoricsGraphNs176 g (e ⁻¹' S ∩ e ⁻¹' Γ) (e.symm ∘ u) :=
    ⟨e.symm.injective.comp hu, fun i ↦ by simpa using h_step_hyp_39884 i,
      fun i j ↦ by simpa [tensor_liouville_iff_lem_8] using (tensor_liouville_iff_lem_8 e.symm).2 (h_step_hyp_2964 i j)⟩
  have h_step_hyp_47996 : TensorLiouvilleNs52 g (Set.range (e.symm ∘ w)) (e.symm ∘ u) := by
    rintro _ ⟨j, rfl⟩ i
    exact (tensor_liouville_iff_lem_8 e.symm).2 (hwu (w j) ⟨j, rfl⟩ i)
  have key := h (e.symm ∘ u) (e.symm ∘ w) hbase (e.symm.injective.comp hw)
    (fun j ↦ by simpa using h_step_hyp_60128 j) h_step_hyp_47996 (e.symm z) (by simpa using hz) i
  simpa using (tensor_liouville_iff_lem_8 e.symm).1 key

theorem euclid_eq_lem_14 : IsAbelianHeightsEqPred1042 := by
  intro G
  let e : ℂ ≃ᵢ EuclideanSpace ℝ (Fin 2) := orthonormalBasisOneI.repr.toIsometryEquiv
  have hS {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsEuclidExistsPred S) :
      IsNormExistsPred32 (e ⁻¹' S) := by
    intro z hz w hw
    obtain ⟨t, ht⟩ := hS _ hz _ hw
    exact ⟨t, by rw [← dist_eq_norm, ← e.dist_eq, ht]⟩
  refine ⟨fun hL g S hRS a b c hab ↦ ?_, fun hC g S hRS c r hr ↦ ?_⟩
  · have h_step_hyp_45128 : e ⁻¹' euclidAbsDef a b c = absDef_524 a b c := by
      ext z
      simp [euclidAbsDef, absDef_524, e]
    exact tensor_liouville_prop_lem_78 e (h_step_hyp_45128 ▸ hL g _ (hS hRS) a b c hab)
  · have h_mem_hyp_4036 : e ⁻¹' Metric.sphere c r = Metric.sphere (e.symm c) r := by
      ext z
      rw [Set.mem_preimage, Metric.mem_sphere, Metric.mem_sphere, ← e.dist_eq,
        e.apply_symm_apply]
    exact tensor_liouville_prop_lem_78 e (h_mem_hyp_4036 ▸ hC g _ (hS hRS) (e.symm c) r hr)

end Corollaries.AbelianHeightsNs156
