module
public import Proofs.NumberField.NumberFieldPolyRingHom11

@[expose] public section

namespace AuxNs3019.AuxNs1893

open Complex AuxNs3904

private theorem aux_sym_1103 {α β : Type} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (e : α ≃ᵢ β) {g : ℕ} {p q : α} : AuxNs654 g (e p) (e q) ↔ AuxNs654 g p q := by
  simp only [AuxNs654, e.dist_eq]

private theorem of_dist_lem_7 {α β : Type} [PseudoMetricSpace α]
    [PseudoMetricSpace β] (e : α ≃ᵢ β) {n g b : ℕ} {S Γ : Set β}
    (h : auxDef_7439 n g b (e ⁻¹' S) (e ⁻¹' Γ)) : auxDef_7439 n g b S Γ := by
  rintro u w ⟨hu, h_step_35209, h_step_2567⟩ hw h_step_53232 hwu z hz i
  have hbase : AuxNs1289 g (e ⁻¹' S ∩ e ⁻¹' Γ) (e.symm ∘ u) :=
    ⟨e.symm.injective.comp hu, fun i ↦ by simpa using h_step_35209 i,
      fun i j ↦ by simpa [aux_sym_1103] using (aux_sym_1103 e.symm).2 (h_step_2567 i j)⟩
  have h_step_42453 : AuxNs1615 g (Set.range (e.symm ∘ w)) (e.symm ∘ u) := by
    rintro _ ⟨j, rfl⟩ i
    exact (aux_sym_1103 e.symm).2 (hwu (w j) ⟨j, rfl⟩ i)
  have key := h (e.symm ∘ u) (e.symm ∘ w) hbase (e.symm.injective.comp hw)
    (fun j ↦ by simpa using h_step_53232 j) h_step_42453 (e.symm z) (by simpa using hz) i
  simpa using (aux_sym_1103 e.symm).1 key

theorem aux_lem_23033 : auxDef_12619 := by
  intro G
  let e : ℂ ≃ᵢ EuclideanSpace ℝ (Fin 2) := orthonormalBasisOneI.repr.toIsometryEquiv
  have hS {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : euclideanDistDef_3 S) :
      complexNormDef_10 (e ⁻¹' S) := by
    intro z hz w hw
    obtain ⟨t, ht⟩ := hS _ hz _ hw
    exact ⟨t, by rw [← dist_eq_norm, ← e.dist_eq, ht]⟩
  refine ⟨fun hL g S hRS a b c hab ↦ ?_, fun hC g S hRS c r hr ↦ ?_⟩
  · have h_step_39849 : e ⁻¹' euclideanDef_2 a b c = aux_sym_9995 a b c := by
      ext z
      simp [euclideanDef_2, aux_sym_9995, e]
    exact of_dist_lem_7 e (h_step_39849 ▸ hL g _ (hS hRS) a b c hab)
  · have h_step_51892 : e ⁻¹' Metric.sphere c r = Metric.sphere (e.symm c) r := by
      ext z
      rw [Set.mem_preimage, Metric.mem_sphere, Metric.mem_sphere, ← e.dist_eq,
        e.apply_symm_apply]
    exact of_dist_lem_7 e (h_step_51892 ▸ hC g _ (hS hRS) (e.symm c) r hr)

end AuxNs3019.AuxNs1893
