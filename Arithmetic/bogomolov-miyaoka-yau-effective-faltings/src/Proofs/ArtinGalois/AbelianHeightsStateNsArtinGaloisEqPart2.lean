import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



namespace ArtinGaloisNs2646

theorem artin_galois_eq_lem_7558 {F L : Type} [Field F] [Field L] [Algebra F L] (M : IntermediateField F L)
    (S : Set L) (h : IntermediateField.adjoin F S = ⊤) : IntermediateField.adjoin M S = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ IntermediateField.adjoin F S := h ▸ IntermediateField.mem_top
  have hle : IntermediateField.adjoin F S ≤ (IntermediateField.adjoin M S).restrictScalars F :=
    IntermediateField.adjoin_le_iff.mpr fun s hs => IntermediateField.subset_adjoin M S hs
  exact hle hy

end ArtinGaloisNs2646

theorem artin_galois_eq_lem_5892 : IsCoreArithmeticEqPred702 := by
  intro _ h_step_hyp_31798 h_step_hyp_56674 core_arithmetic_eq_lem_21646 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hℓ hcomm x n r b hk hb f hf
  obtain ⟨M', hM', hadj⟩ := h_step_hyp_31798 𝒰 E L K Ω e ℓ he hℓ hcomm
    (fun k => IntermediateField.adjoin (E k) {x k}) n r b
    fun k => ⟨(hk k).2.1, (hk k).2.2.1, ArtinGaloisNs2646.artin_galois_eq_lem_7558 _ _ (hk k).2.2.2⟩
  have hR := h_step_hyp_56674 𝒰 E L K Ω e ℓ he hℓ hcomm x fun k => (hk k).1
  refine core_arithmetic_eq_lem_21646 K Ω (IntermediateField.adjoin K {ℓ x}) M' r (fun i => ℓ (b i)) ?_ ?_ hb hadj f hf
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact (hM' _).2 ⟨x, rfl, fun k => IntermediateField.mem_adjoin_simple_self _ _⟩
  · intro g hg halg
    obtain ⟨w, rfl, hw⟩ := (hM' g).1 hg
    exact hR.2 w hw halg

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
