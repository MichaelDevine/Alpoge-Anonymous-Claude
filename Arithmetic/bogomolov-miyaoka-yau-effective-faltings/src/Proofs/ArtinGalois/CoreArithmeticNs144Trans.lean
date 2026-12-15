module
public import Proofs.ArtinGalois.CoreArithmeticNs144DefsLePred10

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CoreArithmeticNs144

variable {M : Type} [Field M] [CharZero M] {O : ValuationSubring M}

theorem SchemesCurvesNs66.trans {K₀ K₁ K₂ : IntermediateField ℚ M} (h₀₁ : SchemesCurvesNs66 O K₀ K₁) (h₁₂ : SchemesCurvesNs66 O K₁ K₂)
    (hle : K₀ ≤ K₁) : SchemesCurvesNs66 O K₀ K₂ := by
  intro Ξ h_step_hyp_60028
  obtain ⟨h_step_hyp_61210, h_step_hyp_9166, h₁⟩ := h₁₂ Ξ h_step_hyp_60028
  obtain ⟨h_step_hyp_29174, h_mem_hyp_4072, h₀⟩ := h₀₁ h_step_hyp_61210 h_step_hyp_9166
  refine ⟨h_step_hyp_29174, h_mem_hyp_4072, fun strict D hD => ?_⟩
  obtain ⟨D₁, h_le_hyp_11480, hb₁⟩ := h₀ strict D hD
  obtain ⟨D₂, h_le_hyp_440, hb₂⟩ := h₁ strict D₁ hb₁
  exact ⟨D₂, fun x hx => (h_le_hyp_440 x (hle hx)).trans (h_le_hyp_11480 x hx), hb₂⟩

def IsArtinGaloisIffPred98 (K : IntermediateField ℚ M) : IntermediateField ℚ M :=
  (algebraicClosure K M).restrictScalars ℚ

theorem artin_galois_iff_lem_476 {K : IntermediateField ℚ M} {x : M} : x ∈ IsArtinGaloisIffPred98 K ↔ IsAlgebraic K x := by
  rw [IsArtinGaloisIffPred98, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem artin_galois_le_lem_754 (K : IntermediateField ℚ M) : K ≤ IsArtinGaloisIffPred98 K := fun x hx =>
  artin_galois_iff_lem_476.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : K))

theorem artin_galois_eq_lem_1734 [IsAlgClosed M] (K : IntermediateField ℚ M) : IsAlgClosed (IsArtinGaloisIffPred98 K) :=
  (IsAlgClosure.isAlgClosed (R := K) : IsAlgClosed (algebraicClosure K M))

theorem artin_galois_prop_lem_642 [IsAlgClosed M] (alg : ArtinGaloisStruct72) (h_step_hyp_388 : ∀ q : ℚ, (q : M) ∈ O)
    (K : IntermediateField ℚ M) : SchemesCurvesNs66 O K (IsArtinGaloisIffPred98 K) := by
  classical
  intro Ξ h_step_hyp_60028
  choose! h_step_hyp_29174 h_mem_hyp_4072 h using fun x (hx : x ∈ Ξ) => alg M O h_step_hyp_388 K x (artin_galois_iff_lem_476.1 (h_step_hyp_60028 x hx))
  refine ⟨Ξ.biUnion h_step_hyp_29174, fun g hg => ?_, fun strict D hD => ⟨D, fun _ _ => rfl, fun x hx =>
    h x hx strict D fun g hg => hD g (Finset.mem_biUnion.2 ⟨x, hx, hg⟩)⟩⟩
  obtain ⟨x, hx, hg⟩ := Finset.mem_biUnion.1 hg
  exact h_mem_hyp_4072 x hx g hg

theorem artin_galois_exists_lem_308 : IsArtinGaloisEqPred844 := by
  intro alg simple M _ _ _ O h_step_hyp_388 K₀
  classical
  have key : ∀ s : Finset M, ∃ L : IntermediateField ℚ M,
      K₀ ≤ L ∧ IsAlgClosed L ∧ (∀ x ∈ s, x ∈ L) ∧ SchemesCurvesNs66 O K₀ L := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · exact ⟨IsArtinGaloisIffPred98 K₀, artin_galois_le_lem_754 K₀, artin_galois_eq_lem_1734 K₀, by simp,
        artin_galois_prop_lem_642 alg h_step_hyp_388 K₀⟩
    · intro x s _ ih
      obtain ⟨L, hKL, hL, hs, schemes_curves_eq_lem_3492⟩ := ih
      have h_mem_hyp_3192 : L ≤ L ⊔ IntermediateField.adjoin ℚ {x} := le_sup_left
      have hx : x ∈ L ⊔ IntermediateField.adjoin ℚ {x} :=
        (le_sup_right : IntermediateField.adjoin ℚ {x} ≤ L ⊔ _) (IntermediateField.mem_adjoin_simple_self ℚ x)
      refine ⟨IsArtinGaloisIffPred98 (L ⊔ IntermediateField.adjoin ℚ {x}),
        hKL.trans (h_mem_hyp_3192.trans (artin_galois_le_lem_754 _)), artin_galois_eq_lem_1734 _, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact artin_galois_le_lem_754 _ hx
        · exact artin_galois_le_lem_754 _ (h_mem_hyp_3192 (hs y hy))
      · exact (schemes_curves_eq_lem_3492.trans (simple M O L hL x) hKL).trans (artin_galois_prop_lem_642 alg h_step_hyp_388 _) (hKL.trans h_mem_hyp_3192)
  intro Ξ _
  obtain ⟨L, -, -, hs, schemes_curves_eq_lem_3492⟩ := key Ξ
  exact schemes_curves_eq_lem_3492 Ξ hs

end Arithmetic2.V.CoreArithmeticNs144
