import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation29
import Proofs.IntermediateField.IntermediateFieldDerivationFinrankNe

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxStruct29

open Module AuxNs6291 IntermediateField aux_sym_170 AuxNs96 Filter AuxNs5946 Val
open scoped Classical NNReal

theorem AuxNs146.mul {k K : Type} [Field k] [Field K] [Algebra k K] {X : Frame k K} {w r : ℕ} {f : Fin r → K}
    (h : AuxNs146 X w f) {c : Matrix (Fin r) (Fin r) k} (hc : c.det ≠ 0) : AuxNs146 X w fun i => ∑ j, c i j • f j := by
  have hi : LinearIndependent k fun i => ∑ j, c i j • f j := by
    have h1 := (Matrix.linearIndependent_rows_iff_isUnit (A := c)).mpr
      ((Matrix.isUnit_iff_isUnit_det c).mpr (Ne.isUnit hc))
    exact h1.map' (Fintype.linearCombination k f)
      (LinearMap.ker_eq_bot.mpr h.1.fintypeLinearCombination_injective)
  refine ⟨hi, ?_⟩
  rw [← h.2]
  have := FiniteDimensional.span_of_finite k (Set.finite_range f)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [finrank_span_eq_card hi, finrank_span_eq_card h.1]

theorem aux_lem_3353 : auxDef_544 := by
  intro sp en no k K _ _ _ _ g n₀ n₁ m s r N L L' L₁ z X b e u hf hm hL' hL₁ A q c hc
  obtain ⟨M, Q, hQ⟩ := en k K X s b hf.branch L
  obtain ⟨M', Q', hQ'⟩ := en k K X s b hf.branch L'
  obtain ⟨M₁, Q₁, hQ₁⟩ := en k K X s b hf.branch L₁
  obtain ⟨⟨f₁, h₁⟩, h⟩ := aux_lem_44 sp X hf.aux_sym_2928 hf.low.1
  obtain ⟨f, h⟩ := h m hm
  obtain ⟨σ', f', a1, a2⟩ := (no k K X s b hf.branch L' m M' Q' _ f (by omega) hL' hQ' (AuxNs146.aux_sym_208 h) h).1
  obtain ⟨σ₁, f₁', aux_sym_8407, aux_sym_6691⟩ := (no k K X s b hf.branch L₁ 1 M₁ Q₁ _ f₁ one_pos hL₁ hQ₁ (AuxNs146.aux_sym_208 h₁) h₁).1
  have hw := (aux_lem_21222 n₀ n₁).2.2.2.2
  have aux_sym_6544 (f : Fin (dim g (2 * n₀ + n₁ + 1)) → K) (h : AuxNs146 X _ f) :=
    no k K X s b hf.branch L _ M Q _ f (Nat.succ_pos _) hf.aux_sym_3124.1 hQ (AuxNs146.aux_sym_208 h) h
  obtain ⟨σ, e', c1, c2⟩ := (aux_sym_6544 _ (hf.basis _ hw).1).1
  have hb (ν w) (hw : w ∈ aux_decl_303 n₀ n₁) := AuxNs146.mul (hf.basis w hw).1 ((hc ν).2 w hw)
  exact ⟨M, M', M₁, σ, σ', σ₁, f', f₁', Q, Q', Q₁, ⟨hf.low.1, hf.low.2.1, hf.low.2.2, hm⟩, hf.aux_sym_2928, hf.branch,
    ⟨hQ, hQ', hQ₁⟩, ⟨hf.aux_sym_3124.1, hL', hL₁⟩, fun ν => ⟨(hc ν).1, ((aux_sym_6544 _ (hb ν _ hw)).2 σ e' c1 c2).1, hb ν⟩, ⟨a1, aux_sym_8407⟩,
    a2, aux_sym_6691⟩

end aux_sym_5167.AuxNs6225.AuxStruct29
