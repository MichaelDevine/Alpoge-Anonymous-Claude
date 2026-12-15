import Proofs.ArtinGalois.Data2SumProdStruct
import Proofs.ArtinGalois.Data2ArtinGaloisNe

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem LinearRecurrenceNs4.mul {k K : Type} [Field k] [Field K] [Algebra k K] {X : Frame k K} {w r : ℕ} {f : Fin r → K}
    (h : LinearRecurrenceNs4 X w f) {c : Matrix (Fin r) (Fin r) k} (hc : c.det ≠ 0) : LinearRecurrenceNs4 X w fun i => ∑ j, c i j • f j := by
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

theorem artin_galois_eq_lem_994 : IsMatrixLinearEqPred36 := by
  intro sp en no k K _ _ _ _ g n₀ n₁ m s r N L L' L₁ z X b e u hf hm hL' hL₁ A q c hc
  obtain ⟨M, Q, hQ⟩ := en k K X s b hf.branch L
  obtain ⟨M', Q', hQ'⟩ := en k K X s b hf.branch L'
  obtain ⟨M₁, Q₁, hQ₁⟩ := en k K X s b hf.branch L₁
  obtain ⟨⟨f₁, h₁⟩, h⟩ := sum_exists_lem sp X hf.genus hf.low.1
  obtain ⟨f, h⟩ := h m hm
  obtain ⟨σ', f', a1, a2⟩ := (no k K X s b hf.branch L' m M' Q' _ f (by omega) hL' hQ' (LinearRecurrenceNs4.convex_measure_mem_lem_12 h) h).1
  obtain ⟨σ₁, f₁', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (no k K X s b hf.branch L₁ 1 M₁ Q₁ _ f₁ one_pos hL₁ hQ₁ (LinearRecurrenceNs4.convex_measure_mem_lem_12 h₁) h₁).1
  have hw := (witt_subspace_le_lem_868 n₀ n₁).2.2.2.2
  have polynomial_rings_not_lem_24 (f : Fin (dim g (2 * n₀ + n₁ + 1)) → K) (h : LinearRecurrenceNs4 X _ f) :=
    no k K X s b hf.branch L _ M Q _ f (Nat.succ_pos _) hf.coreArithmeticDef_826.1 hQ (LinearRecurrenceNs4.convex_measure_mem_lem_12 h) h
  obtain ⟨σ, e', c1, c2⟩ := (polynomial_rings_not_lem_24 _ (hf.basis _ hw).1).1
  have hb (ν w) (hw : w ∈ convex_measure_le_of_zmod_lem n₀ n₁) := LinearRecurrenceNs4.mul (hf.basis w hw).1 ((hc ν).2 w hw)
  exact ⟨M, M', M₁, σ, σ', σ₁, f', f₁', Q, Q', Q₁, ⟨hf.low.1, hf.low.2.1, hf.low.2.2, hm⟩, hf.genus, hf.branch,
    ⟨hQ, hQ', hQ₁⟩, ⟨hf.coreArithmeticDef_826.1, hL', hL₁⟩, fun ν => ⟨(hc ν).1, ((polynomial_rings_not_lem_24 _ (hb ν _ hw)).2 σ e' c1 c2).1, hb ν⟩, ⟨a1, mvpoly_poly_eq_lem_1986⟩,
    a2, polynomial_rings_eq_lem_4406⟩

end Arithmetic2.Parshin.Data2
