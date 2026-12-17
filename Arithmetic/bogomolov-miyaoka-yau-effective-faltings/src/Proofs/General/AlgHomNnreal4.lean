import Proofs.Valuation.ValuationDerivationPoly2
import Proofs.Valuation.ValuationDerivationSubmoduleMem

namespace aux_sym_5167.AuxNs6291.AuxNs417

open Module TensorProduct
open scoped NNReal Classical

theorem aux_lem_13011 : auxDef_12951 := by
  intro hC hD h_step_35244 hK h_step_5815 k F _ _ _ _ X hg Q Δ hΔ
  have h_step_15700 : ∀ P' : aux_sym_9762 Q.Φ Q.G, ∀ a a' A, Q.AuxNs4553 a a' A →
      A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) =
        Q.j (a X.x) - algebraMap Q.Φ Q.G (a' (P'.val (Q.j X.x))) := by
    intro P' a a' A hB
    rw [map_sub, hB.1, Q.frame.1, hB.2.2]
  have keep : ∀ P' : aux_sym_9762 Q.Φ Q.G, Q.AuxNs2755 P' → ∀ a a' A, Q.AuxNs4553 a a' A →
      P'.aux_decl_218 1 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) → ∀ n g, P'.aux_decl_218 n g → P'.aux_decl_218 n (A g) := by
    intro P' hm a a' A hB h1 n g hg'
    have hz := ((hK k F X hg Q).2 P' hm).2.1
    have := ((hD Q.Φ Q.G Q.Y P' _ hz).1 a' A hB.1).1 1 le_rfl h1 n g hg'
    simpa using this
  refine ⟨fun a a' A hB n f hf => keep Δ hΔ.1 a a' A hB ?_ n f hf, ?_⟩
  · rw [h_step_15700 Δ a a' A hB, hΔ.2, hB.2.1, ← hΔ.2]
    exact Δ.aux_sym_1310 hC.aux_sym_7926 (hΔ.1 _)
  · intro P' hm aux_sym_8036
    obtain ⟨-, hz, -, θ, hθ⟩ := (hK k F X hg Q).2 P' hm
    have h_step_20762 : Q.i ≠ θ := by
      intro h
      apply aux_sym_8036
      have hP : Q.AuxNs463 P' := ⟨hm, fun f => by rw [← hθ f, ← h]⟩
      exact (h_step_5815 k F X hg Q).unique hP hΔ
    obtain ⟨y, hy⟩ := h_step_35244 k F X Q.Φ Q.i θ Q.aux_sym_4310 h_step_20762
    refine ⟨y, fun d a a' A hS hB f hf => ?_⟩
    have hn1 : ¬ P'.aux_decl_218 1 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := by
      intro h1
      apply hy d a a' hS hB.2.1
      intro f
      have hk := keep P' hm a a' A hB h1 1 _ (P'.aux_sym_1310 hC.aux_sym_7926 (hm f))
      rw [map_sub, hB.1, hB.2.2] at hk
      have h2 := P'.aux_sym_1310 hC.aux_sym_7926 (hm (a f))
      have h3 := P'.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 h2 hk
      have e : Q.j (a f) - algebraMap Q.Φ Q.G (P'.val (Q.j (a f))) -
          (Q.j (a f) - algebraMap Q.Φ Q.G (a' (P'.val (Q.j f)))) =
          algebraMap Q.Φ Q.G (a' (P'.val (Q.j f)) - P'.val (Q.j (a f))) := by
        rw [map_sub]; ring
      rw [e] at h3
      have := P'.eq_zero_of_alg_hom_lem_28 hC.fld_124 h3
      rw [hθ, hθ]
      exact sub_eq_zero.1 this
    have h_step_40614 : P'.aux_decl_218 0 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := by
      rw [h_step_15700 P' a a' A hB]
      simpa using P'.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 (hm _) (P'.aux_sym_1816 hC.fld_124 _)
    have h_step_10306 : A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) ≠ 0 := fun h => hn1 (Or.inl h)
    have h_step_26621 : P'.aux_sym_61 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) = 0 := by
      have h0 := (P'.aux_iff_lem_967 h_step_10306).1 h_step_40614
      have h1 : ¬ 1 ≤ P'.aux_sym_61 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := fun h => hn1 (Or.inr h)
      omega
    exact ((hD Q.Φ Q.G Q.Y P' _ hz).1 a' A hB.1).2.2 h_step_10306 h_step_26621 f hf

end aux_sym_5167.AuxNs6291.AuxNs417
