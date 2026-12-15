import Proofs.MatrixLinear.PolynomialRingsNs106PolynomialRingsNs74
import Proofs.MatrixLinear.PolynomialRingsNs106LinearMatrixLinearMem

namespace Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106

open Module TensorProduct
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_10056 : IsMatrixLinearEqPred1832 := by
  intro hC hD h_eq_hyp_6110 hK h_eq_hyp_986 k F _ _ _ _ X hg Q Δ hΔ
  have h_step_hyp_17798 : ∀ P' : Place Q.Φ Q.G, ∀ a a' A, Q.CoreArithmeticNs2660 a a' A →
      A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) =
        Q.j (a X.x) - algebraMap Q.Φ Q.G (a' (P'.val (Q.j X.x))) := by
    intro P' a a' A hB
    rw [map_sub, hB.1, Q.frame.1, hB.2.2]
  have keep : ∀ P' : Place Q.Φ Q.G, Q.PolynomialRingsNs910 P' → ∀ a a' A, Q.CoreArithmeticNs2660 a a' A →
      P'.suppSumProdDef 1 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) → ∀ n g, P'.suppSumProdDef n g → P'.suppSumProdDef n (A g) := by
    intro P' hm a a' A hB h1 n g hg'
    have hz := ((hK k F X hg Q).2 P' hm).2.1
    have := ((hD Q.Φ Q.G Q.Y P' _ hz).1 a' A hB.1).1 1 le_rfl h1 n g hg'
    simpa using this
  refine ⟨fun a a' A hB n f hf => keep Δ hΔ.1 a a' A hB ?_ n f hf, ?_⟩
  · rw [h_step_hyp_17798 Δ a a' A hB, hΔ.2, hB.2.1, ← hΔ.2]
    exact Δ.matrix_linear_prop_lem_254 hC.val_fld_4816 (hΔ.1 _)
  · intro P' hm coeff_ne_zero_of_val_lem
    obtain ⟨-, hz, -, θ, hθ⟩ := (hK k F X hg Q).2 P' hm
    have h_step_hyp_23456 : Q.i ≠ θ := by
      intro h
      apply coeff_ne_zero_of_val_lem
      have hP : Q.CoreArithmeticNs238 P' := ⟨hm, fun f => by rw [← hθ f, ← h]⟩
      exact (h_eq_hyp_986 k F X hg Q).unique hP hΔ
    obtain ⟨y, hy⟩ := h_eq_hyp_6110 k F X Q.Φ Q.i θ Q.core_arithmetic_prop_lem_1492 h_step_hyp_23456
    refine ⟨y, fun d a a' A hS hB f hf => ?_⟩
    have hn1 : ¬ P'.suppSumProdDef 1 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := by
      intro h1
      apply hy d a a' hS hB.2.1
      intro f
      have hk := keep P' hm a a' A hB h1 1 _ (P'.matrix_linear_prop_lem_254 hC.val_fld_4816 (hm f))
      rw [map_sub, hB.1, hB.2.2] at hk
      have h2 := P'.matrix_linear_prop_lem_254 hC.val_fld_4816 (hm (a f))
      have h3 := P'.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 h2 hk
      have e : Q.j (a f) - algebraMap Q.Φ Q.G (P'.val (Q.j (a f))) -
          (Q.j (a f) - algebraMap Q.Φ Q.G (a' (P'.val (Q.j f)))) =
          algebraMap Q.Φ Q.G (a' (P'.val (Q.j f)) - P'.val (Q.j (a f))) := by
        rw [map_sub]; ring
      rw [e] at h3
      have := P'.abs_eq_zero_lem_240 hC.val_fld_270 h3
      rw [hθ, hθ]
      exact sub_eq_zero.1 this
    have h_step_hyp_46006 : P'.suppSumProdDef 0 (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := by
      rw [h_step_hyp_17798 P' a a' A hB]
      simpa using P'.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 (hm _) (P'.artin_galois_eq_lem_1500 hC.val_fld_270 _)
    have h_step_hyp_11710 : A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x)) ≠ 0 := fun h => hn1 (Or.inl h)
    have h_step_hyp_30152 : P'.nat_deg_exists_lem (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) = 0 := by
      have h0 := (P'.matrix_linear_iff_lem_570 h_step_hyp_11710).1 h_step_hyp_46006
      have h1 : ¬ 1 ≤ P'.nat_deg_exists_lem (A (Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x))) := fun h => hn1 (Or.inr h)
      omega
    exact ((hD Q.Φ Q.G Q.Y P' _ hz).1 a' A hB.1).2.2 h_step_hyp_11710 h_step_hyp_30152 f hf

end Arithmetic2.CoreArithmeticNs3662.PolynomialRingsNs106
