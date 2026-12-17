import Proofs.Scheme.SchemeDerivationMvpoly
import Proofs.MvPolynomial.MvpolyMatrixDet239

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology Set

theorem aux_lem_31816 (h4 : auxDef_11251) (h_step_21241 : auxDef_12317) : complexDef_491 := by
  intro g r 𝔩 T₀ hN
  obtain ⟨D', Φ, Ξ, hC⟩ := h_step_21241 g r 𝔩 T₀ hN
  have aux_sym_6395 : (aux_sym_7649 T₀).det ≠ 0 := (h4 g r T₀ hN.1).1
  have hcol : ∀ a j, aux_sym_7649 T₀ a (Sum.inl j) = Matrix.fromRows T₀ 1 a j := fun a j => by
    simp [aux_sym_7649, aux_sym_1179]
  obtain ⟨𝒬, h1, h2⟩ := MvpolyMatrixNs43.mvpoly_complex_eq_zero_of_matrix_lem (aux_sym_7649 T₀) aux_sym_6395 T₀ hcol hC.op.1 hC.op.2.2.1 Φ Ξ hC.ind hC.aux_sym_5420 hC.op.2.2.2.1
    (fun c hc => by
      obtain ⟨k, aux_sym_6640, aux_sym_969⟩ := hC.rat c hc
      exact ⟨k, aux_sym_6640, aux_sym_969⟩)
    (aux_sym_5617 𝔩 T₀ : Set (aux_sym_3628 (g + r))) (fun Δ => by
      have k := (hC.tan 0 hC.op.2.2.1).2 Δ
      rw [hC.op.2.2.2.1] at k
      exact k)
  refine ⟨𝒬, fun P hP T hT => h1 P hP T (by rw [hC.op.2.2.2.2]; exact hT), fun Δ hΔ => h2 Δ hΔ⟩

end aux_sym_2832
