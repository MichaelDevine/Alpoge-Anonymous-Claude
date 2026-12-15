import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

theorem finrank_eq_lem_6 (hN : ArtinGaloisStruct446) (hI : ArtinGaloisStruct230) (hC : ArtinGaloisStruct412) {k F : Type} [Field k] [Field F]
    [Algebra k F] [MatrixLinearNs232 k F] : Module.finrank k (matrixDef_200 k (0 : SchemesCurvesNs8 k F)) = 1 := by
  have h : matrixDef_200 k (0 : SchemesCurvesNs8 k F) = Submodule.span k {(1 : F)} := by
    apply le_antisymm
    · intro f hf
      rw [hI k F] at hf
      obtain ⟨c, rfl⟩ := hN k F f (fun P => by simpa using hf P)
      rw [Submodule.mem_span_singleton]
      exact ⟨c, by rw [Algebra.smul_def, mul_one]⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      have := matrix_linear_mem_lem_2804 hI hC (F := F) (1 : k)
      simpa using this
  rw [h, finrank_span_singleton one_ne_zero]

theorem matrix_linear_eq_lem_4404 : IsArtinGaloisEqPred1296 := by
  intro h_eq_hyp_1778 hN hI hL hC k F _ _ _ _ Φ
  have h0 := h_eq_hyp_1778 k F Φ 0
  have hK := h_eq_hyp_1778 k F Φ Φ.K
  rw [sub_zero, finrank_eq_lem_6 hN hI hC] at h0
  rw [sub_self, finrank_eq_lem_6 hN hI hC] at hK
  have hd : (0 : SchemesCurvesNs8 k F).deg_ne_lem = 0 := by unfold SchemesCurvesNs8.deg_ne_lem; simp
  rw [hd] at h0
  push_cast at h0 hK
  linarith

end Arithmetic2.CoreArithmeticNs3662
