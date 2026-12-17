module

public import Proofs.Galois.GaloisNumberFieldMatrix14
public import Proofs.Galois.GaloisNumberFieldDistLe28

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_le_lem_862 : ∃ C : ℝ, 0 < C ∧ ∀ (h : AuxStruct6 L) (aux_sym_9065 : ℝ) (m0 : ℕ), AuxNs263 h aux_sym_9065 m0 →
    ∀ (p : aux_sym_360 L) (s : AuxNs343 h p) (x : h.W.M.F) (R B : ℝ), h.IsRat x R B → 1 ≤ R →
      aux_sym_2804 (aux_sym_10645 x) * (1 + h.logCardDef_9 p * s.aux_sym_272) ≤ 1 →
        h.logCardDef_9 p * (h.aux_sym_195 p).b ((auxDef_8594 h.toExt).φ x) s.aux_sym_283 ≤
          B + 1 + C * aux_sym_9065 * R * Real.log (2 * R * (1 + h.logCardDef_9 p * s.aux_sym_272)) ^ 2 := by
  classical
  obtain ⟨C, hC, hF⟩ := aux_sym_10207.AuxNs2966.aux_lem_63 (L := L)
  refine ⟨C, hC, fun h aux_sym_9065 m0 hL p s x R B hx hR aux_sym_4595 => ?_⟩
  let e : ∀ q : aux_sym_360 L, AuxNs343 h q := fun q => ⟨[], by simp, by simp, by simp⟩
  let S : ∀ q : aux_sym_360 L, AuxNs2966 h (auxDef_8594 h.toExt) q := Function.update (fun q => (e q).auxDef_274) p s.auxDef_274
  have hSp : S p = s.auxDef_274 := by simp [S]
  have h_step_7003 : aux_sym_153 S {p} = h.logCardDef_9 p * s.aux_sym_272 := by
    simp [aux_sym_153, hSp, AuxNs343.aux_eq_lem_3199]
  have hHs : aux_sym_4240 S {p} x = h.aux_decl_136 x - h.logCardDef_9 p * s.aux_sym_90 x := by
    simp only [aux_sym_4240, Finset.sum_singleton, hSp]
    rfl
  have hoff : s.aux_sym_90 x = (h.aux_sym_195 p).b ((auxDef_8594 h.toExt).φ x) s.aux_sym_283 := by
    have hc : x.aux_sym_2728 = x := by
      unfold aux_sym_6440.aux_sym_2728
      rw [hx.mean, neg_zero, aux_sym_6440.aux_eq_lem_6083]
    simp only [AuxNs343.aux_sym_90, hc]
  obtain ⟨h1, -⟩ := hF h aux_sym_9065 m0 hL (auxDef_8594 h.toExt) S {p} x R B hx hR (by rwa [h_step_7003])
  rw [hHs, h_step_7003] at h1
  have hB := hx.ht
  rw [← hoff]
  linarith

end aux_sym_10207.AuxNs1824
