import Proofs.WittSubspace.MatrixLinearNs2012ArtinGaloisNs134
import Proofs.CoreArithmetic.MatrixLinearNs2190MatrixLinearNs2216

namespace Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
open ArtinGaloisNs1868.V IsLocalRing MatrixLinearNs2190
open scoped Classical

theorem core_arithmetic_eq_lem_16346 (h : WittSubspaceStruct174) : MatrixLinearNs2012.IsSubmoduleExistsPred90 := by
  intro K L _ _ _ _ _ _ W hW m x y d C hxy hg hd hC
  have g : CoreArithmeticStruct278 := h.toCoreArithmeticStruct278
  obtain ⟨Q, inj, rfl, rfl⟩ : ∃ Q : Fin (m + 1) → CoreArithmeticNs226 K L, Function.Injective Q ∧ Q 0 = x ∧ (fun j => Q j.succ) = y :=
    ⟨Fin.cons x y, Fin.cons_injective_iff.2 hxy, rfl, rfl⟩
  obtain ⟨f₀, h_step_hyp_23374, s₀⟩ := finrank_exists_of_submodule_lem_16 g hW inj (by omega)
  obtain ⟨f, ν, st, ht⟩ := core_arithmetic_exists_lem_644 g hW h_step_hyp_23374 s₀
  obtain ⟨⟨o, -⟩, -, p, -, r⟩ := h.val_fld_1552 K L W hW f _ Q ν ht 0
  obtain ⟨e1, e2⟩ := h.val_fld_4066 K L (Q 0) (convexMeasureDef_242 (Q 0) f)
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := e1.1 o
  choose! z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 using h.val_fld_4178 K L W hW f _ Q ν ht 0 J matrix_eq_zero_lem_168
  have ins := fun k hk => h.val_fld_4616 K L W hW f _ Q ν ht 0 J matrix_eq_zero_lem_168 k _ (matrix_linear_mem_lem_1776 k hk) (matrix_linear_mem_lem_616 k hk)
  have e : core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W (Q 0)) = wittSubspaceDef_1042 ν 0 := (ν.centre 0).symm
  obtain ⟨n, w, q, abelianHeightsDef_260, complexAnalyticDef_38, witt_subspace_eq_lem_336, sys⟩ := h.val_fld_4394 K L W hW f ν.tr (Q 0) (convexMeasureDef_242 (Q 0) f)
    (fun c => by simp [c, CoreArithmeticNs226.nat_deg_exists_lem] at o) (fun a ha => by rw [e] at ha ⊢; exact (r a ha).2.1)
    ((Finset.Icc (2 * genus K L) (4 * genus K L + 1)).image fun k => z k * convexMeasureDef_242 (Q 0) f ^ k) fun a ha => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
      rw [e]; exact (ins k (Finset.mem_Icc.1 hk).1).1
  rw [e] at complexAnalyticDef_38
  obtain ⟨η, h_norm_le_hyp_56, h_norm_le_hyp_86, val_fld_3528, h_le_hyp_8664, val_fld_1200⟩ := h.val_fld_2390 K L W hW f _ Q ν ht 0 st (by omega) d C hd hC
  have le := (h.val_fld_5898 K L W hW f ν.tr _ ((h.basic K L W hW).2.2.2.2 (Q 0)).1).2.2.1
  rw [e] at le
  refine ⟨⟨n, convexMeasureDef_242 (Q 0) f, w, q, z⟩, ⟨o, fun i => ((p _).1 (complexAnalyticDef_38 i)).2 _ e, sys, fun k hk => ⟨matrix_linear_mem_lem_1776 k hk.1,
    abelianHeightsDef_260 (Finset.mem_image_of_mem _ (Finset.mem_Icc.2 hk)), ?_⟩⟩,
    ⟨fun i => (r _ (complexAnalyticDef_38 i)).1, witt_subspace_eq_lem_336, fun k hk j => (ins k hk.1).2 _⟩, η, ?_, ?_,
    h.val_fld_6450 K L W hW f _ Q ν ht st d C hd hC η (artin_galois_le_lem_3462 ?_ h_norm_le_hyp_56) h_norm_le_hyp_86⟩
  · have := (e2 J matrix_eq_zero_lem_168 (z k)).2.1 k (by simpa using artin_galois_iff_lem_392.1 (matrix_linear_mem_lem_1776 k hk.1) (Q 0))
    rw [zpow_natCast, matrix_linear_ne_zero_lem_38 k hk.1] at this
    exact this.symm
  · rwa [Fin.sum_univ_succ, add_sub_assoc, add_sub_cancel_left] at h_norm_le_hyp_56
  · have : d (convexMeasureDef_242 (Q 0) f) = d f := by simp
    dsimp only
    rw [this]
    exact val_eq_lem val_fld_3528 (le h_le_hyp_8664) (le val_fld_1200)
  · exact nsmul_le_nsmul_right (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) _

end Arithmetic2.CoreArithmeticNs50.MatrixLinearNs2012
