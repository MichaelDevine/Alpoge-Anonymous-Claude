module
public import Proofs.ArtinGalois.MatrixLinearNs1396DiscrFinrankStruct

@[expose] public section

namespace Arithmetic2.CurveReduction.MatrixLinearNs1396

open NumberField Module

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]

private theorem matrix_linear_le_of_inf_place_lem [NumberField K] (N : WittSubspaceNs750 K E) (w : InfinitePlace K)
    (s : E) :
    0 ≤ N.toFun w s := by
  have h := N.add_le w s (-s)
  rw [add_neg_cancel, ← zero_smul K s, N.smul, ← neg_one_smul K s, N.smul] at h
  have hw : w (-1 : K) = 1 := by
    change w.1 (-1) = 1
    rw [AbsoluteValue.map_neg, map_one]
  rw [map_zero, zero_mul, hw, one_mul] at h
  linarith

private theorem lin_indep_submodule_le_lem {ι : Type*} {f : E} (hf : f ≠ 0) (v : ι → E)
    (b' : Basis ι K (E ⧸ Submodule.span K {f}))
    (core_arithmetic_eq_lem_15176 : ∀ a, (Submodule.span K {f}).mkQ (v a) = b' a) :
    LinearIndependent K (fun o : Option ι => o.elim f v) ∧
      ⊤ ≤ Submodule.span K (Set.range fun o : Option ι => o.elim f v) := by
  have hcomp : (Submodule.span K {f}).mkQ ∘ v = b' := funext core_arithmetic_eq_lem_15176
  refine ⟨linearIndependent_option.2 ⟨?_, fun hmem => hf ?_⟩, ?_⟩
  · exact LinearIndependent.of_comp _ (hcomp ▸ b'.linearIndependent :)
  · change f ∈ Submodule.span K (Set.range v) at hmem
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
    have hc0 : c = 0 := by
      refine linearIndependent_iff.1 b'.linearIndependent c ?_
      have h := congrArg (Submodule.span K {f}).mkQ hc
      simp only [Finsupp.sum, map_sum, map_smul, core_arithmetic_eq_lem_15176] at h
      rw [Finsupp.linearCombination_apply, Finsupp.sum, h, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_span_singleton_self f
    simpa [hc0] using hc.symm
  · rw [top_le_iff, Option.range_eq, Submodule.span_insert]
    change K ∙ f ⊔ Submodule.span K (Set.range v) = ⊤
    rw [← Submodule.map_mkQ_eq_top, Submodule.map_span, ← Set.range_comp, hcomp, b'.span_eq]

theorem submodule_exists_lem_52 : ArtinGaloisNs2164 := by
  intro K _ _ E _ _ _ _ N M f κ N' ι b' hκ hfM hf hN hb'
  have hlift : ∀ a, ∃ s ∈ M, (Submodule.span K {f}).mkQ s = b' a := fun a => by
    simpa [submoduleSubmoduleDef_8] using hb' a
  choose s h_step_hyp_40234 hsq using hlift
  choose t ht using hN
  choose α hα using fun a => hκ fun w => t w (s a)
  obtain ⟨v, h_step_hyp_56988⟩ : ∃ v : ι → E, v = fun a => s a - (α a : K) • f := ⟨_, rfl⟩
  have h_le_hyp_120 : ∀ a, (Submodule.span K {f}).mkQ (v a) = b' a := fun a => by
    rw [← hsq a]
    simp [h_step_hyp_56988, (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self f)]
  obtain ⟨hli, mvpoly_poly_submodule_exists_lem_6⟩ := lin_indep_submodule_le_lem hf v b' h_le_hyp_120
  refine ⟨Basis.mk hli mvpoly_poly_submodule_exists_lem_6, by simp, fun a => by simpa using h_le_hyp_120 a, fun o => ?_, fun a w => ?_⟩
  · cases o with
    | none => simpa using hfM
    | some a =>
      have h_eq_hyp_4122 : (α a : K) • f = α a • f := algebraMap_smul K (α a) f
      simp only [Basis.mk_apply, Option.elim_some, h_step_hyp_56988, h_eq_hyp_4122]
      exact M.sub_mem (h_step_hyp_40234 a) (M.smul_mem (α a) hfM)
  · have hsplit : v a = (s a - t w (s a) • f) + (t w (s a) - α a) • f := by
      rw [sub_smul, sub_add_sub_cancel, h_step_hyp_56988]
    simp only [Basis.mk_apply, Option.elim_some]
    calc N.toFun w (v a)
        ≤ N.toFun w (s a - t w (s a) • f) + w (t w (s a) - α a) * N.toFun w f := by
          rw [hsplit, ← N.smul]
          exact N.add_le _ _ _
      _ ≤ 2 * N'.toFun w (b' a) + κ * N.toFun w f := by
          rw [← hsq a]
          exact add_le_add (ht w (s a))
            (mul_le_mul_of_nonneg_right (hα a w) (matrix_linear_le_of_inf_place_lem N w f))

end Arithmetic2.CurveReduction.MatrixLinearNs1396
