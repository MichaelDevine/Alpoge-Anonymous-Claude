module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace51

@[expose] public section

namespace aux_sym_5167.aux_sym_3096.AuxNs3460

open NumberField

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]

private theorem AuxNs4416.aux_eq_zero_lem_15 (N : AuxNs4416 K E) (w : InfinitePlace K) :
    N.toFun w 0 = 0 := by
  simpa using N.smul w 0 0

private theorem AuxNs4416.aux_sym_189 (N : AuxNs4416 K E) (w : InfinitePlace K) (s : E) :
    0 ≤ N.toFun w s := by
  have h := N.add_le w s ((-1 : K) • s)
  rw [N.smul, show s + (-1 : K) • s = 0 by simp, AuxNs4416.aux_eq_zero_lem_15] at h
  have hw : w (-1 : K) = 1 := by
    rw [← InfinitePlace.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one]
  rw [hw, one_mul] at h
  linarith

theorem aux_lem_16591 : numberFieldPlaceSubmoduleDef := by
  intro K _ _ E _ _ _ _ N M Q f lam hQ hf hfl aux_sym_2099 s hs aux_sym_9274 t
  obtain ⟨q, aux_sym_1386, h_step_3981, α, hα⟩ := hQ t
  have h_step_42628 : (q : 𝓞 K) • s - α • f ∈ M := M.sub_mem (M.smul_mem _ hs) (M.smul_mem _ hf)
  have hxK : (q : 𝓞 K) • s - α • f = (q : K) • s - (α : K) • f := by
    rw [← algebraMap_smul K (q : 𝓞 K) s, ← algebraMap_smul K α f, map_natCast]
  have hx0 : (q : 𝓞 K) • s - α • f ≠ 0 := by
    intro h0
    rw [hxK, sub_eq_zero] at h0
    have hq : (q : K) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    refine aux_sym_9274 (Submodule.mem_span_singleton.mpr ⟨(q : K)⁻¹ * α, ?_⟩)
    rw [mul_smul, ← h0, smul_smul, inv_mul_cancel₀ hq, one_smul]
  obtain ⟨w, hw⟩ := aux_sym_2099 _ h_step_42628 hx0
  refine ⟨w, ?_⟩
  have hsplit : (q : 𝓞 K) • s - α • f =
      (q : K) • (s - t w • f) + ((q : K) * t w - α) • f := by
    rw [hxK, smul_sub, sub_smul, smul_smul]
    abel
  have h_step_43537 : (q : ℝ) ≤ Q := by exact_mod_cast h_step_3981
  have hbound : N.toFun w ((q : 𝓞 K) • s - α • f) ≤
      q * N.toFun w (s - t w • f) + 1 / 4 * lam := by
    rw [hsplit]
    refine (N.add_le _ _ _).trans ?_
    rw [N.smul, N.smul, InfinitePlace.map_natCast]
    gcongr
    · exact AuxNs4416.aux_sym_189 N w f
    · exact hα w
    · exact hfl w
  have hd := AuxNs4416.aux_sym_189 N w (s - t w • f)
  nlinarith

end aux_sym_5167.aux_sym_3096.AuxNs3460
