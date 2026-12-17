import Proofs.Galois.GaloisIntermediateFieldValuation6
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero
import Proofs.Submodule.SubmoduleLocalRingAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs6291

open IntermediateField

theorem aux_decl_832 : auxDef_12551 := by
  intro hc hL hR _ _ hS L Ω _ _ _ t hb a ha
  obtain ⟨N, -, haN, -⟩ := hL L Ω t hb AuxNs345.aux_decl_417 {a}
  obtain ⟨h_step_30410, π, hπ⟩ := hR L Ω t hb N
  have := h_step_30410
  have h_step_26621 := hπ.2.2
  set a' : N.1 := ⟨a, haN a (Finset.mem_singleton_self a)⟩
  have ha' : a' ≠ 0 := fun h => ha (congrArg Subtype.val h)
  set ψ : aux_sym_9762 L N.1 →₀ ℝ := (aux_decl_448 L a').mapRange (fun n : ℤ => (n : ℝ)) Int.cast_zero with hψ
  have h_step_55675 : (fun b : aux_sym_3292 L t => aux_sym_6360 (b.1 a)) = fun b => ψ (π b) * b.aux_sym_303 N := by
    funext b
    rw [hψ, Finsupp.mapRange_apply, aux_sym_171 hc.fld_2726 ha', ← h_step_26621 b a']
  obtain ⟨h_step_55321, h_step_47938⟩ := hS L Ω t hb N π hπ ψ
  rw [h_step_55675]
  refine ⟨h_step_55321, ?_⟩
  rw [h_step_47938]
  have hsum : ψ.sum (fun _ x => x) = ((aux_decl_448 L a').aux_sym_377 : ℝ) := by
    rw [hψ, Finsupp.sum_mapRange_index (fun _ => rfl), AuxNs84.aux_sym_377, Finsupp.sum, Finsupp.sum,
      Int.cast_sum]
  rw [hsum, hc.fld_2902 L N.1 a' ha']
  simp

end aux_sym_5167.AuxNs6291
