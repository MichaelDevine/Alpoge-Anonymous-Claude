import Proofs.MvPolynomial.Mvpoly20

open MvPolynomial aux_sym_5167 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5459

namespace aux_sym_4033

theorem aux_lem_2643 : AuxNs5216.intermediateFieldMvpolyFinsetDef_3 → aux_sym_8954 → intermediateFieldNumberFieldMvpolyDef → intermediateFieldMvpolyFinsetDef_6 := by
  intro aux_sym_4494 aux_sym_5923 aux_sym_6407 K ι _ _ _ s p m x ψ τ f aux_sym_10007 aux_sym_2052 ind aux_sym_1305 fr
  rcases p.eq_zero_or_pos with rfl | p0
  · exact ⟨1, fun a => a.elim0, by simp, fun a => a.elim0, fun _ _ _ _ _ => Set.subsingleton_of_subsingleton.finite⟩
  obtain ⟨Y, Δ, j, π, h_step_47251, hπ, aux_sym_6643, alt, aux_sym_8010, -⟩ := aux_sym_6407 K ι s x ψ aux_sym_10007 aux_sym_2052
  obtain ⟨e, q, c, c0, hq⟩ := aux_sym_5185.aux_sym_4531 Y.x_zero Y.intermediate_field_fld_3 fun i => f * aux_sym_62 τ i
  obtain ⟨G, g, -, aux_sym_6713, h⟩ := aux_sym_4494 ℚ K Y Δ p m e τ _ q c ⟨∅, eq_top_iff.2 fun a _ => IntermediateField.algebraMap_mem _ a⟩ (aux_sym_5185.aux_sym_347 aux_sym_5923 aux_sym_6643 alt p0 ind aux_sym_1305 fr) c0 hq
  obtain ⟨u, w, u0, hw, t⟩ := aux_sym_5185.pull h_step_47251 hπ c0 aux_sym_1305 (fun i => (hq i).2) aux_sym_6713
  refine ⟨u, w, u0, hw, fun F _ _ T fg => (h F T fg).subset ?_⟩
  rintro v ⟨y, on, n, good, aux_sym_6589⟩
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739⟩ := t F y _ rfl on n
  exact ⟨_, ⟨t1, fun P _ _ => t2 P⟩, aux_sym_9222, aux_sym_8010 F T y on good, fun i => by rw [aux_sym_6589, aux_sym_9739, div_mul_cancel₀ _ aux_sym_8421]⟩

end aux_sym_4033
